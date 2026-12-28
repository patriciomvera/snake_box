import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23b4728ad)) (.fork (leaf 0xde19c31827) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbed7623a)) (leaf 0x1ca2a452885))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x18a29442805) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12a8a4)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd75a7248)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ba3344e88d)) (leaf 0x111197)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xffdf825e)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ea1f43c875) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121892)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1c628c31823)) (.fork (leaf 0x19a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf5de43c6)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe05b924c)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb4561234)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x10ae0e264)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 10 1 2 (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3c47786f)) (.fork (leaf 0xd618c2582b) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x1722a452829))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xda1341680d)) (.fork (leaf 0x19226444885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214424811) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2023f4768dd)) (.fork (leaf 0x104a07) (leaf 0x140850))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023f4788ed)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x104177) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xd2d9e244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1b634c2d853)) (.fork (leaf 0x13a2644a893) (leaf 0x158900))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xfadee25c)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x42004)) (.fork (leaf 0x1021fc3e861) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe5dc4386)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xba56d2d8)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 9 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x10a169) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc1d7c23c)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11221404805)) (.fork (leaf 0x12e23c44887) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeedd63aa)) (leaf 0x1a2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10613f) (leaf 0xd95ab354)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4608b1)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff260)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1181f5)) (.fork (leaf 0xfe1e43b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x122894)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xa213424845)) (.fork (leaf 0x340580a012223044010) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf85e925a)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe2dbe24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11b886)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x10d613424)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1da1f43682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x120890)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0d40e815)) (.fork (leaf 0x19623c4688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf3de03be)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb155b2b4)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x108e0a264)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2023e47a879)) (.fork (leaf 0x1021e43a869) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd4da2342)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1021fc3c877)) (.fork (leaf 0x16e2644b893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf216424819) (leaf 0xfcdf225c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x64048)) (.fork (leaf 0x1021e430841) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1298a2)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xbc571238)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11462126a)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 25 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21a432849) (leaf 0x13783e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc0d7a2f2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1201c02803)) (.fork (leaf 0x3105208c11021441004) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xed5d3254)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfe1f43d85b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd85a9350)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1622b4548a5)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1015fb260)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x820f41882d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf75e725a)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0xfe1dc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12781e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5d642c6)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x10915f) (leaf 0x10c611266)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 26 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x114a27)) (.fork (leaf 0xfa1b43282d) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc758730c)) (leaf 0x1d22e454829))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19e23c2780f)) (.fork (leaf 0x1922a44c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf25dd3b8)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x119802)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x106e0640a)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1021e43b875) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd3da0246)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ce38c33863)) (.fork (leaf 0x1aa2744a885) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xfbdf025c)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5d03a)) (.fork (leaf 0x1021fc30841) (leaf 0x1478de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe75c738c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xbb56f238)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1358ba)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 24 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xde1ac3184b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc3d8023c)) (leaf 0x15229c43827))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1322240c809)) (.fork (leaf 0x15226444887) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12589a)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a2334648c5)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x104e02262)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf21dc2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd1d9c244)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19a32c2684b)) (.fork (leaf 0x1a625c49883) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf95eb25a)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb85692d0)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x10e615428)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 24 2 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1de1fc3782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xcad8e240)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13a23445885) (leaf 0x151872))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf4de23c2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdedb636a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb355f2bc)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x109e0c264)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f23645c879)) (.fork (leaf 0x1f21e434859) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xd5da4346)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13a25446885)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfddf425e)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7e07c)) (.fork (leaf 0x14621441803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xea5cd252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbdd742e6)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11562326a)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 19 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 25 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 22 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 28 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xf21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbfd7823a)) (leaf 0x15a29442825))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3105209411821441004) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xecdd2254)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd7da834e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1722dc4c897)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x130830)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0xf21d42a835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcd593242)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15229c14827)) (.fork (leaf 0x19a27446885) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12d8aa)) (leaf 0x1e234464891)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0xfe1ec3783f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xb4d622c2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x133836)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1e23bc5786f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc6585308)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15222442809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xf1ddc256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x2023f46e87d)) (.fork (leaf 0x10817b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18220420831) (leaf 0xdc5b124a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f47c8f5)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x106605408)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x112a23)) (.fork (leaf 0x106a0b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x123816)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1021fc3085f)) (.fork (leaf 0x13a2644a885) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfb5ef25c)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5a034)) (.fork (leaf 0x1021fc3c861) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe6dc6250)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x11c888)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x111e1c268)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(conC h 8 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1e23bc758af)) (.fork (leaf 0xda1ac3182b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc2d7e23c)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11e21c07807)) (.fork (leaf 0x18e23c43883) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b8a6)) (leaf 0x1a232463849)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1f61f43d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xd9dac356)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1822fc5c8b7)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x131832)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd0d9a244)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x24c1981b02e05009c11006) (leaf 0xc216428849)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf8dea25a)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1458da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb7d68236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217428821) (leaf 0x10de14426)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 51] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1de1fc37867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc9d8c240)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x13225c0c817)) (.fork (leaf 0x15623c45883) (leaf 0x150870))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e13c0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x142854))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde5b524c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb255d2b8)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10960b264)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23d45c879)) (.fork (leaf 0xf21d434859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd55a3344)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x15229444885)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12f82e)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x73)) (.fork (leaf 0x14622c42883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe95cb252)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbcd722e2)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114e2226a)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1da394668ad)) (.fork (leaf 0xf21a424829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11e80c)) (leaf 0x15229c51827))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3205404805)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14b866))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xee5d5254)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd8daa352)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1822e4588a9)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1025fd260)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x10f1f5)) (.fork (leaf 0xfe1e43b867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14224447889) (leaf 0x15587a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf7de825a)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe1dbc24e)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xb6d662ca)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x10ce12422)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(prev h 1 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1b42682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc8589310)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1a624c29813)) (.fork (leaf 0x1922a444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf35df258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb0559232)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x10315d) (leaf 0x10760740c)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23dc5c879)) (.fork (leaf 0xf21dc3a859) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd45a1340)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf21d434865)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xfc5f125c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x43)) (.fork (leaf 0x1021f43c841) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xe7dc838e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbbd70238)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x113e2026a)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(bitC h 45 0 1 (by decide)),(prev h 24 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 28 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3c4778cf)) (.fork (leaf 0xf61ac3184b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc458123c)) (leaf 0x1722a4538a5))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15224444885) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf0dda256)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xdb5af24a)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23b4688cd)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x105603404)) (leaf 0x3bc3806f8da1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfe1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd259d244)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1a62cc49883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12e8ac)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023f4788c1)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14685c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe55c3250)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xb956b2d4)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x10fe18268)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 5 6 (by decide))⟩,(up h 84 [83, 82, 92] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 24 3 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 27 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1e43a855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcbd90240)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1422741081d)) (.fork (leaf 0x13a24446885) (leaf 0x152874))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf55e33c4)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe3ec778df)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca12422805) (leaf 0xdfdb824c)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x11a884)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x10a60d264)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd65a5348)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1722a44c889)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfedf625e)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2702e03c04005006)) (.fork (leaf 0x18a29446885) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xeb5cf252)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11d88a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1368bc)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 22 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xce18c23827) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x1ca2b452885))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3105209411822042804) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xec5d1254)) (leaf 0x3883906a0cc19031461044)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1422744c895)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1005f925e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0xf21d432835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xccd92242)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7a0d416825)) (.fork (leaf 0x15a27446885) (leaf 0x153876))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12d82a)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x145683286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb45612c0)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x10ae0e41a)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 25 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xc5d84306)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12223c0880f)) (.fork (leaf 0x1922a444885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xf15db3b4)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023f47687d)) (.fork (leaf 0x10617b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18210418821) (leaf 0xdbdb035e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023fc788ef)) (leaf 0x11719b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106605262)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1101f7)) (.fork (leaf 0x105177) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xd2d9e33a)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1021e430859)) (.fork (leaf 0x13a25449885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfadee3da)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x4e01c)) (.fork (leaf 0x1021fc3e841) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xe65c5250)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x11c808)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11161b268)) (leaf 0x1e23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 6 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(bitC h 12 1 5 (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61b435863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc257d23c)) (leaf 0x16e2a453887))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x6a0940a805)) (.fork (leaf 0x14e23c43883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12b826)) (leaf 0x1b2344648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x110a1f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10813f) (leaf 0xd9dac248)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e00260)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12964b494))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd0599244)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19231c24847)) (.fork (leaf 0x1a626c4a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf85e93d0)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x14585a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xe35bf24e)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb7567236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x10de14266)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 9 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 20 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023c4778d1)) (.fork (leaf 0x1de1fc3786b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc958b240)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x13a2540e815)) (.fork (leaf 0x13623c45883) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x108e0a412)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23d474879)) (.fork (leaf 0x1021e43a859) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd55a3246)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13225444885)) (.fork (leaf 0x16e27c4c897) (leaf 0x63e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xfcdf23e2)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6604c)) (.fork (leaf 0x14621c42883) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe8dca252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x114621440)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 25 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23b45686d)) (.fork (leaf 0xf21a432829) (leaf 0x1378be))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc157b2f4)) (leaf 0x15229c51887))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x10a20c02803)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xeddd4254)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0xfe1f43d83b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1722dc548a7)) (leaf 0x13225444819)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x101dfc260)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0xfa1d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xced96242)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1a22444788d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf75e73cc)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x107145) (leaf 0x12789e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xb65652c8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ce12266)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 20 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 14 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23bc768e9)) (.fork (leaf 0xda1942682d) (leaf 0x139842))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3a06c0a813)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c828)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d46e87d)) (.fork (leaf 0xfa1d43685d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x119882)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x107607262)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023e47b879)) (.fork (leaf 0xf21dc3a869) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd45a1246)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d638c35863)) (.fork (leaf 0x13a25442815) (leaf 0x2b9))) (.fork (.fork (leaf 0xc216424819) (leaf 0xfbdf03de)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x60040)) (.fork (leaf 0x1021f43c861) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe7dc8250)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbb56f2dc)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11361f26a)) (leaf 0x1da3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 3 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 28 3 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1e23bc7386f)) (.fork (leaf 0xde1ac3182b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x11e22c0780b)) (.fork (leaf 0x1922a444887) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf05d93b0)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3ec768dd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xdadae24a)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a4688c9)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd1d9c336)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xc21742884d)) (.fork (leaf 0x1a626c49883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf95eb3d4)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1288a0)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb8d6a2d2)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x134838)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 20 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x108a0f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcb58f240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2744688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf55e3258)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xdf5b724c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x11a804)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x109e0c416)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd65a5246)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19a31446885)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfe5f525e)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7f07e)) (.fork (leaf 0x18a29442883) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xeadce252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11d80a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x115623444)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 22 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 28 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3c47686d)) (.fork (leaf 0xf21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xc057923a)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3105209411021441004) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xecdd23a2)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3ec7587b)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1822e450899)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1308b0)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ea1e43a835) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x15a2ac1682b)) (.fork (leaf 0x13a2344280d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf6de625a)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x146685286))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb55632c4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x1338b6)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc6d8630a)) (leaf 0x1722a444829))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15e23c1780f)) (.fork (leaf 0x15226448889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x109151) (leaf 0xf1ddc3b6)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1fa1f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xdc5b1360)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7e8fb)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x106e06262)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x10a177) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x123896)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ca38c32863)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x5b036)) (.fork (leaf 0x1021fc3c841) (leaf 0x14785e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xe75c7250)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xbad6e238)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13583a)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1e23bc7586f)) (.fork (leaf 0xf61bc35863) (leaf 0x138840))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc357f2fc)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb21240c809)) (.fork (leaf 0x15222443885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xefdd8256)) (leaf 0x1a232462849)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x12581a)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e4608b9)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1318b2)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0xf21dc33837) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd159b244)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xf21a42c849)) (.fork (leaf 0x1a626c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf8dea3d2)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc788c1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd214424847) (leaf 0xe45c124e)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb8569236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10e615266)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 18 2 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1de1fc3784f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xca58d240)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x14226410819)) (.fork (leaf 0x15626c4788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf4de2258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb2d5e2ba)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10960b414)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1f23a45c879)) (.fork (leaf 0x1f21e43a859) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd5da4246)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x19231444885)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12f8ae)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf3)) (.fork (leaf 0x12621441803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe9dcc252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbd5732e4)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e22442)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 10 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x11e88c)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x9211404805)) (.fork (leaf 0x11e22443883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee5d53a8)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10413f) (leaf 0xd95ab248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23a4588a9)) (leaf 0x1b22e450899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x102dfe260)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1161f5)) (.fork (leaf 0xfe1e43b857) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1a22844888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf7de83ce)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe25bd24e)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11b806)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10d613266)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 76 [80, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1da1f43684d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x120810)) (leaf 0x3a05c0a914c29044028))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1322540c815)) (.fork (leaf 0x15623c4688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1fa1f43685d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb0d5a2b2)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1328b4)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1f21e43b875) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1021f43c875)) (.fork (leaf 0x117195) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xfc5f13e0)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc3)) (.fork (leaf 0x1021f430841) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x129822)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xbbd702de)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x113e2043e)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 28 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3c4778af)) (.fork (leaf 0xf61ac3182b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xba1340e80d)) (.fork (leaf 0x15226444885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf0dda3b2)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x10317b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xdb5af35c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b46e8cd)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x105e04262)) (leaf 0x1121df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd259d338)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ae34c2b853)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x158880))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfa5ed25c)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023e4788c1)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xe5dc4250)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xb9d6c2d6)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x110619268)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0xfa1e43a835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121812)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x10218420821)) (.fork (leaf 0x19a24446885) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf5de4258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1fe3ec778bf)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x143856))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xdfdb836e)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb3d60234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x10a60d418)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x124898)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d232454889)) (leaf 0x32c3584f09812e24843016)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xff5f725e)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x670ae13c24045086)) (.fork (leaf 0x18a2944a885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12a824)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbe57523a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x116e2626c)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(low h 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 29 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ee6bd8a8e9e3f2acc5588a4f12662942790cf1d1e42297a78ecf1d1e26292278ecf1d1b0228e278ecf191e3a28a2791cf151e453c6678a8f19142d3c5678a8f1714053c5678a8ee91e2227b44f789e313ca27544e089bb122226f2791cf231e323c747908f131b022abc6bd8a8f155a2a6454b8a17145228e45248a5f14f2296452d8a4f14a2291c51b8a27142a283450780ed0b5a238a6bdcf211e2a3c5c78c8f1d1b023c4c7198d7b1e3629744f68a7714062a4450b8a731452296451c8a489e433c847898a4a9e433c846c08a3a9e433c747908a2a9e3b3c6478e8a1a9e333c6478b8a049e333c5478c89f29e2b3ba478a89d69dd3273c77489d09e373c6c53f4f239e463c4c6c08f211e3a3c5c78c8a93152a29fc7198a771af629745258a3b1456286c50289f11e37278c48c89e49af729fc527892f14a138ce53f8a65126a299a791cf231e3a3c847898d811e2e3c5453d8a7d14ca299c7198a05143628ac51d8a4b14ba297c5278a49147228a450b8a031af6275c4f680b913c535ee4e78d7b13a138ce78c8f1513e227cc4f289d71c662742791cf231e2636047908f1d1e2e3c6478a8f1114c2298c5278a4b147628ac50c8a1b141a28144f889f313c6276400c89bb13813c7678b8f1d140d3c5e4fd8eeb13f93c8e7898f2314993c4e51f8ef514813c8e6c08f23147936065178eed14613c8e7908f2314593c867908f1d143a287c5068a0713f636044fe4f239e463c845104f239e463c4c5054f239e463c5c4fc4f239e463c6c4f04f239e463c7c4e64f239ae235bc4dc4f219e263c745044f139e2e3c4c4fb4f179e363c5c4ef4f1b9e3e3c6c4e54f1f9ade35b44db4f1d9e263c644fa4f139e2e3c4c4ee4f179e363c5c4e44f1b9ada35ac4da4f199e263c544ed4f139e2e3c4c4e34f179ad635a44d94f159e263c444e24f139ad2359c4d84f119ace35944d74f0f9a7623d469c4f059e0a30d2786cf0518653c2e7828c309e133c146174f07985a3c164768c2a9e0700244b5800a9e0300244b4800a9dff00244b3800a9dfb00144b080069df700144af80069df300144ae80069def00244a0800a9deb001449680069de7000449480029de3000449380029ddf000449280029ddb000449180029dd7000448d80029dd3000448a80029dcf23dc47789069dcb23d447689049dc723bc47b89029dc323b447a89009dbf1fd40054edd8fe6002a76dc7f100153b663f7800a9daf1fb40054ed58fd6002a769c7e900153b463f3800a9d9f1f240054ecd8f8e002a765c7c500153b263e1800a9d8f1f040054ec58f7e002a761c7bd00153b063dd800a9d7f1edc0054ebd8f6a002a75dc7b300153ae63d8800a9d6f1ebc0054eb58f5a002a759c00b0f560022758c00b0f520022757c00b0f4e0022756c00b0f4a0022755c00b0f460022754c781000d3a9e3bf80069d4b1df40034ea38ef6001a750c779000d3a7e3b580069d3b1da40034e9b8ece001a74cc765000d3a5e3b180069d2b1d840034e938ebe001a748c75d000d3a3e3ac80069d1b1d5c0034e8b8eaa001a744c753000d3a1e003875100093a16003874f00093a0e003874d00093a06003874b000939fe0038749000939f639d80029cf71ce40014e798e6e000a73bc65b000539d632c80029ce7195c0014e718caa000a737c5f3001539b62f8800a9cd717bc0054e698bda002a733c5eb001539962f4800a9cc7179c0054e618bca002a72fc5e3001539762f0800a9cb7174c0014e598ba2000a72bc5cf000539562e680029ca715740034e518ab6001a727c559000d39362ab80069c9715540034e498aa6001a723c54f000539162a680029c87152c0014e418a6e000a71fc535000538f629980029c7714c40014e398a5e000a71bc515000538d628980029c6714440014e318a1e000a717c421001138b620f80089c5710740044e2988360022713c4190011389620b80089c4710540044e218826002270fc4030011387620080089c370ffc0044e1987fa002270bc3fb001138561fc80089c270fd40044e1187e60022707c3f1001138361f780089c1700241f6800a9c1300241f5800a9c0f00241f4800a9c0b00241f3800a9c070e0c0024e01870200126ffc37f000937f61be80049bf70dec0024df986f200126fbc377000937d61ba80049be70dcc0024df1869a00126f7c34b000937b61a480049bd70d1c0024de9868a00126f3c343000937961a080049bc70cf40024de1867600126efc3390009377619b80049bb70cd40024dd9800a0ccc0034dd7800a0cc40034dd5800a0cbc0034dd3800a0cb40034dd1800a0cac0034dcf800a0ca40034dcd861e00026e5c30d0001372618580009b8f0c240004dc5860e00026e1c1bd000137060dd80009b7f06e40004dbd836e00026ddc1b5000136e60d980009b6f04a40044db5824e00226d9c125001136c609180089b5f04840044dad821a00026d5c10b000136a608480009b4f041c0004da5820a00026d1c1030001368608080009b3f03fc0004d9d80fe00126cdc07d0009366603d80049b2f01e40024d9580ee00126c9c0750009364603980049b1f01c40024d8d80da00026c5c06b0001362602a80009b0f014c0004d8580a200026c1c04f0001360602680009aff012c0004d7d809200026bdc02b000135e601480009aef009c0004d75804a) (ReplayFast.packedGroup 6 0x1fdc45b50bb860223ca85ccfb5048942de85b890f1e9542de4708d911b32007285ac0fb11c542ce3a3831b11e142c66f18df91b223b82857c7e106ae23c2856d07720ca3eba855c3b707b64294854c74311e5429e064890d0199429618f83daa147087447350a1890225b423e509f8fc61f7c23e509d848623a27f5cfeb11f13cee0998f3aa13723cc16082fea13304dc09d88e1212f147c315509591f6235442b86bd1191424e132839d096142464798319211f0ae417f508d91e60c044ad8304a11723ec13a84511f49422647185c912f2171a843c0f111c5421613a826d04ee23ec47488811191420e47d88810d722344464508189da201447c507f85ca23c283ec8e30b9226042e5507b89da098c1535079849a09c415950779032204477350758436239a839c5930b3223fa7e9c6091fa541c647c8261087e12d2837c949055141b647c8269087e12da835c8e10a8a1bbc281506984a2138c833c2710559419640d88171dcd40f647c83890912138481e9063929612d2830c21911cd417e25c88f8a0bb007c4704ff58f1e3fd2829d053198541468288d10a0b7414c6625059a0a6331a82bd0511a2541562cd85c6a0a732fc77d8cc0a0a334347808d0e9fdf18f47f7504f91f20e2425a8dfd07bd41361d8838907bd401e8038cd6a097401c66c5049a00e336a823cce7078233a2822c6b50d721aec47388fb08a20862821c395067d4106423903f83ee239281ec8f90712138424484b8a0772394134902aa07323e447281f9047212d281bceff07ed40d635c86e6a067199c41b50318d5a23a2817c22111cd40b63ca879311f20e9c479502b91ca10fc0fb5021889e4082814c2e711e1408677d9020a04f11940f150258b3a039c474502391d6176c36f5021876e0d3a80fc4b111f140761b283591dc1406e1b588f0a0330d8c1aa8ee0a02f1af43735015896a23e27aac8e911ce19c47aa50138c2e053c47350118bb61b7a807ceeb001e015a806c17b084e06a2805ceff08560fda804c8e5039e3d42803ccd31dfa3352802c51f0bee18d2801c44711c93eb63228faca00310241fb4fff84ea0aca7fec8eb023a0a9a710ce211c5a06ba712c4d51c4a13627fdc1cf04a6080a7fcc839106e3b147688ee69fef2384047813700353fd640788ae9fe71e143c58ee29fe3231c47d4fef8c763b9a7f6c8f91bc63fae21e84b09fd3363c7ed8de307b13f7677f87ff1fb93f9e70e8ee49fcb15143964fe38ee21db47714fe186461ff441b4fdf806e14944704fdd8dfe1ee27edc3db07b237bc6f98ee09fb323ec46183b307b60c8c41c4fd7823a3f561ef895b07b53a7674e8ee29fa718547734fd18af61a1a7e7c26d050a3d327e6c50b11c13f2e04581f69f930e741cc88e30a9223ca7e3c0331f8b023c0634fc3887e111c7e0c8b711f13efe2fe85f51dcd3ef61cd83dc9f77123444888fa9f7306bc7dbc1731f6b05ec7724fb380ce23ca7d8c8f90fee221c45c4faf89b623ea7d6c64702ee3b9c7808ee49f570d841a98ee09f5320643e6883e9f4f07f44724fa589b223ea7d1c8eb022a1b7a7d0c11702323e7e36f88ea9f3b0ba44784f9b9ac635ca79bcf37193d3e6679b8c9c9f2f3cdc64d4f959e6e326279acf3517053e4e79a8b809f233cd45bf4f8f9e6a2df27c6cf3516f53e2e79a8b789e473c8c5884f1f9e3e2bea7c4cf1f15f13e1e78f8af69f0b3c7c57a4f839e3e2bca777ceef15a93e067778ad29eff3bbc5684f7d9dde2b3a7bdceef15993c867908ac29ef33c845604f1d9e3a2a9a7bbcf1d15493c6678c8a709eeb3c645374f339e6629527b9cf3314a53c4e7898a449ee33c4c5214d819b0228d27b7cd8114653c5678a8a249e5b3cb45094f6d9e5a284278bcf1714013dae78b89fe9dd33ba44ea4f699dd2274a788cf1113853d9e78889c09ecb35944d64f6391ee21827b0c8f710953d7e47787029ebb23dc33b4f5b91ea12727acc8f508bd3d5e47682c89eab23d40f04f5391da00527a8c20111c93d3e470801b121200727a6c6e711d53d2e01188e09ce3087c4734e779cee39c441f87fd0fee181c3088ee69e9323ac12f82ac9bcb0f646f283dc9e8f02ac045835b01993d16306861b1dcd3d0e47882b906320b927a0c88111653cfe40288071e7b04c479dc1c3034d3ce6472808b03f93cde64a8ef3192d3cd65ba8ef116ed35ee5ca81db172d3c8678e8aab1e4235ea797c0ad015e239c770857d1df23b8a78ecf191e3a3cba790cf1d1e4229e278ccf331e32295a78ecf191e3a296a799ca4f14a23cc604688e30ad6024c4704f2f94ea2a2c5468e3314dd3c6678c8f13148d3c6678c8d81146d3c6678a8f19144d3c567968f1514293cb65068a0f1e4f01a4471854700ca2382791cf1f1e462bf278fcaef1dee2bc2791cf231e423c745758ad91e563c7c5478a7714f2299452c80b7149d3c7e7778f231e2a3c646c08f1d1e262bac7958aed15aa3ca45608aa91e3e28545138f27146e291c52d4f2b95b62b6449b8a7e9e532b6c56c8ab1127a2aca793cf151e3236047898adb15b22aa45558a9715322a2c53a8f1f142a289c51b8a4714ae293c52880e90b4a238a78fca99152e2b6c56c8a0d141e03ac2d388e29e473bbc7918ad69ddf2b247778aca9e473c8c78e8f21158a2b1c5588ab31e3e296453c8d7b15523c9654b893b1531)) (q (ReplayFast.packedGroup 6 0x32e28d5d1ab19c146a68d48d08a34f469c68c51a5a34a3482927d1b1171d49368d88b90a4972f6c5f0524997b62f8a923cbdb17c949165fe8c02a4872ff4602524197fa301a91fd1af182148f68d78c12a47746b465d5239a35a32f291bd1ab19c548d68d58ce4a46746a46855231a34e346a917d1a51a4548b68d88b92a45746bc60a51a1a342354278fcf1f1619467e8cf8d40a30b46146a352299e3e2c3a791cf231651489e8a583c1119948966f88de70199488e21984351dc9488640388031f6606a290fc80710063ecc0d3521d8dee20043dc521b89ea13cc47f5219807e010438c521791d202ac1099215a20a090a909c74723a948463358836a41f20143318836a41b239404c8fa69d2b23ec7488e95118d482e4728f390116081406652098a4614b447092078112031a902cd8511f9480e3168e5d0c5548064028665106d47fe191831923ae20da819c7df206547f689187df106d47ee3ef91f98cce18aa8fbd1230fbe18aa8fac8e51e6215948df81f6a3e741dc8b851f18f0e449a8f7c5270a3223fa8eec78f23b947b67e98ee70bee18ba8f5cf2700ce170a8f4c661106d479e7648ee6a3cb3b247348ee6a3c7025477051e188aa12128efc26d055d477640188baa3b709b413988fb11ce215c46351d99cca3b9a8ebc80311e5475608e83d8a3a7166c81851d19dba3b9a8e7c8fb091623a286bd0d70986232a8e6c4c111f646dc8aa4e4b9c9640c28e5c8e70cde15c43498686a387470c47951c98116031a8e3c693212d47160428ee0a3870c0c16d8300a38316542cd8ee29fbb18047ee4db5825a06a46da8020a12323cc0319090a377075c8dd51bf826e23828dec66b0cce0aba8ddc12b221146e628388e0a36f09dc36488e6a36b103423d51b38bfe40fa7bcc2eb05e223f2790c137010e40ea7b3c567224d43c647190f101ee3c4606e8ee09e57147c292852311e2022c0898eef86d6031a78bcfd30d113cb60fb81ff01064444794d10d11f53c6e78d8a869e473c8c78fcf1f1e523c647998f131b023c547968f171dd227a44f18eef15ce2b647ba80bb14c93ca67948f1d1dde2b9c7958a869e533bbc5748f8115ce3ca455e4f1b9e3638cc7ba8a889e373c6c77489e91e2e3cb478a8d811e263ccc7198a6a9dd33ba47888f65135626a47b389bb121626f2777ceef1e423ddc54c8a971ef22ac449d8ab2a3632e148918b86a35f46bc47491b111d6302c1398c08a35f46bc47d8c0b0d8e30228d8cc0b21ea30228d7cc0b21e630228d6ccb51df232da8d5d1ab11c6337c1cf8cdca357337c8168cdca353341477f8d06a34f345c3f18d14a34b34747818d1ea343468447491a511f2353c7dd8d4ca34b35346a791a12347222c47451a19a9e43146a6519f9a7a400c69f51859a8635148c2919da1ae23ea8cdc1cf03f946660fb88e4a32f38fc71a88fea31711048c54ddf91c603d4078892b07b20f746f28ddf232b37fc7705193986e1bc461c51918146029447e513991c637646eb8dd304aa44e28c7c1370351463634388e6a31722ac2585189855623aa8c3cefd1dc546166a184531a89460e6ad8d5ca30304c4472517f91f21e3c88f517d848a23a28bdcd9b1dc14576045915ca2f323ac27882a6a2e713ac8b950a9863e42a2894d123225220ea8bbc4291dc945d647281f71ea2112c0e98ee0a29313ac8a45173887e11ea8b8c7df107d455e8ab88faa2df2bfc09d8b00a2db131c47d516b836224840d7516981360cfa8b3cb130c2e2c528b2c61311fd458e3f1883ea2c30e2c1cb8ee0a2bf0eec899515d807e031a8adc50311c14566138826d04e623ec473915790ae452a8aac8fb21ae452a8a9c8b911f1454678b8f2ca29f329c61f8f9718a232246328c76a29b0db4240512591c6017c892514b919223ea8a4c36907b1451e47281cf21c1451647281312211450e61b8701187145066238c49059a0b4c47e513f8dde238289ec3bb06a20f8289dc1cf1ea144e647191051dc2021407b51379b263b8289ad13107120e548868ee122670d441ed513187ba0f641af910ca243448488e512f91d2441477081d9047d44b60428099221944ae471908701ea026488251298646433c47851278ae215dc7715125812e421a891c1c90cd223aa890c8f312f61cd288fc8b311f1447639888f2a237231447d50f191c6021406c80f6a1eb43d4878511991f20e2425851178bf6148c3155115888e10fc889c8b511f1444635c86bd11d2073c473510f8136021c886c3b1076e3b82885c8e70d122614340510983fe2392826c4e12099441e47280831f4d441606b80db1dc1440e47482411b360912880c14902863b9287fc805101643f625988f8a1f7114423e50f991ca073c0ff50f78e461c9c47f50f5850a1aec47450f384fa0a1c47590f18d7e239a877c7070e1641ca876c76f0ee63b8a875c7770eea11f2874c8eb022e097c15350e791ba201445750e5870e0ec41f150e381c6409477050e184a604c47a850df828a051c47e50dd8d721b9286dc8e904b2090a86cc8e10a1a25dc28250d788b6217c47350d5a0ee20e441d87cd21a71fec77350d185fe23ca867c83f133620ea866c1531dc9432e2e588e2a19302ac04f8ee1087a0d9c24050c78102024477050c5a186126447d50c39106224447c849511d142f685e88f8a18323e485fc87d217b) (ReplayFast.packedGroup 6 0xf2c02353278876061a992c43b02ad4c8e21d8016a64310ec165531f88ca118a98ec4a1093d3c7625083ac9e333c6478e53199e322a8298dcf1926353dd67ba9318a2a3454454e522fa45e2a7278acf1515394c6e8a88aa2a6333c545514f1b9e2a3c6a8d0d1a11aad461669991849ee334c48c25233a46634aa799cf331a5548e691c8f709f173e2c7b85317a47233c298acf8b19e13cde6408f36a4bb320492e531398fe4972988cc5b18d94c3e62c8c6ca61b316c6374f059e0a3112920cf05188549369268c42a48f491c9205053a0a64902928d24724a14c2e8299250a6132eb45e051a397562f027b2cbab17853cd65ac8f349efb2d6c79a504996b64122791cf2316813e067918b3e9eef3ddc7c04f1d9e3a3df27b5cf771ef945468a88a829e2b3c54541522f9e2a48ba7b6cd591ab93da64dd8f689b0326f47b44f0f93763c3a7b9c9bd1e1d46a68d48d28a47748ec7b94f71a47633ca789d23b19d946b68d68cea9ee746b46774f159e2a29aa78ccf151e31454678a9150a343352c8d051859a6e4612919ccff24653cce67e9232a47332b491c4f8b995648e279bcc931e6d49766488f369f33323c7cc525b991a3e627cbcc8b1f2d493e6448f969f2b321c7ca4f0598523c12926cc271e093c366128f0ca45b308c7864f0b98423c2a8d7cc1f1e153c2660e8f089e0f306c783524197f64902928cbf92481490e5fb9242a47f2fd4921524597e6491291ecbf12489494e5f79252a4572fb4929525597d64952923cbd9248d414e5eb9246a4932f54924505b97a64922925cbd1249541665e7924aa4af2f3492b50079796495a92ccbc924b13dbe5d98f6f1731412e7b78b9c9e6b2dc479a504996e63cd27c9cb6f1f2546ae5b68f929f232dac7c8523796d23e427c7cb671f1d3e365b28f8ea46b48d47c651b196c23e327b7cf6f236148d65b18f6f9ede2d1a828cb4b1edf3dbc596505796623dbe7b78b16a34f2c6c7b7cf6f16053e167b78b069f132b947c44f8795c63e1a918d2311f093e0e56f8f849edf3dbc7c152319ede2b827c0cabf1f013df655e8f809eff2aec7bf51a5a34a3df27bdcab71ef93dbe7b78f7aa34b2ae47b7cf6f15353c6e7b78a9e9e333c6478d4f759eea3c6a7b7cf6f150148be5428f6f9ede29a28a8cf6f14d93ba67749150a4bf497c8a84f9b9abe3e6a8cfcd611f353da64d48f689e1f26ac7b45185a30a3c3c8cf5233a46648ba8d4d1a9234948ce9199230a35346a48d35233a466415a8d4d1a920a148ce6819232a35334048d45239a47248d291dd23b246d46b68d691aaa47348e4824523ba476412a8d6d1ad200d48e691c8cd0a47748ec66751ada35a333291cd23920b148ee91d905aa35b46b48295239996648e291dccb1247546b665791aca48349049155243a48648f2922d245247d494e9299250a4ab49548d74f359e6a48b27c9cf9324993e467c8924e9f1f3e3c92d4f8d9f1a49728d8d1b116be3e2a7c1cadd1f053dee55a8f7a9e2b3c547994f6f9ede3dca78acf151e253dbe7b78f709e2b3c546c04f6f9ede288c7b689e71ed53da67b48f65137d431686291a29e5b3cb447252178416485a934d26911f14876301921ca2d33be48b451df8496477a790cf2111c9476e13891daa43f201490f52098a524822849d09311f142660989098a1c34384472507ba0f623aa800ceff2001410e77c9042a60f3d0447c50d79e6215b28cbc7e3081d39ce7399196a187430c86b53058dce23aa834d06911d5389671288faa0430d4c81053039dfa0e12779cef306214c067758056a5ff3c0c21152fd848e23a297dc24111d14be626a88faa5ef1ac447452f58dca23aa778cef10cb94bce37488eaa5e31b8c47552ef8dc223aa976c6a911d14bae35588e8a5d30c1447952e7918623ea972c8c111f54b8e2e488e2a5c3008447052df803a238296ec68311cd4b6e35788e8a5b31a0447352d78d16239a96ac68911cd4b4e34288e6a5a3171447152cf915e23e27acd19d1eb14b3639988f2a5971cbc47952c99dea157a797c0a11e5d4b1e78087caa58b1c7447852c39df60d3a960c4d711f54afe11f88e8a57b137447d52bb8e6a23ca95cc72111e14ade77f87b8a56b141447052b3916223e2958c1fb11c94abe0fc88e49ddb3bb403752ad856223aa955c2af11d54aa615388eaa54f0ab447552a5896e23e2951c5c711c54a862e188e2a53f1434470529d8a12238294dc0f511c54a6607b88e2a52f03e44715295860623ca949cef9067d3d8e8ce8f62a52303cc471528f80362382946ceed0aa14a2e38d88f0a5131c7c47852878e3223c28eccedd23b14a1618f8319106e1f5c4784fad83063eb2941c1d50ce2239a732c8e91cca399c35752818c6a401429280c6a4ff097409b81a6a4fb384477251f7838647da93dc8e5220e4424770812b03123b941778422a4f3028404180cca4ef1cb44795275811e00d40634fbba18a3eec4744e359c6238d43185273813e02ac77052719df21d6a937c26d04ea49b6474926b910223ea934c26d04ea23a47a088faa4cf207440f88fea4cb1f8441b526389ce49862288480a3b33b248ec519d88a64672774cee913d5497e77489e8a36346c45c4525da3622e2a92dd1b1171949665ed8bdca4af2f6c5ef525597fa2ffa929cbfd180146be8d78c0ca4a346bc60751ada35a))) (q (q (ReplayFast.packedGroup 6 0x3b92a20c59f2881514e1c38ee0a8a340b43c888e3289f0e6c479544d83a6441aa25c35522c14fce9f988e6a893200c479544780be49faa22cf451e06404aa21d00724563c22a07d40f13c54d4e7838c6718fa496c92c8c6318f24d4a89ec3192279510687185971df63b8a90eceff243950fe37a9270a87b016c02e88fca87723e44408fc0a36717ec9e191b2a87323e49378fc0a86f02bc770543591c63cc404792a10a862382a19d0e3213950c60e98f50a85f1f94478506ba36e23ea8c3c57d230e3b82a09d3391efe3e1c5849412a7172384377938b20d5502ea0588f8a85b022c843542b8d2a50a67e993dea84f13a447d514fa7a22d7402d818b22822d0c62a8b5118d248dc63d8ba324b62ee4654931720b23ccc91e8cf9235e453c789542598e60bcc638542386ca4ed2a10c7df0d2a4f6c9ef541f9e4e019c968541d8ac615a4771540d91e65004a0689512175506e47280c71ea23f7c09d8630a83337b4851504b91f640c49758e6b20953f169ef862d11c23f7c7e24e9d9db64472753cea71d39505e6738ce9282b0ecc1dd8ee0a8272c747c18b151ef619f4533925ea82336fc6d982891eaa409c148515d86d64572a07cfdf13c95036479929521a20ad4a00540b9102444a9f8d3f111f1502673592eaa80f07540e792eca7ff41dc2fb93fea80b07540e79030a80716bc2c99402a7ff476432193fea80723842fb85b30b324ff43188e69253d500605280a31ef249ca9ffc63127fb147428b9266a7f734bc9118d2ca7f31e1c3c693f4a7ef23849fac8e31dc647042b190caa7e719cc7e853f1a4de444a9f7c8fb04e223a29f6c3b307c144f61b5913d07c20ecc77053eb819a245c06753e991d2073c9ea90f8a7cf023c09b8f50a7cb4edc2fb93c31ea14f8e2cf85971dc54f8601888fca7bf18cc4ba862c9fef238401a82b900c63fda9eec8e903ae05cc8be53db8fee1ff47e953d986320f829e3c8e5011e4f1a9ebcf7123414f560c4917ca7a74e9c7b84fb591d22394884917d025604e47da53bf91e632149df93d1986e0aec61c53cf968a05f45a153cd91d643cc27492a6a7973cc495053c9a4224aa29e3c13720814f1647286330c5a4edc4ba90412787023c47051658c1e45929e0c60f0c2641ca9dfcc3d24b6314c6548c65262e31dc799924f19f2329c78953bd91c6441494c53bb8d72444447482851ce140de15b9036a773191c3228ee6a76f04ec47253b5856a4a4a9c8c62b24064e429d9c8e30a864ec62b292a0a75f363c6f88ee0a75b0a8c7cf53ab818240fa9d4cd2f1a5a10e421b88fca73731cc638939b0e4a23fa9d3cd2f20ca34b29d2cb1502962c4a9d1c8e11e4e019c8ad870111e54e8665190a919414e7e05a80b11dc143368548836a027404c866539d8bee180483b508f91e6018c847539b98e61ca4638539998920b44623508fa11e23ca9cbd07722a94e568548836a727398472f92daa7233af483b538f8bf2180c83b51f38bfa17d48f9538d9cc2397496a536ba6d620fa9c5ce631f993a767268e9ca63b4c747ad5389900a10bc80f5387a1520c6441b87dd11e1399e73392dca70b4d14479538391c246e44bd929ea703215c8c6537f9fa618b29a4cf2726914df64748fad25d54dee47885210dde4a1a9bbc7d326ed4de60e88f50a6ef1f6c773537583a244229b9d1cf1e994dc618c88f0a6df1f8c23d536d91f61fe43ff8ee720ee20e4760914aa6ab115c23e530f8ff23b9a91acce726c233a2825cee720ee214c8a553618f364d827b5c51f23f5469669788211a593ba68d38ee91efe3e1c58491a51f062ccc7c28f8d1ed63e245858b2116723c7c7c08b2716763df45aa91ab2612412c5a8923717522e9491a8bbd17722ed492892492496495c926923f247a48ac987922d235e3c246208c3f187a31546288c4d18d23194630925d18fa31e49aa4ef19cd213d473684f32436499c778536b933a20e29b4c3df12aa0f729b3c74111e54d9646b907710754cf66d380d326794c7698e828ea68b23c43ba88f10dde1f742909344a6c740d447453618f2e3b8a9afc1c305654d76474935b9f5a4b6a9accdfd1dc14d5e62b8c53262631a46328c7b18ee4d5692d9353a49e32a465393171e2633e47994fb39f66238a8e7c6b50d7a473a9a8d07711f54d3e0b58ee49f6742a43a08fb31bbd4d362438491269723ec35c88e8a693193c0d35347a33a12029a2c741250d4d0e6eb8dd51f564d0622c8480a67f443499ecfab07bd4cee9128e3b86b611fa76ad2cd1daa49da95dc8f3107a4aec93b8e3b1cfa3c562a088fea4b330ec6254f079876313a92ad2551e0d495e5d892569edf3dbc92c5319976249628d8d1b1173548d691a8ba0a4632cbc5a45057a0ae2d3a7c2cb2f169d41465828b189f072c1458f4f7b9ef63e0a7b7cf6f2097412c91ad23520a2415e82b91a7a34e3e148d2d1a5246148763eb921ca34b3c6c8d251dfa3be23aa873d0e711f13ba67749318a4bf497c78a4f75a4be3dd278cd25f1e314ce692f93189edf497c7b7504ba4be412a91ad25f2469414692f9050a0af497c82b51a7a4be469a7c2d25f1f0948c692f9230a34b497c8d25151a4be4542917d25f245d3c6e92f8f1aa637497c98d53378d96214299ac7a10e094cce414864aa66321942c0532f91262132996c3cb07914cae1e58326a653) (ReplayFast.packedGroup 6 0x328467a9417229d457e9e88be916ba3c6456c8f892452459c5928b3b22de2c2c5908b3716ae46ac4748d7b174e2ef482d923f245a31049e78b51246e2e8c5dc9059247a46bc61f8c5718d231ec92d8f811efa4c24985924d26224c4c81b8f31199234940f681f522be521c98d8f7f1f0e2c2458e8b33169a3e345cf8bb5200e48ac7848c3d18a631949d0941718ee32a498b924f194e3c4c9198cfb235a32947ca8c7518c231349cc914100b640328afc8e911f63b9c83b8f0110b60c64973900d0316507c95f915f21c540360d4900d02e63b92a08d0371fee239c47d8371296e445477b85f7090211ec8aa87e3080a20846d28ee51fbe03246d48df11dc249ec17792ff044e5042a0dd41b11c9526e18c94c8a83709b447c926f11f646dc3fb87fd27e24454a0d882b28e641dc7e2939310ea526c240541ba4de23ec8db9155210a21a424053958fee1ff49b793b70bee4424a4f9077040e18b4842886d09014dbe31a863110ee4dbaa41c8e511d623e4403880311e623c481b8371018e00d447094c10cd6520c13a88e728424f6c13888e91fbe033414c87f70382071ca4b84450632532488a8889272a506c6cb8fda9ef3339c67483c507863b829cac8e721e635d46d4837111e6427ca4f919d099611342648ef70cda3b9496c93951ef24bfc0c5817f27c20c4c77982d525d1525e81f847b276e525aa41d48311c95316a398e65210a3b34773548391f223c41b894c111d60a6440188f30632532447d80c7006a238406688070fee1ff4335948311ce5084a62888111d247541c98fdb1b2a07647a88189257d5326a2883d8a90707040e38205298e3e9c7a89451088a0654a0654c591d623ec8db88f106e2031c01a88e11fbe19ac88a94b7291a53149c99482a98f49bc10291151f4d40de2048443027240daa62c8f111d22394a6288e71fee23ac1b89477291a13c4953548d8cd60a641398271296e17dca468da4a98b23a4475826d09e24a9aa61ca65015a299aa60c8eb09e24aa2a5fd42529523b84a5ec031014e0322a5dcc7312b231c2a5cc4091dc93f763ec8fdca96f23ec773907710b6452aa5acf0f09ee3da2a59c8e5026a40faa38d47111d604440e19178a9631f8c23f54af90224552a56cc370df230e2a55c7d70dee4adaa54cc7318e20bdc17688fca94f101c77254a591ca04c481f5471a8e22392a51d11b1d8a3fc2a50c4592145527e3e887d91dcd527658a8f451625526e10a9155019251cc7ef8630a93331241678c46a677441447454939e4e5144a49547191d60444a3884f1254d3d067a088f89afb0e841c7946d24e635f499d54978fc63692a4ad22b194e3c249278c3d18f2313463053958af63cbaa41c8fb1b4a1b0c3f1882b2905523e47481cf1e8e4fa484e84452209521e78784f91ed151c6045947111d6521c3358299291e111c1b690baa9134414a44547581163e9c088944d28ea44bea36945aa17740fc9db8111018e11ec9058fdf1afb1f8c6c3cda511cd523e475948728e2523c6c3836d11f20a646dd808b022203340638da91b1635d46be88f31f8242ec47d888128a219ac08891d5225e4e5285dd0bb11f1524e2e09086a1775144045806701fa0f7c6ca910d099611148a64d7da8a21e3c94c908707be47546be8dc911f9361ea4792cea25f019c474808b0fc6427c23d9225088a44ba6d2c631131618aaa47c8eb290e0a646dd808b28e2044447c880311e6201440381c700ce523ca28908701fa16fc2e08da506da033406383df23aa36547ef8d751bde37246ff88fd1dc236146c39221217604ec09b82c322b5523e47c82990cd60444889926f06da239c9ed88f3100a019c3fb88070ffa022c06680c71fbe523c318941b276e365c81f9221088636cc11388e911021b149418fad25ee516ca368def1be211f495e94919c2a38a4772545ba10e24ec07e548f91e6019c04587e30fc21f4484f847b11e23b9c91284450886523c474912fa20a03f41c7946d225e0764a2d548f9dee022c912919d018e239c47988810d8a19b447d92d9089a49e4772946d1dc20bbc94a82dd217552364159155213d522e77a92711dc5522685a891f2531521e475811109e24aa2a42c8eb022213c49545483a2aa11faa40c5f70c023b9c83b87d1107d51fe31a862b0fb23f4aa3ec635131e18baa2ccbb528b151ee88292bea8f341dc41f546f86e223c2a38c8e5011623ac08888f928e251bc335904110ea21cc9e3813b11c218aca3bc5231fbe23c41b880c6a8df23ac08884f1255151c6475811128e213c4953546d871e0e84770547191d6044447c84f1255251c4a3692cea8d7221443e93eea8d309c447d546da8a20444a3691fca8e323ac08888f9011613c4954880311e651c41c783a128d2239c34a866b0fbe51aaa38c8f928e219ac045811128de019c84380fd0fbe24eca3a946b11cd51d69378277280951c6045811111f221b434a88e724de09b413b8275210a444c7689470a8e739948f3547180ce421c3fe85b5209551be7d38f5108ee04ec0638fdf23ed51b6854836d07b151ae9ed8fc50c6611dc9db903ea8d3022c7a392731dc2033423b944ca7c300f49f054678e82513aa32cf272541518e93980cea8c331cc17a8c70a8bf49cc066545d94ca15ec533545b83123d42a21cbb528855166803922aa8af3bdc91154558272)) (q (ReplayFast.packedGroup 6 0x11148ac90a3218a220490b535b839e0754474888126b5456623481eb1ce14b9e12f92e722b2202447983a509da10fc9c44eb9a03e0e944795159a5ce521434c808b0862511c47091591d7251dc8fd515984be022c973948509da0acc8ac87df0cce10c4a2388e1291650ac4735159a0d63b4476b8ed30ff245648bc548b84be521497384ed05661a643ef8431288e238433393df283a10fc849541da0d61fdca625179a5d623cc1d29178a5cf521434c808b04be23e44028807243e511c9db88e128ee47ea835d0f320d54b1e7d692f6a90b097ca4251418a464a1aa46c2bb11e145e6033945aa94f102ca5354c1a98223ac08e88eb038645e2a60c8eb023a53028a7c8e11e62453aa09c12f1ea149e62fb9076a97f4024473527f80c649fa850c8eb023a530274bd1d90c654e869118faea56f1bfc95b4db59b6a2382713c8e71c4e500477281d121454d569ee90b9080a4d529bac12b26e94f16202844d08f9400e8e09030a98b49bc13694c4a81f1f8c3f2847aa8e313c4a4d54839fd20322a60c8eb11f25304335948328e21f8490887410e8e13c41b688f3299247541ed92a7072649a4473940f11f6132c967911f200651ac240869510863f4c9e2540fa19e20443f088e5262e36949db948122de23847ed90a6a8e323aca3888e309e24a9ca4188f911e20dc4a4d926911ce530433588e524ea2384a0788fb259e447c801946b1af6484485483db09964534421942aa8a70e4ca29549b8f1e526c479540f91d6503c27888f106e235ec8019483259d503e47588e511e20dc493a88e109e24a9ca4194c10cd623e4908883f21522044a64948124d2239c6d28fdf28ee3fa406450b991d24f340e790b8a0030af480053cd885640daa41d48311c946de6248953188d506e61b82c718714c6e9098838a90723aca4187e111f2200c64288f3298219ac69a947111c6467c60c8d53175e4c6ca0d93db09e20db49538fc5262e1a543188d49276e46dc47d9183279a3de413891a111d22f9c8b7940f10724e84470808f214e525c222910d1e1f3f6c9e9c95b07bd4e863fe85f727424f4aa07d213214a0e4c886516f81063d446cb80cca7431ff43fb85f71dce52b4471941f208e0db498b8cc9274231748b787e1293a201c692880516ba2b64a078b2b156229fc4178ec718924a2427d85011e1e3a5ca2883df19ea132c24090a1088a52fc8868ee924f2299a74bc5f71dce3b1c944850109f63c3c27e84ff0dea4a2c6248ec5295a238ca0f8c5d293a2ac49688cf523823a5c53392d91dd21a8c5a251b78fc24f6c3358631276e1fdc40387fd100a46dca0988e9291a2384031914127cd523613891b70fc24f6c33586310fee1ff42fb948d1dce41dc44b889b10fe216c41c92c725ce484c85287110e263a641c9838707765074a458ee0a8271f844409413272608b49f25413a0ee52dc41c84d32149450611381a8a77f023c8a7c137207d506e47594830fc223e43fb87fd298219ac4738f7911f613c41b692a724de09b413b941b28a2484c41c907728e64e4c31893179fbe148c9e180c69ef323ac273930984ea4a9a914c26d254d4c6e47c88eb0ffa1fdca4187e1100623cca60866b06e23fdc291931b27b650846d293b70bee3b9c2788319245223ec9848095010644341ed530986320dc406680c7207e3d4417184451b2e11f4886922528a60f92914d07710b620e438a92c6a63723aca60866b11ce13c41b888f911d6200c47992a7293609d4a0d548391d6520c27892a6a83f2a642ce8a96a8232c54a228b12a90723c462f88f911d6200ca6081c1038e19aca388c190532520ca08827104ea09ec47288f911ce1ff440388f3206e3fdca10809501060dc45d7941f090211ec22784cb099e1f8c770931b10720c6c1c383e4a97f2d147d68b42a83f23cc5f38bc511f22014473916f1fee50846a4809501060dc4403903727b623a487988e329363cc43fb87fd1a6a467c6a9900303da07d488a940b172a460c8d0941f168a4c6c6978f71297e427ca4f844f0996113477b866d1dc23b9497b82ef0b3a0e1c98154bf990a020c4798095297e4f445ae8b2b1562503c78c8ad91f1248a48b38b2516762c2c5908b3716ae46ac7c08f7d26124c2c9268ba7177a416c91f922d18824c449898f79199229fc7e288390636328467a8c8511e64f445ae8b51246e2e8c5dc9059247a46bc61f8c5718d231ec92d8ca9262e34948a793bf1e6606a47848cf924563c4c8038ca7176a493c5cf8c771f1a31945a68c5116664504a098d85152d4c6e479931b20ca457aa0fcfad0d4a507c0d4531b91e63bdc911915f863244341f292bd070e113c7705411a82223926bdc7e30fbe11eaa08c8f911d651c4a60866b11e20dc414c880311e6526ca0d88e711f646948cf8f6d2906317c69a8d531fee50846a491a11ee223ac4028b5d16562ac4a078f1915b23e2491488e722ce2c9459d916f16162c8459b8b57235619ac40188f31fee50840418095100e40dc1b892751f023df49ed8bc511f646dc4718299293633249e88c850fee1ff40e081c7183229fc5d79309282222044748be904de35ec98594bf174e49345de905b247e48b462093112626457c240847b233a1f8c202931b0c623f7c0648df11dc23f6493d81d7044e3b9417792fe9fb323ec4108fd8a63734949db900d0632) (ReplayFast.packedGroup 6 0x37fc6f788fd1dc23614222929324420b0c16093b722b54df640188f300ce1ff499d825f243e0acc0d5813920d608bc9be52e984be13c499d92e9100a202447c88f3087e5332974d33b09e2097c9748eb929ba200c47994df0fc61f7c3f0847b06d223c275cd2e91da63ae40e1912329ca239c99d84f104be376c479806721d6431444e93db29be1f84a4f88f11dee110c85094d7237e401431a88e1276e398c04b82b924423d447a792df1b0636747a9932303ca3d54119900d01fa51b48578455213d4286850808b1fee0dc434685f72501537e75c81c329ca239c12f84f126764ba487593db113a43148918fd92142022c34694df0c594ba6278911525d21f8c3ef87e108f60dc447852e9a22a3ae40e1912329ca239c99d84f104be4ba47ec869311f2533484c88f30ff21ffc7e993df11c2025c81552e991ce022c81f93b7026e4ba46d24ddb900610fc47c54e5a67613c412f94e51bb6201440490eb11e5376ea728ed3267613c412f8ddb29ba200c862926f11e64a9ca4787e310561f7c3f0949f090623c477b919d08ae114484190b8a91f097c27894e51da63ae40e191232676376ca6e87fd100623cc93792a7218a523ca6b91bf27ca426490192211dce3c047668ecf1d9220e4859839b27d1389e4ab8482a7d323cc8df806726ea4fa481b84512105523e479806704be070c0e3912303823d1c045948f1c4e5034a31836729be0334240862b041e4edc1014e27a89a51b2a31c1c3038e448c0e0940d1ba2518c9db903ea91f022c12f94dd24de4a9c86281c703821a6481f948f0272220471388fb06ce498a6edd4e509e2097c6ed882b0fc223c421f88f91006431493788f3254e0da43f088f10fbe427c9aa919d08a2420a6edceb90386448ca728ed3267613c412f843f088623e440187fd218a49bc47992a700ce376ca6b91bf27ca426490192211dce3c047668ec9201a23a4440908308a23ebca698e2903a23b926edc43f11f2200c479806704be13c4a72926f0ffa110c2228eb90386071c89181c11da64cec7a3808b1c4e50346ed946d1fbe074c04f862d29a611b4066540da81a23c4a6f862d24063b9c764836d2635389e0458f4711e6019c95390c522461a349bc948f110223ec2288faf244620e48598e27252a51b4a65c1d32995389e71394011c3a4182875c8f91f760e9487e503791e64a548688e2f1dca40dc70782c511e243ac96254758ff2479c9b554e58116445427894e50fc61f7c3f0847b06d223c2a72c25f222a3ae4a72912328ea426481f4ddb818e033c6ed80ab013e49cca36839111e6200c47c54e584be13c475c81c32246022ca3a911529be51bc31593b7207d537e7ef836d018d518e0e1912323ee518c7ef8367018d51d699d84f11d72097c0e1912328ea1a7434b897d1e923de483594df29ca538c47c901f299a0e441d188f3133a4db49bd8f31012e53449cac5f711c15346a688630a6f73e9c81f81d3040e04dc7708483090223841ae895726f5538e40188f30736200c47980670fee1ff42788eb9038651d434e825f0d2e3de47a4906b29be539447d897d22464ceca7094e3012e4edc30e88e122124e542fb82071dce41dc2418839210a255c8598ecb11e243441b786f9258953963f1882b22aa120aa71ceb9038651d427886971e921ff44be9123283a18c2a70cfa728b65012a6fd4750d2e13c47a4826d11d210fc12f8f7911f6111ca05512f94ca4e7c5335475a67613c488a9093011613c412f880311e6019c7a39475254e1b347d3944d225e5012a3acf47100623cc033825f28e93cae79588e0a9bb23e47dd92a4a9b73f4c80254d9986e0afc61c54d39fa6534a9f2c6330c5a4f7c9db93e4a42b485447454d78d2e1a4c7a4926f11cd4f96470806127c9535633f94d3a88a39c2a68ce692705533e0e9902ea99b23e41d2901ea997027c85152e9a8ee2382779c0c7019e37a4919cd971dc149ee04b903ea37f019c28f91bf27c93f6640188f300ce4f6c349862d21324f9629488f10a3e4f928afcd9521454f96470809722f314ac28f88e105724a3a9bcc12b26f15036a0693ea9d73097c75c84f12676511c47c843f291723e41ce901ea88f4cec12f92a9288e0aca99dc431100e23e2a23c25f100a1ff4a42944711c21a5c28f866726754e2618c839b07b1531e73693829af720ac31852e79ca2394c8184eb99d724b9c0458131207545669418f50a6b74d6c47450bba44a0d6c23e535b9fde4b6a75cc25f25ce23e4098921ea90b04c490f50819c3639c2973c25f25ce4204a4288f9087e10c44048eb8a8c718cc3158fd31fbe518c4735485900a4b9e97394850116097c9ad84ed087e10c4159944711c251dc85d866722b218aca37c7e128de35ea8acd3b7207d4cee3fb921f276e4cea85dc43f09da022c12f86d706da42ea9add2e7290a022c12f88f926b645641598667100e1ff43fb921f288e4edc4709477267751fc31a941d11cd4ed69db903e9afb07547d351598116097c14e84e70cce201c40187fd0fee487ca2388f3276e2384033947728fe18ac31a88e70fc620ac3f08f451e8e23c48ac93eb06e211fc04f8d7d233a03f49da908326754d6e47c94850116097c366868d11ce4d6c15994c706da03329adc8e70116097c14e84e711f6201c40187fd243e23cc09c806703564d6c7d38469222a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae4aaa549591d6199c46f9304a4c30db4930552f90064c6e3a08fe49f0f4ce47bf8f872636239c5e394c320b2497c91e8f7b235e3e0ca978c3f169a31447c68c65173e31f45da925b200e525491c556991f2200cab3c8cf223d559627895309d274a247499286aac710341b4847aaac315149505193a836464c479554baa96238aaafd55d094e43147e0555d888e2392aadc8eb0d6a4bd2aacc68f0dd5515ea2b9064aaaf2014974555591f643cc7d2555386d223c2aa8c0630359553e5ca9283172d522647182552911546647381cf2a3155361b38445252554fea9f88e2a4b331748db9258aa9709549de4faba9fe4584a9e83dd07623eaaaa4d2c513324a2a8afcd9b22bd392e3c1911e9ccf239c42b8e67270139267248e4aaa8f03647884f999f3248e46538f97a49e3e5ca5d8c74a24b238c1339124aa8b11442425543826a0504319554191ce1ad489392d6aa7f4a5c49c9086aa7b0f844b283d8aa77251c3295539a21224c49585537877654da9c0d38111cd54de1d993611dea3b82895c8e304aa44aaa9ac8e911024b6a9b1c25f04aa4d8aa99cdfd213950666f79418aa630db423d4fe591e61bbc7f24f23888e3c8a765cd951dc13b1e7638ecb229554be5998b3516564e94828552d9d7a3974773504ba096234c47d552b83864aa280ed273203a0322a94cfdf0191549e7818ee49bcf11ec6f38482a9af238c08894d6aa4b4ce47ba9521225d45a6222836107260b048b4552395322a5ca0f90e311d1548654c9025152d547e4708d8100263dcaa8eca650142299aa8dcf872635546693990a2aa2f0b1c4705061a8c252a40a68ee49cb72d1431f8b42a0cf092c8335239995248e47898e5aa99f239ca6783d907263b847ed845920c154562228ee0aa27159c771551183b23d42a87c4d107b55436a8393d1203253f27dfcecd1f7d542e7ef852311e20daca41d483018d542631689890c5d541e1c383b107b94f46770901907260f627afc8f111e60aec7af5101a2020744738541ba8364f4447051d1810e3b8272dccf91e65481e01992069cb3396472d9404a947528c8e8911aaa0b183c30990f71fa550764d0941caa0731243868c46a36b0da48da5013a0262c4a9b3c42d26cd540613682b2a9ff0d4ca7ec3b707b553ee1a9844f08f953e688683daa9ef235c47d54f5873210b49be54f38b2a166c87654f18736421aa77c447087e4b3aa76cf31276e40faa75c6b50d7223ec93188e6a9d31ad435c88e708a223ea8bbc42522ed539e79893b71ea14dee2b288e2a6db41ac1594fe79b5e3f9a821c44b2085538e47586991f3d500634e9096a0bf1d1c1ec506391f2418c82f4f8991f21ad48e788e904b6405279ac8fb10aa1e6c4408ff09dd3201446c9077108650eaa56c3b107bd4d4e85483d8a167031c7ef91faa4f7239409b927aa7cb4f948599352a6af4f948599356a88f511c85994ad27ca3ba291dd0b32475469ea2394ad234d3e067c08f349efb3e047be50499f02412292fd4ad24bd3dd6a568f74a2a352b48a8522fa95a48ba78dd4ad1e35415ea56944720ad3e0ea238f829e333c647c45339a95a4ce27c5d0b31f1548e68599238a0a3511c8284f33a7ca3cca8d4d3e523514c5685993149e2742cc78951ada16646b27b7d447295a3dba98dd4471611534ea238b0a9e3f3c7c59353558736475c9f4527ba4f623928b6c8df11a60f7c8b692a6a8c741ac7e994c511cd503634c91faa7d30e7c1ce92cea89f1d1c3a0944f07b13b3e223919d10d2453285cc8052676069aa47cf31207d4a0687988fb0d7a1ae44738fcf11d142be4be9316a6471a5c34c868d0902239c0458f391ea7083c0665479900a51e270ec8e708ae38747384d838fc214a43184fd19fa2239a827c8f909de413a8a0c8f10dde45026bfc1a7035e35fc6df88fc9e9f238c8e092e2a9af097c0459298a1430c648549286a1d7233c47d537da6fa23e29fcd3f911c54c7698e82889bb74a0c81854e591025372a6fcda927c13ae624484baa927199c3754fe79c523f9aa45c8e5087e4422976c8e925d6264c976534f82de4d3a6eec8fb25f24b0470b84871dc945668ac88e4a06f1bb49384f778f0e222488f4f25849643e2791cf3129494a0e0ed928311d13e0678f8f8116563c8c589894516293c66a568f1915662ac47928f76a977320ca5d8c84a16733241b78ccaa7cb349c99d8d249e3f3c7ca23caff276e2c02a56c9e5295a23c429689e2a95b279402189e29e472c947914f77a6723dda9e8d3d1295a23c27ecc51f0bf618aa974c4f126764ba412f8fd9288e1f8447884f1100623cc1b49388a88f13c499d92e904be511c7ecc8f907524df621f901ea88f511c0e1912309e24df497488030ffa1fdca2888f3237e3f649f292031dce3b2441c90b306da0f627ecd37d288e070c40188f3237e019c8918fd911ce4ba444d94510fee1ff4278933b04be1a5c7a48f7920d6507413688fb0c624edc9c992211dce41dc780883922aa42148598ecb21a24a541ec8fbd1bca40dc6ee8dfb1dc202149bc544789e24df499d825f288e522c21f88f8a6fb13c499d92e904be4df445683a9087e407a9bec4f101164ba412f88f91006514444d88f300ce516c07e937d0382071c0459451100623cc03390870b7e03f4a49836d019a031ca6483df1b4636547ef8d75062a) (ReplayFast.packedGroup 6 0x3c6478f91671641553eaa788e4a327464c478941b228623ca824cb5520915906270910d26d13abe7598eaf1fa651f286ed0dd11d558fe18c95c5219958f618a831d11f93c6678c94d995b6561456c5143a2865364470563b9df64702b1ccfd323b23b5c41e563791325372b1ac8f9110a447aa9fc39b2a7d46de62b8c6918d631748db8c50ac6708bc94d55f9a1da57e4771563181b64434770962f889e3e92ac5d58b11f158b671c92f6a7df222443f93eea41f2374907562b9e6240fa8e2c0992389388671088f8ac531d04b13c803106d58969378881218a4e869d088faaa2f1be4a8b561f91ca073cb0f4e219c421094952562391f21e3442492ceac43328c8548ca0ac3f094c8a251018816239c88094a6a8d351a48c4561da0d649bc7f8550991764b3c440825111d15816b0288f89f7f18ac7df9508ac370e1c1d883e4ac33557421f92ceac2f23e413095b8ac2b4cec44e94dcac274edc81f56118cce1a34375558f8a8a563ab07d2cf1da6444ab06c8f92226267c7e0515d82264572b05c74120be0e6447950b38d3242cab04d1230cc64aa2a59c8e5011e52cab03cc4d249e319c63b560584c656eab01c48b04a24a92b00c7e310e611ea914d22911d54ebe06393af019157fe46987df26d557f62c1862cabf720f476ecedd1db24b6a81bc8e325a240dc8e055f99fe640daafbc8e7205e253c83a4edf9dbe4bdaafac36b24e93d2e7a5890f25bd57ceac2811d1f3d57c66d68d7eabdf45f484e8fe71d96137a87ed33b100643f2af6d27f11e53b2e6ff8def1d954eb6ac29123275957ae18c83d8abd31bac97a91230565437e47390df1ce241d413f80b311f93726270911d876e0f7aac6d2732b1a4472a6fd3eb29be031a879c28521e6239c36488fa9bbf377c6e483dea40f0db490355e782223e8aac3d5871ea14a0614d912325023d32840cfe72101579633391fb0fbe1804a2293de9f0f139447d537b9e4e019c9bd92a09e0b2f1c78c8b211e3e2cdc5ab91ab174e2ef482d923f1efa468c985922d1e0a310499c8f7f2a362c745998b53246e2e8c5dc9059247a46bc61f8c57261a497c7bd90511f0a3e345cf8bb5200e48ac7848c3d18a631ac92e8f86aa935524478526d88a2073c936554586da5512a7ec1132bc245841aa94fcabc70d8c94955e187ba0f641b1910cabbf253495855dd8bb61baaaedc81920ee4c3c3ea8836abb3103423e53d78fba56428d2c8f9100a3f027b6c8fb1eda46949eb55d7a41a4712a28c4cb1b5a3d64144931fa63e0a4278ac53b1e29564699d9590aa5754ac47554f5a9ea23e2972c8fb1fe2268c972502da05a514447155d59bda4d62ae9c57911cd573e79395ceaba3473c952825711d1573e81680ef254157367e4839d2541572e99d88092b7223ca9f2d17d1c064bf27b7c6bd11ce115c23f8e1927753e06a0d8f811e323dd47bf951b16463c7c5aa91ab174e3d94985924d166e2d4491b8ba3177e416c91f922d18822c745998b4d1f1a2e7c5dd9059247a46bc61f8c57261a3c6c7bd9051246246c45db900724563c2461e8c5318d64974a918ee11ede509492a935727ca572662f91b718b9571e4188e9ba1063a6c88d55c58fc223c2ae1d3db11cd56b6ad688e8ab835114a3e4ec39cd241dc7738ec3107d4d6e4748eb1110a4d6aa36c9a125d1533699d8805299944ae471912b28da0e840429488ab7f1cfc94555bbab7623e2adcd5b911f156f699d889729b956ee21695b98732407aadbd5850da656d683592a6ab671cfc41e55b1a4c2239aad7c8fb10b21e6441392e4a3a723a444491d2ab5b220435c9030ab570d4c9a055a9899623eaa93c4572a4d55c6478837108fd43c6aa590f12ae223a2ad1cfdf2a52568c6c780c6a3a3026c8e855a78c56569689186672551568e7ef9529018e37c48f155a1889e1202acfc8eb023e54aa89fc03f227e23c2753c8fb11ce4e0442b8ea71fe15676ace8095010649cc80c80c8a6971224249934aab3b031c067809f203144fe7ef8033227e456aacdc52323f542ce7b590b2a23b3b8493980af27014866019913f243143de47990f71066204c88e853b11fd56667009294a03b239c939901d27d6364c8515597a88209b497e530989c64c22acad17911e1424e47c84ef2125564e3ee8836ab234d9c41b558f885a23caac6c0a1270150be01a942f2b11562e1ce9014ab1300cc8c2cfdf0c5546a68d491849e3f3c7c59e54d39e3e2cea78ccf1929a5561e30288e102822392a28d451075223e2ac2c11511c6177c08f88eaaaef147cabb54d5a33a5352a3ac7ff28e9531683594c4a3e726248f9550b8a3e542a774cee911f14cf609888e4a2df45bc47253bb8d7a4eea6cfcd9f26793f2e7e588e4a0cf419c4754fff89ce3ffa6bec4471af93dde7bb88f8a6f34de447253178a524c5a9bad37511c950d60459434a37746ec47254778a3e51da9d1c05f27454f9e9f388e4a19b4cec8664f6b8d363daa910c8052441553604a954caa7354e44724f259e4a23929a4d3b72691521ea4388e0aafb23842b2957cab07123c25d55819c5a4a92abfc4591dc155f628f9578aaf71d0c41e557991c215148ad55778e86542aabac83d134620da987c7ff261d3bbe08e8eeeaae7200c9675571910240c292ccc6118c6496462f556f87120e54939556d91d6199c46b9304aad7)) (q (ReplayFast.packedGroup 6 0x530299ad335109d497692e8f37297631eab4dc8f3190a5a6a753c88121063a9c8ec86b2a8bb51747718a650afa299a80bd01711d535f65a6966ea12b41dc8674ed38d7a3b4c47350178d1a405a769c45702924eea768ced11da64252a3ec7df28554e9e1b492749def4fec77b93a6a1b713c486d50e1a15220da9b1d31123255a7696d8e6529453c264748be728b248ac78454d5839e535286dc8eb0cce436c7c3969d11d64d8c47386bd25214d8eb4e88eb0d2e436c4728f8726c63cc49ab8fa712de23e481a88e9088611a4a738f5121c204dc84c88e10fb225cca3e9445277616249775357839e23a481a9356a42f48fc916532fa65e218a86dc4e511f5451e0988fcaad3b13c4b4e5051a4be414286bc87d0fee454ab4ed69d1f0e23ac86b88e70d7a1a343338f4ca1af2394b4e8f8721ae451c8a1896f08e6044c86d52f5839e095447592f50d1a263497890f30d72485a97ac1cf04aa23ac86e92f521e61af490bd51927ca063c90b50db91f223948a18445039e3cc412a900911d63d1ca2f9105291216fc2dc940b222a431486d90f51d1f4bc44c692f4a9133d1c88281cf04aa5224aa590b511e637dc0c7966b257d451e47586671e622394aae969d1f0e435c12a88eb1f4e44448a188e70d1a3d329f5c66723f251fc3f187e111ce23c41b893eb041e11fab45c8e502725a36224903ea1af13c486b88e92d3a5a344408f3111d61ae472484eb12c6044c333968b1e9a4bc434680cd018e239c472809f01563f7c8a3826722c2421c8928f2700ce23cc401960d1f863a3c6be94ed0fb23aeca9a9031253a4dac41b8e411caa38d47239266a52f4a6448e92969d1f5574b458e8ea1af5a74b4684f121ae23a2b52ce6b2945435e47586990cce40d2b46c4eb11f13a3e7478f612d1a435ab51c7e10a463692b50c83f27be36949018ed91d921804773553f80ce54fab47cc831bea5a3aa82d5052241450e12a9142ad3f37cc6ff9298a3cf20dc41c92030c5a3b443fe91e6ad3b139447d55718fc61f84ab854cba996239aa8dc8e504ce40faaa3cfef0ca53e7615d8f9ca5233d344c392f09d4723cc64294a92471584ea7796129d171f3c41c54899e8e52228a3c8f911a2239479882670262451ca528f231ea223a4222966b2506444444088f32b5a445472480670b6240b47458ea31dc64a4477d95469eff3dfca8d52b9a57225dc945569ba84a48e2b4cd283222254d2b4bce2f1dc95a56ac292f0acf7019cb3d5693a22223eab48c1b1046603f2b47cc7124715a3699b856ead1716e49784f8789d623e44678f86ad132d34b378bb4a30f299453380af230d5a1e1339484a77b093c9de4e3b88b238ea949c2fb25255a1642e8ee2a30f2994533945d2a3a461a828cf7b20a15a0e6ff917aad03367477055f783a657dab3fc38b295953667db92fca0a3495482894d92631595ea0f925ea49f493cb2b567d9ef641427cbd2551f2d59eeac2839b210d59e644290bcac5f23ec245962eacef37fc8af8ee09b03208426f5673990a23cc705946127f659cab32d10d07c540d681a88eaa40b2d140bb8b429b3f367c902503591a240d2784d2311e1246c4b32931918a649546c05443a8865992b3ac09d01a159ce91c8f70acc73b84886835107c536066358f989ee723847b98d81001a004447e4f999e0e319c92c8c7d1e6e3e627cacf952cc559c691e91afa35e596aa2ccb4527722d0a7c6d6651f1a3c24b339458a9a7319ca69566f9f1a599ab36d23d24563c168d78f092cb63c1274fce9f231959ae47c88d111025832b34c8f9205a4fa44d392b29b3f03546cf51a39e125992782d6652471464e7c28f8d2cce2ed48039245235e596c91c96651e12494e915925317ce4c649e794d9a46246c27a5cf4b11c1553e8d7965b18ad46a63f18836abb30da4aec51adac5223c27cbcf0718ce496463b8f9718ea595c7ca8f132cc633e48d68cf71a6a46a2b10d6212a9e53648c98f04a4b3464c92c551ba9b2546a7c0d62129b2553c7c05447a9b2464cb109446a34f53648d35057a9b2415a7bdd4d91ef549068c992409f1758847c54f07a3263c1a98ad621262949368c9924ca363553c8d85049a092553c8d14f65aa9e41247b25667aa9e2e7ab32d1931879598eb108ca49e3f3c7c5aa4f199e322c8ab30cf1f16ad597eaa78ba2acbb553c5d3565ba32630fab2cd1931881595eb108ca6acab588465456539e322c82b28c7410fc220f2b27c2e305be4a3ab26c43f11c9592e69a8f6cac93319462694d398fa534ab03c837240651d43164e279c4e120285bc8e11b3242da9abc4eb11f158c647d80d72c61488ea748fb711d1381e7058e072246488c41e5373a6e623aa8f1c08323c53a9e47386911d4d3fd67fa88f8a473588462b8c5318d631ec92d8f3724724d5c65395c92c0d591e2288e70ac8b073cb21c8e501163d42aebd5d71f4d450e0e78f38a1a720048695217811623a40e78e712146546490b8df701b64a42802c6972009404e8098b14a74b3134a69cc611f3358847cc55cb900a572a7bed0a9205a0f627cccc791f31506e47481d911d2035c84e4f11a26645848985133876e44ca78bcf1711cd3c6e78d925f1ed22a6454b95231b323c4447150499e3e4124a0d88e91efa396c5ae541b9e3e4f3c8244f1f9e323c7c590941b11ce534c9d28b2aa837) (ReplayFast.packedGroup 6 0x363608988e50116031c0668d7511b64bd48b78fdb215236346cf9032a7d32394222955d25ea4fa47e183df11023ca26cfd2f52442200c90f8db9031623cc1cd83151b3e03f29b6d5dd26da40429dcd3b911d1576ea0c92149ccf399caed4f9b9f363e1c8cf56a796a25982723cb1d1e3156861ad95a09cab065c81f553fa76e17f48ac8f16aa4f409c2514ec38912405275acd9d1e95587e212849109754bbe475898d21b955fe0e9957eabc714a43f08da4ab071094ac154cda99a202447953a3a05a407a8f0c35723c1466e8cd88e4a86f22b480f5309a61223aaa8eca6514ce5474a1b52599db644829dcd3b90309501e99d8805203d4b067db8e1b9f4a386c960568782625a1c3fe922103163eb4a2d9406abef239c04f95f69e0f3c1c92c50f18d2242fa9d0ce2d27414fae347955aabaf23946ec81d32bad4a765958b4d1f0a5224809967ca68f4d1c8c651439f6e4882a57d07710fa452aa42c1c3290952c647995050a3a52c29bfc7e30fbe11eaa4fd49f26fd5a86a4f96a0a1e709c4879946b295e23ea7a3c8e504aa036c1149105088a575a840c02f018d597e13882b2acbb58d4773565ba4f623827c9c367088a1202799d26f05653e2e7c58f32a62b4c547994f1f9e3e3e4ab30d6611f2546ae78f91aaacb359848d54f199e322ce27c1cf19166d594eb298b369ef73dec7c14f0d9e1a5962785cf0b2cb53e4e7c9965ca35746acb2e4f919f22597a91bd2372cbd43de41690f6abcb1a64af255e9abd24a9a906d20d11c5535613694d4a2db3e1c8b655718fbe55c2aebd5d711c951466f69450a83b1ff4a0e50bfa17e23aaa78d4f111c5435e86b88f8a74f56149d3513ba2762392b34c39d2cd1587613a961c9c0b3814840560389c6580a9adcead26b54d5e81683aa9c83448c0e55667a1520c92747ce8f11d54a5e94b88e2a5234a4447550b79b2242dab00d55d2c015136a2688e4a31740b48c54f61aaba3d82aded55d2b794bd697a88e709e2599c7c38667202e139447d557391f21e3cab952f589d64bd427896671c823e1c47c811326aa139447d93570d72502c2de8e8ea6af23949ab8f47011639041338f8711d259140e79143088a441407e8067031e23cc95f90c523b94bd627588e504ce022c08994f111e6599c72084e511f64bd4b3588e8a96314fc9465489968a060c5a152f591ca4d5c8a1844508e611a41339645011613c4b338e411f0e4bd4ac2948928bd42fe35a8f4cac8b59144725357acce199c9ab564991e2317ca4c9648a6af599c278935711ce42fc35e8f87252148368b0954aaa731ad494850bf89ca23ea6becbb5166635f2b21d12321314d5eb33866726ad451624d8ee0a6af599c34b84f111ca099c27288fb26ae4514b2150058d2e147ca5d88f927764014a2293df217e527aa5dc7d90c0218aa8a2c8e52cce1a5c8a2896309e2139447d935709d623e481a94bb088611a47c395c127764a42a5dc8e911ca099c93d94bb26ea54e490688e1276e04e484c94010fc652c423f91052bae115c7db8ee509364afaae0d3b7026e426447087d90a3e57028a2d6670cce239409896670d2e13c4133914511d2073cb21551b8fc258a28a2d14509ca23ea8a2c8e526ae40d48a2896f11f148be35c9290a00b183480255e78c1240128fdc803206544ae47c926f1f81599e27888eaa7ab23a447281cf27aa40228dbcc69236e317a7c7cf8f2ccd390672084e511f53906720912b2aba239413391fb1e7313c4ab64e419c8244ac27588f92aba23941338f870d1a263447391431e724a0c27895e709ca23eaaf3d1fb2b5a16ac978512b89e223aa86dc18925f93906720866721b62394045955d04ce49ec4708f872256579ca3b512b89d623e486d88e52256022caae922f2a364edc1338fa7228e39047c3862b0fc61f84478837108fe25c447d91fb253a4fac43e94aea1b75574a5d912b2aba2394720868d11ce450c4748267289a022ca8d93b71f4e4a0c86d84e509d6044c47d88f91e8e47ec440916121e253849d195e2a25744ac27288faa25713c4720869722564edc333955d11ca3e1ca9c91111e9944aeaae88e504ce49ec72084f1245e199c470851f225613ac47c8697206a23a47c3896311ca099c86d92ef11e64e0cb0f901711cd587eaae91bb11ca587c87c862b0c6a04e43f18eb51d86549c23f52ef9c8213c433392ef2b0a13ac47c8697206a23a4472808b2a7d52c6b0f94b0a5df1a5caae88e504ce3e1c8fd92eea25748bc27588f909e2390434b8667206a23a44b1955d11ca099c7c3880311e64a447d1901700ce444489588e7228a52c622c94b10c55390627888eaa4f33af493c529dab0a0444977550591e654149ef522fa45e5574a5d54f180ce53c2a5dc8e529763caa8fdc8e522223ce28a3c8e504ce451a917c8e5011648bc34c955d04ce40fca5293b723f5476611a88e8a7034a0c8889380a97723941338137012e40fa725c87f1c9548be27888eaa74b19847ec5655a2fe23ca92dd25b2ca948b69169658a73342a41f05335acfa464aa63d393298d52d6a5a88e09d1b3aec7464f5fa8c248e2746d55d1d1a3d7c99a8f60ace7315c634925d27f63dc4629967318ca3b9463e9399274950063ef94009c6759f49185151a2a238cc917515791f6223447d86c322ad485e90b9658a94302aca504f378456))) (q (q (ReplayFast.packedGroup 6 0x457434790110116552a8a1c8e5026243c421f88f908864bd46f2835321520f7c8a18ded08f9481e472843f11f255749aa515d91ca04c4878843f11f2111422192f522ba481c045836d11e2238406680c7289e45bc7ed803b005e450c6cf90bb220a4584aa58f6b237d406e80d88e50262462421f88f92aba4bd435a9355299a1a3ca9c95592bba555c0e19125259e3f0415988e11d42220444288fb2cf602148968fab26d242a4932d26511e159ee34791592cf623cc7ee878928c65502a66d55d11ca10fc47c935502624bd4045836d018e0f648b7803b005e367c9f4501ba3122394222969f20361a3ca66926b0d7a577447290f125ea110c22288e9039e51ecaec88f1026210fc47c8fb3228611f41a99633ac6648528a1d1a9080e450a935c8e511d2073c97a88fb050658c484e54cd91ca10fc47c955d217e555ca66926b1f814626472843f11f2111422192f511ce5a7c8c494312ad6555cae088e9039e09b4a3d90a32bb648546f483deab831a5c47388e5087e23e422284432aba4bd47e0888124de23ec8458451225a44340e98e712b823d42ab5c8e723125a7c34b943111ca11142219011224a2384ab588e9039e51ec47388e511d2073c34b843f088a110caae92f525223f3c80295db2aa955ae472844525ea48bc94888fb21ea53a4ab5912d221a457c94b543191ca10fc47c955d26a951ee474845708b23edca3d56338fc2546c41b88f32442019cb19569f91ca10fc222955d25ea022c1b6945f07160f7c6ff969f2c8b3dac799d57311e5462647388e50262406c8c488fb1e6650b4b2288e8a85b239421f88f92aba59ac35c888111e64bc488a80670b7a50b2799c8e5087e23e4aae92f52aae070c7998fc0a313239409888e7088a4bd48c4912d286244328c4c36d07bd53360e18ffea037239421f88f92aba4d52a0dc8e528361af47944fa1a4e63b84473916f276e3692859d16f1dc1363646f90329e5723949db81371e5618aa878c8e5011643c43308d8d21663e847dd901b11d6045c878839d11ca09ac97a94cd203e06940d081a301fa516c8c492af207241ac6ed54cd91ca42cc13590f120361f7c97a94cd11d6045c1ce88d9106e42a4b4183d89b1b42cc21f88e49f43239404592f521660e74472826b1f4212ec87881a3207d3e86859843f11c9406e46f92f511ca42cc13590f12036533481990a90cbe1a641ce8fa106da0f6280dd0b3087e2392a0dd0f50d6a506a95bc603256d57e677185672bf143c608990f121660e74472826b25ea406c80f8d8d2d16065c954568ba1660e7497a88e504d643c480d968b1bca0f7480a8dfd238a40fa6c6d0b3073a4bd4472826b21e2406c80f87df2d160f6446f86672b220dac478501b91ca10fc8594f9b83ba3b92b48cfdd11c15a2e47290b304d64bd4b4590f1073a022c7fe96911caa407ab48c43f11c93f2eb5188e0ad17237cb455363a45a4d8ab45d0a92166239413592f52d1623ac08b92e923fa4aa2b45d0a921e242cc1ce88e504d64bd4b45901f267640cab45d0b3087e2392878c8d921e223ac08b90b3073a4bd4b4583d91f962394974968391ca42cc13592f501163ff41b5903f1f4e448c8fe88f1032a266cb14968311e55a2e46c88e5216609ac97a90f111d6045c85492e923fa4aa27e5c8e5087e42ca878d0f11f96044cb4550e9a06a23ea8bdcf5125325a7c8bd568ba166239413592f5087e49ec470950b011640fc9db940c9f97239409890b304d610fc7e550f191b642cc1ce88e504d643c4474968b0fbe3c4421f88f121d2238404b813700be4abc08980fd2d2208cc8919591035143a678888f10d32148c874568b91ca04c4859826b087e3f2a878d0f111e642a48fd50f18226236c47290b3063223c4333938725d243c4473968b0d3243a41b69208ad172394045826b2d162274089839d02625a1c7a850b391ca099c859564bac963e6a7b6cf6d1f35566e7b68f9aa307460c7cd544ba1524842905d53707b547b6408881923d93c4618c8f1111e54e16854920e9f7b220435c8ff09e2342a48fd50e991b642a43ef866723cd47ee46d91fa9ed70e6c03380fca37f23cc3c78fe4a16742cc8df88f925ea239493d88e11ed623ac87481172246070c34e851f11b21f7ca5d95572792426441f9203215240fc83b808511f644b47888fbd27093dae85991bf11ca3dac045903ead07044c472808b25ea0e6c9c38fbd07b2379407e83632d0542ce47c88d9237e49ec470914711ca022c81f93b7022623e497a90b311d643a47a494c12aae47f4891819520d6431485487df2a163694473944d2416512ca7050b3a37e49ec470914711ca022c81f93b702261a64859959b203546fe8df88eb25ea239408b90e908ee557447c88d92aae47f47be92cea37f46fc6c6869b11f2236c33381171f45536647490f51da653628dfcd8d11ca46fc7b5d3b7026204dc7b588e0a37f363423b846f11f246fc402921ea37f23e446d84772aba4bd48198f7d259d487e3ef86670d36236c97a88e51006487c479839b237e0f6485491e69bbf4fa4474521f8d36236caae92f511ca4ba4401921f244223cc89181c503160e6c9c490111bbe0f7c478908725361dd43ee81ed225a369c6ff8d8510f623ec8e2922f10ae437c4744d8d91f211dc47284450226239404580c71fbe36349db815f2819) (ReplayFast.packedGroup 6 0x3d4421f88f92aba045c97a946d11f6201481692b3218a0e6c1c59439088a110c95490b31de60db485d9225076e53fc6c58ec51b964af2a36d43911ca43c421f88f92aba4bd4b4f88eb04be045c95491231e9251b47b593b703ea065409b88e128ee4da447d88cf22a603f4895945b11ce23a46d28f470fc647228a9c8e5087e23e4b4f88eb04be4da447d88cf1ed604dc470955d0736454c47990c51fba435ca605369a8722394878969f11d6045c7b581f5026e2384a3b812b25ea097c9548189032e4edc21f88f928da110c7a48dbb22463de447396a31b4a23c43f187d906d24f1423e93891dca130426484cb1e064bfc1ed936929b63714854902d29be0be48904f6b91ca022c7b550d791ca10fc47c88cf2872147caae92f52d3e23ac12f81172552448c7a4902d22a6435c93794db11cd3dae7b588f311ca10fc47c946d2d3e23ac12f811725ea3d2483592a922463d449418edb119e546c478836922f60f64894944b1022427c3ec919d040e3c5c473945b0d263cdc474517b91ca10fc47c946d205a586276dc36d11ca5a7c475825f022e23ec7bc88e725ea419c4748f511ed623cc21f88f928da50e4222955d2552448c7a4967f1db60f7c9a9933f09960edc8bd916f1b36427c3c7869301fa4acc793805f110a49dc47086ff28513b6e47d88e52d3e23ac12f90f11ea2045c97a8edb11c2017c93a88f11e9636748b08fab29f60b6c170928ea4eb49d447d8edb11c2017c97a969f11d6045cb3f88e504be43c47a884452412519cb278f4b29f65a02a33d2f511ca5a7c475825f022e1f8447d946711c2017c8338f5125063dac479843f11f255747a4906b29fa3bd46cd8d9d216a4b7c8e995f90de23a4aa7ec8e52d3e23ac12f811721e223eca1c843f11f251b497a92a9205a071c22284432aba45847d5910d29f6113c6e592bd218a4aca93ac8fb1db6238481692f52d3e23ac08b88e521e2097ca1c843f1ed623e4a3692a9038e110caae90b322de49d4a7e94fb244a0edc6e592bd218a4aca6e5ce151b96465cb33932b08213b6e81688e52d3e23ac12f811721e23de44738f511ed623cc21f88f928da50e4221955d25ea4aa489194771fba3b6c47893c51d8a536c7818f9b1dca427c0ee91611f5642ac92c957aa9b71a4ca6d949e9d8b4bd4b4f88eb022e59fc472825f21e23d4422290b31de645bca7e82e129f53b6e472969f11d6097c08b94391ed623ccaae8fdd28ee40b47bc88e71ea24a0c21f88f928da4bd47a4906b2552448c3f094672d4620f489085f71db63b9ca4f8fd31d8a1a4c96c90b3015e03327b5c8e501163daaa2dc43f11f222047e14f6b80ce0e6c472969f11d6097c08b843f11f2111497a8f4920d63d447b5945b2506366c11488e92062220447d910d06da0f7aa36c8e52d3e23ac08b946ca873239497a969f11d6097c08b952aa77b43c4b4f88eb022e4bd48e493bca87723e4467943aa1d723e44758f7921d650e2b4fc8e504ce5a7aa42c47b07b21f8c9c2569f91ca022cb4f50978d2e425a8a9d02d0736475c8a9569f82265a7a80dc8dd2349405e46890169f372394227844d1f364582991c7e123f1562e23d8e1709015a7eb4f92f511ca40fc9db958b0cce4c8caa990992035562eb4f903f02622392b4fd69f11ce562c87892f511ca5574221843f11f22374a4286670d1a3cac9db812b026e2384a3b96a3297651fc75788f11e063ec43fb83691dca3df49b293c511f53cae333955d11ca10fcac588f9218a23748d2969f11ce3d4479592e9244242fc8ec548591ca10fcac588f911ba5a7c47381311ea23caca428803244223cc11a839b29e223a4b2285db27d53caeaaf88f8ad3f5a7c81f92f5294a199c99195531e555a7e472958b25ea5574222843f11f2431446e91a52d3e5a1c333869706da377c84f8f2b1ea240240e988e927d24d5497483df285a3ca26efc8e5087e23e446e955d2b164314b4f96870d2e199c9bc844508864bd4228845708b223ec7728e2d1bbe3cac3f088f1271223cc40195732cd6454c474902d227248326efc8e5087e23e446e8f51201248840e98ddead0f239421f88f911ba5574ac590c5088604c489d8f5111d24d54b43955eab17562c46e9188a6474bd4472836d264542fe34690bea3930d4c23e8ded07bd42ce472844525ea0db4b3f90b2ab17239447c843f2b1546260899188a0374bd4aa988e506da406c8e493232b1223828c4d189228e406cb2d55538fc2554c9bf501ba1e24bd4472808b2a620db481f94770fc64c8c9db95a6a28f46248a351ad8fc610348d6558ba5ea562a8c4c66702262394222844325ea462480d868d22ba535c47496452d42577487a941b0d7a58c496092faad435914472843f11f25a84aab94d711d21a3422292f5224a44e4af388e0ac8b239421f84452aba4bd4045836d019a0f7c765964525315a8634696a0abcf579c28f94bb240e0d4c1b4954b11e207b40fa8fb32c65481e1ec83df215244349b288faad43239422292f506da0f7ca0d9304a9af1a34472843f11f2557435a90bf0dd6555c9678fc10b7a221489288e129ae579c28f96a0a9af239421f88f92aae022c1b694d7019a36549f4515d91ca10fc47c955d26a9406e8c488e5088a4bd480d88e922ba1a3c9039143220a367c0e1936d29ad367e4728445203623a490391432312)) (q (ReplayFast.packedGroup 6 0x591e87a88e904ba10fc47c90f111c65574b238f3311f5591e87a825d2c8e239c272836d21f61a64a4a5647887e09740f884452aba591cac28fbf217623cab23c68d21ea199c979562b887e38242218fb702ee09746d781e72c5623a447c90f111c655744738e712c8e488c47d8f3391a2475c440940b1e664bbab15c43f11d209740f884452aba1a34b1588fb2a2a56147df90bb11e53efe7df93d2a17723e487888e311ba55caa8ac68d0d6a199c979562b91d223e487888e311a2220486e940b0b524bb2b09c95b2c7a0efc1ef5011a1e2238c34b9010a2f310fc47c955d2035539e18c93850fc223c2887c3db077e4deaa9ed2f1132a3e7a8dbcc57236d475e47486b911d223e487888e311a2502c44092f11e6716a497554ff91ba3e7ab23d64711cd586e87888e31b3a59d41b6961b29fe1f8cb008f431e6553fe47d90f111c63eac08e94feabdb4cec40288032bd953fe33388f90d1a43c4471961b2bba1ad447490f52cea14a447885db11f63eac6ce88e504960acca7f831923ae512aa7fc8f906da14a4478949b0a3e23841ed94ff2a7a443c1d894e727b653bc09b903ea9cf14a4478851f11c223e4319954329ce573c8bc88f31006584aa73d4e72c560764a8a561bacea23ec87888e31b3a1a34333961b11ca0db47ef95f30192031c47c90bb1fd1586e1b68fdf0d1a199caf9897f28de580484f88f111ca1114ab993af11e60c64b0d4fab91f23674b3a868d0cce408c7cf95851fbe0db406380c91b1e3fa4472809521764f4cb008f32a1774c5c7e288f11fc23f4a6ced3a709ca23ea9d3c68d0d7a3ce27ecc8f9084a124483651e1880a4782b3ac6670d1a59d488e88e111ca43c447193b71f7e023c81d8fd911f223ec46e86bd1e7242fcb0895dd207e56149d3955d088a23c41b695730fc2033447992031fb63674942949ea23b52ec2fb949e9fb359d49db86670d1a3efc47290f111c640ec47c88dd217e40fcaae84452ae623ccaf993d29b3b23943fe93db293e18b42fb87e11fee23c27dfc8e521e2238c3468667010640ec47c88dd217e3d440ec88e90d6a5844aee958506da45ba949c5f50bfa527a85fc25d04a642fc47456758cce1a34a3f54f189ca3ff440188f3100a4cec09890b9035e016ca78889b2cea4a4c6de817102da57dc35a915925b553c627294f11ff94deeb1e88fd077a0f6a949c4e506da4f4ca86844507264a4aa78d4f126f604c41b694a522de11149e9537b80c623842ed937aaceb13941b6902d29920f7ca5682fb077e5534b1e933f005e59d29e9c36d221a13949e9950ca6b723ec46e826904a623a435c88811f7a446c76788311f8159feb3f88eaa71f43c447185430cc6139447d8f87219e4e3c32990d922b639b437b935aacff175c36092f0a6b7139447d866321294c6e98d88f2acd35574b3455678f0e41ac9f791d304e2559c47d5363a49a4d8a859d36107bd40ce99d9032a4133f7c2c680c6a4333f8c90c523b8a3e00e44704f958d6a58427c5cc772462493c8d88f8b263233e492a8f95247550e618c9148ab271d04ac94f438a3e14a447088f100723d0a911c457244556463f095909e0f04c44724f959f2a3c1c63a50eb9aee41d29dec1df049138cea748faea4af401c92b8bc72362459c71953a188164e84a534f498fee3d2485e500b856e402a7fac12d027a3b92a1dc13111c942b686290aca7131f8c8548836a1d313c427290e8a89f1f8429491e6a8db58f41f05399a73220e2779c31707b553867ef959ca2c3216477155d7a506080a9f6d0a927d95286a5088e6a12723ec1ef83b31f7949ee8918836a5734ae44784f499db220ea97ac28311f559a681684ad259d43c6472808b21e15a7e24095d507bd42564679094a1e32394878969f11d6097cb34903f276e045c97a8f4920d64aa4891952b24f6065c0ca88e12126554ca3b8da511ce56ac93795d722c25382b34c8e5011659a477988e5087e23e4b4f88eb022e51b440284452aba4bd412f92a92246513c478836927120f6447990a9119e50ec41b8ff511d21f8c9de544f86da513c472843f11f25a7c475811728da2014aae92f51e92097c875943911cd513eb34969f11d6045c97a83df11ca51b4222825f25520334765819f01f959a677988e5087e23e4a3688052aba59a2a1cd4390d26239421f88f91de6233cb4f88eb022e51b440292f504be4aa489187e1289e4824af19203108217f483b4ef391ca022c472969f11d6097c08b88fb25ea51b49548ef303320db4a1c88e52d3e23ac12f811721e23de447390b30d264bd421f88f928da3d24835906711d245649ad8f51088a4aa4891967f07be0f647df933f099623c46ce847d213e0b6c1708fd920b942ceb4f88eb022e239412f92f521660db488e4ef391ca5a7c475825f022e4bd4a3692a903320db4878969f11ca23ac12f811725ea4aa4891843f11f250e4a3688fb1ef2239c83388e92aba201481692b3110a3bcc34990bb11c23d447df88f1278a3eac02f8f4a9f572394878843f11f25574b4f88eb022e4bd4a3688fb100a40b495990c5088a110c12f92a91b3a36dc8868fab22c23b9485494fb089e1f8c70392bc9f7f50e4472969f11d6097c08b8f7911ce1a4c97a906711d251b47a4906b2552448c3f092092bc63efca9f50bba8ee17eca3f4ef391ca5a7c475825f21e2) (ReplayFast.packedGroup 6 0x4dc0fa8b2b175e4824066945f1f062ef404f80ab16a2416ca0b93d31e3648dc91f8f7b177248b459990bb281a41645a68d49247a59bcb2591af176a315c803930d2456468cb4d5533887e557485d88f2acef0e1c8f1524ba4962ebc5da507fa0fe10fc47c90f111c64454aae960d11e61e1c3c6902d234a23a41b695851f2a1114333901711ce073c90d916107c211a491390f529425464b3b9532a43742a418c95c5107141fe21f88f921e2238caae8fc1222a58343fe9077103a207c418933b0b7616dc8d288e90bba175cac28f9520fe486c0478137202e52fa90dc8e1243617dc86c507f91e640b41b6843f11f223c418c949b21223fdc238921b0bee41fc47851a5887e23e487888e306da56147ca955d1102502ca2d966b0d7240b43c687870b6e16a42dd933b11e646943fe8ed71d16526c1ef88f1244e41dc73086b302fa39b472f918f21b139869418e611cde4f9c86c5227888a54dc88d922727a6134c2668ef52d0a532a745c43f11f243c4471955d281659ac47996791dae516c44091a50b7616a42db836d0bba175cac28f95088a11c427286670ffa43c447187870f1a40b435c88811d161acc94193e72946394c86c8e6120ee3b9c8418ec12235394e35c88811cde394c83b8e9b1dc5528e47088f106320f84a9b911b103e207483b921b1cc241fe95a929f05763f7c83f4e8b8ffa4cec0be8e8b105641dc7368e5f231e238495a90d9253e4ffc478804106320aec83f518f80c6463a745c6b911023a6c88d8ee32a6e3bd41f0913d215223c43f088389daf10fc47c945b2aba43c4471940b0ffa16a43c6902d0d7222041b69585088a56b49758e6b1dae199c83b8ee71d161394a514e8ba9363df474588f09f2b199c7ca84e511f60a842398f87087e23e487888e3088a557412988e923ae2204a05945b2cf21ae4816878d0ffa4bc4ac285a92b5a39ac83b8ee72947528c8418ec1aa6e3b049cc4f95887e55747ca90bb11e54ec6471854527613a1629492029d03238c7408e850ac23d3a8f8c78d23e13e567ca843f11f2199c46e90be9f2b10fc47c8f95052a43d40f992b926b60db406695850cce2374978535b9f2a0a5487a843f11f2199c46e9290a5733e5414a90f511ce4ae447d843f11f2111433388dd25e2561404f93d29f2b079c95c88fb11ce114473890a31f2a1114221935b062a0c74a659273221a3e9497c8e251c02380c70e8dc31dca46446d8805b26014d6e0f392b911f6239c22890a3088a0db48729272a2c356141b694c8ad2b40b41b694c923aa5a5295cc43f11f2234487888e3088a557495c91610d722204a05945b205a1e343fe825304ba0db49ad91d725e256142d483df206254dcb52535b887e23e487888e311a255748b0940b03e23e5485d88f32572516c44091a506da4cec3c6902d0d721114891883126b606b4aa88e9b2a6e3c9c47083df2b0a4fe28b0c25311d14ae695c825311d14ae6aae843f217623cc47c88d121e2238c22286b91102502ca2d9679205a1e343c387fd04a6097495c866725e256142d4903106da4f4c73583df1dea3b9c83b9161244d4ae6aae843f04ba094c33391d6a1df23c487792b89f2b10fc47c84432aba094c12e88e91f2a38243fe8fad0cce475a704c8fb09ca10fc47c84431c12524447d88dd04ba079c87d8e291dca199c85f844d1c0a43d4982836d0d3211f287dc25d087e23e447d955d217623cc46e81f3088a199c87d92f1252256141b693d3019a027c85f88e6a1f7094c47481e7088a43d4a7486b51c66428c97c88e71bfa49ca719d0f51c65516e21f88f911a2516a7cac667087e23e4aae88dd259e094c474945b11f6139485d825d29220db47ca90fb217e239a7cac8f3270e5324ac294e2a92310fc47c88dd292135d647491c11dc622249755491a9220a5487a8d751d1d52462218e09292235d4235847508e2079c21f88f92aba3e547d788d11b7e4c946de8fe7214635e47178e2311f22344129819302fe23a4b35940b11e640b494a963d1b5636841ef4fe7888610fc47c81e71c1211ac6ba847129223e547d788d10d7a3f9a992c43f11f211c42218e09292211ac0f38d751f2a3ebc4688e710d7a3f9e12e8e8e9b7f3b9470c8e710d7a58427cac2251c5a23a47728e191ce223747ca4d7588d611d42388e0903e610fc87888e308865574ac285db018e03346ba8dbf1fce056470c8ee51c5a4c947d7825311f2234487888e311d2220435c940b0b52060c97553259b7a43d414a8213044636a41468155264a0a4a6dfc43f11f243c447185db08ea07ccac280cd018e35d42358e0903ce094c12e8dbf1ce22374aae843f1fbe23a49bd86b508ea11c447c9679217659d447994a70076060c0b78f332c26443a9bdc8f902fe529c46e96792ce936fe4748fdf1aea10fc47c84452aba43d46df8da926f605fc0c094a71e662374b3c90bb2cea23ccafb93d2a6f711d4238843f11f255749bd88fb11a259aca0588f32c7a53229bdcfdf08ea11c421f88f9088a55749bd4e0983e610fc47c90f111c61114221955d1c1236bc7db825d269e05dc0ba88e92c5643d4b23847108ea3ccca4a95850bb6031c0668d751fbe36a49bdc8dd2cf242ec47993d326f657dc01d9674a92b097487a843f11f223747474f3391d210fc47c90f111c6557447d88d11102502c97585a91d1d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45f46c292231f6e05b49dd90a302a20db46d1963d0156365280dc8fb087e23e43fb91a52c363d2487a955d217623cca92c8e708a2111408e94cb27a546967a484f121ea3e5408e935e9e933d2447d91a52a4a406c8888e8eaa4b54940988f4911f646947ca843f11f243c4471955d1102502ca2d966b0d721e343c388f325e2448c85c88311e4e018c74d93f6a037406c474843f2aba42ec479917911d254940988f4911f646947ca843f11f243c447184450886448ca9e92f111ce43d476994d91f6e45f4862955f222a4cec3c6900d28823c9c8658f31227545e6a92901b02623d2447d91a51f2a110c8b58fb71da63a3a6cac8f31b2a3b2c770838707c5406eaae843f11f254947a488fb234a3e54221866320364bc4862888121ea3b4c888917d1f6e23a2a92cf4911f6469421f88f92aba3a3ca9291790cbe406c40288bf107545e67a488fb234a10fc747911121ea1af48bc8e7121462cac7ca844508865574a2190f111c623ec74786bd11ce2ac46a980ab2176387aa21d179234a3d2447d8e8f0d7a43d4a654e1fa82e33d460b88fb1d1e1af45e386b917d223a49e78b5d23563d94985924d11ce43d4a918ee126724f947bf8fb702f63e0c70f901316a2311c58e923716662efc5a6905b2cde48fc5dd922d20b2315491e930d235e510c33394e31a91510e60b964b2d362ebca215179887e23e487888e3234a3d2447d8e8f0d722fa447486bd178e239c88890f51656305c7ca8ab11aa61114221955d08da11a4237845708b23524a9193391efe3e0c8bc8b5d279e488c5a8917d27ca4bf491b90c52abe44bc7708d9501be36646c891152c1a4cec77a902f0f1a1e1c4798c85231e3b8c91a8cf51ed245447bd8b33253a59bc5dd9059234e0c644788c5d2c96540c33387fd217a2ebc808949d14fe511a8d3ccf52992199c60b88fb21e23a3c35c8be90d7a2f1c55893391efe3e0cb2c88e9279e2d4491b8bbf20b648fc9168f652616493491e91af18ae4c348a88f7b1666239c8088a7f01962ebc08d91a71aee41848c9964aa2f310fc47c91a51e9223ec74786bd11ce1ae488890f51f2a110c911917d218a45e2a92d52508d211b48548f4911f6469421f88f921e2238c74786bd11ce1ae488890f51f2a1114221922322fa4314aaf9115205a1e341f19537105e430aa92c667182e3d2447d91a5087e23e487888e31d1e1ae45f486bd178e2ebc5958ab1088a239c8088a7f2a4a3dfc7c194c3222243d4a50952324be3dec5998b532cc22ef482d923f245a3e54474951927ca532ca718d49088655749e793e702f64a7447090131f2259f45dc923120b23e3c91e8bb5235e401c91591a3247223cc3c7960d21124314a1952399e9223ec8d28e8f222243d435e8e710d723e549f2844311d23edc70f8c47182e2f1c5f490492616493462a930d284a10fc6a984452aba42ec642964b19ea505c91c4f4989ca46947a486672a793d2622184451f2a469447384511e92199c47392f121ea444435c93bb214623a4af7849724e53d267a490f511ce11448d28f95087e23e422284430cce538c1b694cb08fa443497c8fa51c4a38548628ee5222a07449bc902d214602dc1ef4f499d1e469621f88f921e2238c8d288fb0bb60db4ac28f95088a557485d88f327a63764041945f11ce3d243fb8fab026245ba7a4c445087e23e487888e30bb656148d288fb2aba42ec47993d31bb20db4041945f11ce199c2728f9529de3df47a48fab026245ba8d2c43f11f243c447185db06da56147ca84452aba4694474907f218a54cca5f866129ce405c47381cf1bd6517cac3953b0b76439a6f5d1a511d210fc47c90f111c656147ca94bf0cc2405c47381cf2a66539c83f90c506da111404788e10a8617eca9d92731bd6478aa9dc38707c237fc402953b257d37ae21f88f921e2238c2ed808f297e23842fd8f310a8656141b6952922b654cca73955d21ce2014816916107c211c49c78deb1f3a23c2a5fcc17234a2fa4a998b5d11d24f3c21f88f921e2238c83f90c50cce405c4738bc7297e46ac7b2930b249a2ac422285db14fe54947bf94c3039e21f41b68cf52b0a3e546a984432aba42ec64290d90106023ca0b93d311c22ebc5de905b247e48b4a1e9529019243ac8f194a108b209fc7e7828120ea1a640ad8d771a922cacb258f8316a248dc5dc9059247a46bc62b91b7261a4974b10916b1b163904a548ea3039a31ec8d1932924b648ac0229315200e526467c8bb518a23c4cb37924f169a31dc5998c65163a317c58a949d0c3a1ff4a55562182b62cac473828104fe530c9e781791f6e05ec1178e1f20262a5c62392c32c420ed49f08c5ca1d72fa45e388e9279e2d748d58bbd20b648fc91688e11eca4c2c92688e719ea3754a128f1b1ef63c645a892371772416491e91af18ae4c348758fb702f6115c80990752cfa056caf28b35165635248c9964aa1d70e1c47492bf22fa45ac6ff80e501c236ec1ef83e108d243acb1e543d91d202e493980a501460e1ca1e92bf22fa45ac76580e51b7651b2a1ec387014602940b681792c7a0f846fd83af232250f4776818d2529436660b91a517d254cc5ae88e9279e10fc47c8667202e239c5e394bf039e3e547a854bfa3563d94985924d087e43c455888e3088a176c53f95251efe530c1b68cf52b0a354caae93b70262) (ReplayFast.packedGroup 6 0x37446ec9417070e5a3ab4dc803100a5a6c5ae8f8c9de3558c8ce808f1e6255fc6a984e51a92592c5d784f11f0e0db47a488e7178e530c99a913d91f243c447188fb11d222047ca88f3070e3ef41d99083103a1ae44709521182e1a5c4c68a7f2cfe497c74795850bba44f459583e10c42189c31490a9106e1ff483b8ef1253e169ca0495aca66b094c87c513d91f243c455888e32a424ce47bf8f7b1e322ccc5a99661177a412482d9247249a33d4ac28dd11bb2505c47d88e917ce420c4408fbd247e20447ca922d11e63214a12838707c244f485494e711e231745ae87e1262248dc41b8bb90ffa4164a4e9334aac755fc47c90f111c60db47a4956304ba094c47486970d1a1a64473914d2b5649848ce94e911f623444408fbd1d1e56147a991e307663f547ca88f29ea73d4c9584f959f2a23e26d5c08f256155a66cb92b09ff71ff446e88e921e2238c84188311ff6412aab1c6992ac53fee2d492f0aac755fc47c90f111c63d248a69531233a1f8cab1868d131a239c81f910924c243e4107820d011e4a0c93688fb11d24114470940525b6420c2c98ffb11e61e3cab44ffb91f22344981c8f927fe1ff49429695260d558e7a495310fc64534abf88f906da558c47888dd26063fec6d58f0f0cc6483c9c29695207e50d4ac29485214a0e1c6f691e29b5723e487888e32a5e52cc4704f0f9e922374a9887e306da45ac8918163038606fc0e292f11e1e561402d81a9219a4a44a41552f91e61e3ca974ffb9e92453487a899529d2239c47495ab1ff6073c8c8d3e523c53c3e7a49531229a385c8ce836d25224bc4ac280c70192520c04a80831be2256c18a93af2d3e3c3c9e99191076637fc6d588fb1eb23ef497d931f05154c0e7a495312606529c7178095207d4c0e6d991089c5f3d248a695310816385c7db956311e255fc47c8e2d1c5e060c81f808311d253a487888e31e9240fc88494b325065a6447092f711f61674886844f23c64c0c81683872a5e23caabfd57f0d1a239aabfc4eb04d23d24878903b22124dd48d288e3012a023c47488e12afe4d0c34c9530a687238c04788e11e6209a42758f49294e103421288f11c1a478c77d934310ea21e4a1f902d073223cc2a29036a87f407c25d90c5269a50148e0878d287d38361c49582aaff23a494184eb29de09a47a4898d0d324534a989261233a55fc3f188fb0712560c7728eff1c1a407cb4c95ad2106164c9ff54ef9e92115c34c914ca34b095c87c4fc38906258c23f5655a676109cb2a4f958f1e55a27a4c43f11f223747a4505591c61e1c82a4f499e923e5421f88f921e2238caae90bb11e63f0cac285db0db61b6436984f106da4694a77933b0fee1ff4783911525ba0f64a4183db070e3f7caf896752c2200ec9af56119e9210fc47c90f111c63c1c88a955d1f8613c4ac28f9529de1fdc2ed836d217623cc36d86d90da6469499d87fd25ba520c7ef83d9070e57c4b3a813107b611141da916f1dc157c621f88f9088a239ca2f926f03da52848f1535fa6be070c098802f2be14b761b684f121520c644ad8315063a23c41ef87e1262e479c9af8fc7038604c49378dad28c635fc4708637005e17dc0648ff925b93c1e21f88f929de1ff43fb933b234a55747a48fc321e2238c2ed836d09e21b4c36c86db2b0a42ec4798f95205a45847be947107be0c5418e88f10fc24c5c8f3935f1f8e3c1c0e18dad28c635fc4708637005e17dc0648ff9014a4b7605492dca9df3d247e190f111c61b6ca7751a5887e23e487888e31f863d2436d880529dd3f0e21f88f921e2238c7a4955d217623cc7e18667234a1baca7787fd100a4cecb0888e71f2a111422190b905460a9414d8d7b205a1e3444d969506320db490d952511e242bc1ef882b11f654dc83b8ff1211623842fb863129aa3992845d3e7231e4a0c0e7935c9af710fc47c88e311e653bc3fe88052676239c22284432aba44548628d7b2116422497188e11e624f9c8c793d520124a0c963508b91f24314473908b281623a40e794a12865422e86288e711f6422c22894cb221935ee21f88e7088a55740fa93d5281623ec84584512996443285cd1a5087e23e487888e31f86584433388e71e92557485d88f329de3e54af690b911c24edc0fa8d7b27e23ffaa19d43311d13ffe278811d056535ee278811d2d2a0acca3b921b283a35eaa77c43f11f24994a7750b99f86469421f88f921e2238c333961111ce3d247ca84432aba4cec40287fd2bda42e40d788e11e4e13c408e82b31ffe540493793f111f623a47d693f91d364bac415940320ed3f0e8d29611234a10fc47c90f111c6199c37588e71f2a3f0c402955d217623cc7a481c3026245ac99d927f11c23cfc79387fd0886189c31484f106da04741598fff2a0249bc9f888fb11d240b43c6878727f23df4a388fad07be489c74a928d25d6207c8774fc39e9204747a484f11f2a4d7c21f88f91e923f0c8d2926f2c22239aa0cd0f5221a23ec35e91110d7250648ca909ca34b10fc47c90f111c64694a778f490d9e4996278836d023a51c47be9264a34b3d2436690f50d9e10fc47c90f111c6111427891a520361af488888e71b0a431488a902d06da0474a50947107be3df44788dfd289e478ca2f4d85a0361ae447486bd11ce44447a484f1087e43d4aae90bb11e63e542228443213a)) (q (ReplayFast.packedGroup 6 0x4a0c88881cf2d3255c4ad695c71d1e23a435285a72b0a177490485a51f2a456c94f86311d1a3aec37a8e6d1ce64704ad78ee6a27b55fc098898d1ff613c487888e31e9256c447d92f109d623e4b3f8d350d3235246a9959b12861a5c34688e7289a0db45d78bc714fe2cac09b88e102724edc798809503d2505c89e8fc32ae25a6c6ea80ab294241d487a8dc11d1e56142ee959d29c218c4a2286190ffa4e248b183e124ce0ee41da8eeb0a724f848ad86f711e15a6e04a8f31182e2ac4a618f751efe3e0ca4496a7177a412482d9247249a2d4447188fb11c2478c78d8f7b16662d347c88bb920b2490c916969b02f6126c97f942311e55a6e47d88f92cfe305c4748be70d72220491e8e8f235e33d4ac28c5727da4c34b4d8e3ea5ff478c177842728c252245a680951e6223e4558817b0936508c97f8c851042458c40287fd16ba5044b37967d176a33d48039193248a553c986513daafe07a404a8f311ff634d47a495b10d3235242758d532b3643c447c84f111f61a3447394c306da2ebc5e3898d026e23844a192f1233a11648f1913d02f6126ca1188f3084e37faa11c8f911c63e543c7854511024b4487192be9bff23ec17792ff1042486c84193e5257e43d46ff94231d1d5a567d39111041e0334ac2811d1d1d3fee7a4957f128604dc4708131131a04ac7fd96950d3254c43f1914d233a1a3447395ab2b6223ec9788fbd26761ff4a0395832c3e12ec44e91e311d24d347f88fa7210639649ff9698a80f3d24abf93b7128604dc4708131131a04ac34b8ffb21e2238cb4a8fbd100623cc09c868d11ce1ff4a08940716ba4cec34c95310fc645348ce95ab2b6223ec558944d29860db46a48baf178e29fc59592f11aa649b47d391e305de51cc0bd849b25fe2084b25921b1e1951ce40188f30ffa3c0c47d94c306da2cac4708f4911d21ae4440908328e64dbcb25852326e23c32936c8fb250644440e7926d2d3240c447491550b264c0a786cf751efe3e0ca4496a7177a416c5a89237177241649218b1d16662d34b378bb5200e49147869049248e49044799461190a025478d94172cfa494c7858c5719ea47549868c1723253ef67a4957f128626340958ffb2d2a1a64a9892f127123ef2b4ac8f9084a407a7decf492afe1a644c692f1229a46740958ffb0d1a239cad595b111f6250ca26836d1f7a5a547d3809523aa0f641f195852baa50647474fbd91f643c4471944d084a560cb0f84bb23c63b8447490c5269a3e9c77c8fbd280a16549b083e2ad2b44449369695223d56c627295b0a8735614a1c55b18d1a1a64ad84ffb9e9255fc7fd8ee529de1a344734ef186da47527fdce110d3254c29d8c8f3205a4ec2978c8d711f64bc4228868d11cd4bc64cb8f871e924532ac9c8092b25571e47d88f921e2238c47495ad11021ae4a058fc10f1a16a48e095c725e155fe7a4957f266a1a344735563a456494c5f496572cf955feabf95631f0e13942788ffb1de23bec47d88f921e2238c4748d9d1d5a3ac43fb9679102258d478490830f1a3d8c9978f609b3b367434688e69e1323a447c90f111c63ddc983878d23823b8c33795ac9b3b558c6ce957f2ac63e1c27284f11ff63bc40558f491c7623e487888e311f623a444086b91bae373ca0b8efb1aa63524b25836d1e123ddc9838fc10f1a470477195ad280a392497386752562023c95a90772522458c3318b5ca56b3e1c75d8ebd256a16ec33392f0a5232f1c5d78dd51b9e5474a4e866725213c26ab184f1175e2f1cabf8f8709ca3fec7a48ef11c7602ac47c8dd71b9e505c6ea951d1aa63524b25836d100a1ff45ae949d0cce4a4660b8be721e22ac447188e9283e4ce47bf8e472cb22ef482d923f245a2c74824930b249a23ec35c888125224bc453f8cf52b0a497c064967d166a2d4c91b8bb920b248f48d78c57236e4c34784816716553c2692e8be71f0a59bc5da900724563c248d18ec718a6592462482e3189a3174a695423ab0a0f827fdc8fb11f23d2443a869110da239c99a88e911021ae4b3c940b1ff63f02778d56309ca23ec2788f872afe23e47a48ef123c640fc9588253250623a4ad6866722d323e487888e311f622047ca88f32222478c1b68f4925224bc4ac285dd0b5203349838d971dc23be48b4839323822384a118e9b1d2a207c415882f21dd3bc6abf956309ca13c447d8f8711f243c4471836d1e923bc481f92b104a64a0cb4c911111d256b444085931f2a23cc1c3866725224bc4ac292090b52031c98387f70ffa3fdc1b680c709ca23ec7c393a711ce3d4c23f957102ce4ffc9f64ff7870e23ec4708ff7006623c43f093ed20ee51cc917d3930c613bc63338ef0aac3238c3c795609de33d241b68ef108fe1f8c0478f312afe23e48788ab111c6548499c8f7f1ba23764a0b8d532ac613946a4964b175e41242788c1711f63e1cb3f868d11ce2f1ca61933511d22f9c44086b9245e4c2c7ca92f114fe49344798c8519ea561492f83871ef63c649f68811103238fc40287fd16ba527483b94592cb259f4a438b51177a2cd482b8f81246e416cb378b2b177248fc925840d245a48f462e93111c6346bcb4d4e3f91f243c447185dd11d21ae444093071f8216a42dd95ad25d639ac83b8ebb1d7a456c95a8e3f1c62499a9f6c83927da446a778c68d1de14a163fe9284ad1f) (ReplayFast.packedGroup 6 0x44d4aa990cca16f42dc9de4e6d91f2122c152906d11c94ffe1b6960aa7af122c46f912327ae06340ce903311e242a489a90b704923ad66c98eb4a9734784a5c560391f2580cac8917711e211347134ed191ca23e49db8e8f234a40fc8848d9325063b44b0193d7206623c485491349da3239c47d885725aa187cb3a88111da245c29f6cfdf02ca569aa3bd4772b4d571e35a95b511d53ac63f0862c9d573aac758949cacef314cb3b55b58d6a56d28abc8fb20ee455a753c6b91d4d375604a8dd4acaf595c47c4e4b9c9623e2b3cd67911f15a6647c90c522254e3e47c87f71f81598647586b526093d7647292831eb93d5e47088f10df23d5a7bacf752cc13a9e46d8ea6a007400c4725377a6ee23ca87bc81521ed40060c490009e734f3c79c562f89d658ba89ac4e12269447688e947ea827504c472565f8496597a89ed13d11f159562129654ad135a2447c4e338d7238ca8d2d1a511c94cd699a88e4a02f405c47555dda79e5772904d58524114ade40692b6ac6f5574b1b5603ac0623e29b1cec92a594a761b8847aa84b459c7234f1ba52a38446fd8ee0ab7f56fc4784f6f8bb6567a70cc11d06320daca645571a1e2238ca5994a511c23cc478292a09f175224a308f8aabbf23949ef863311c24edcaef4dab91ca52bc9ef863325aa23849db92831b5552be30494af1fa5404e85483daa0033edc0c69000a9b7017c03188e32ae623ca746c40508123edaa34c8cf11ba51a292bc7f70ffa3b9a6becf7b1afa495aaefc08f2bbd4e0e9c18e8d237152ee28f86932976536a8c8c189232144f642187fd1f81566e23d91bb297144ce8998ee0a66f463c4794f618c6225f43194e3d823a20dc41f90a91022542ca408da4aafb238430086ff2af94ab6475826d23be24fc95654ffa9fe23aa8b4d16911d555e6472826129153a163f08e849dbf3b7c81854f9817a53e2867c3d307aa031aa7cc0950106030ca7c5003abbe4ac447492831102400a961cf4911c941d647582631ff937f66fe8df707bd3c16ac78f270a86069a9ecc36b27b13d7e4798c851ebd558e475811d09d2419aa88c8e501065442b44c8450f1a4b3ab2bc8450f1a444a945d0a925154f3eabf88e49eeb3dd47bf8b1d16662d347c293cf2cfa595c4745245a47a49145f39007279e5a22b30d6531eea3dfc58e8b3316a659845de905b1f222ee482c9243245a59bc5da9007248a558c7824e1191e60e4c18c82b521a159de6338c652b923132858d58507bd38ee1c684ba9d1f55fc472534186b64d028bac08322e959fe8168fbb113e405290cd5e11e6a0f7280cc11d23aa0f746fe9018ab2f565c4744ec391f2138c7614ea9881a23c41b6960aa353103447888090e8246a29bbc03f11e200cc47086ef1daa4b349bb8ea9243145a634d9022ad2b4a0c88455b1ab0a04749794dd5ab0a020ca9154139dc247440ee9412a0a33eec7f85523a03253e2847c8f30632423a905c3952415544e2b09512ab2b14a4aca508f91e60e648475251a5064ac28d5cf751efe3e0c5a892371772416491e91af163a2ccc5a6966f176a401c91591a318a646ac5de905b247e48b48249251249a315c98691b724ba59247cc952320a13e2647c84eb21ea1af4b178f88abbf577c81f5697a3a240fab17c395071223ec886962f1dc136d66da9697211939ee3f191631cf620daa7fc66729fd4bc6aa991f89ff713c423d557faafe250c1b68ffb205a4bc47a48dd50d2e1a344c686992b62239c7d388fb2506073c4749695090213c427583d711f24c1c06688032b5a02ac479838722d137567a48dd52b6223ea6ead57f122623840458f311ff63d246ea88f92cfe13c436c956111e60e1c74791e29bab3fec7a484eb0712478c747c68d0d3256ac473567faafe04c4346898d11ce022c47188f925e259fcabf89131ff64edc7a486991d1e37543f186251c7642c2747c68d011655fc48988e103d23cc47fd92f11d1e558487a88f3294259da6eac6990d2e022c47188f92afe244c47081e906da3fec7a495851baa148ca70952911e20e1c6fc8df711e63e54440813911d2427495f82151f6e10147e14dd58116238c2ee95850d321a3434b88f92afe244c47081e91e620db47fd92f1276e3d2431890b11baa56ac22c8e3b015656741e78e1120ea4b0ca22861905b21ff447890cf0dee499c29c915aa163022c47188f911c23cc481691e321623bf41c388f321763e542a293832af222049688e511c7a1bfc37e85a11ec24cdc2d14ffba5e255fc7a48943026e04c4095813911c22cac34b868d131a1a6453f88e7178e2ebc8788d492986513482488e315623dd47bf8f832b623fec27884eb1a6a305c47c8d532b3644f4772901308ae2c747e19571166633d470c840516a623c462e96610a4654bcb148bbd190a416c9238f6f1e6202540f4941720ea02ac9398f1b284a59f494e8f9117724164921936316ba20149c74f6faafe04c409b88e1027204ac89e8ee51e921a6434688e708ae3f0c20288f10a463fec27892f121e2238c27588f92b6223ec34b836d1ede3a3cac29571131a59fc4a193b71f4e033494181cf2d3202acad695c711d245a435285a70b4a4fb48ad8ebb27fd44f6abf8131131a3fec27890f111c63d24ad888fb25e213ac47c967f0d2e0db434688e70d3204dc4708943276e3c0c89e8fa72d2a))) (q (q (ReplayFast.packedGroup 6 0xc6489883932a0d4f769ee9176a0e323e40ec822b20e20e541c48ee09fdb101494e51eba1f2442494192d4a96b52d48a8519184a6239c0e790f91f4e52848c84f899e92094c7c481d9220d5006901949ea15b23e446c957322fe458c42190aca70f543446c9386a893374c6ec808328bd49ce13d810f23f1444e47c92b31342444aa06c13111c947e68fc82b2a2db45b480a560f89e23ffc08e91f99cda4a9aae6d02d2b995936953906b04e248a447d88e7119e52baaf4c8e320e641f496885d51e2939b68918e8f053e0a8c1528e6d038657a436a88df11ae237447d88f906da4134b2691f92c1e1204931844f11ca575e8ce91e32b46161c84c95d723195936af488dd11f20a94b269552abd30a94af4836d281957a6af488e1053e239409b9272abd30db41528e6d03860a8c14f8e8f2246425c9f691f90a4623c4af494832897512c18c9448a81b4dfc7a488e4abd33a3c73681c32bd2448c3ef940d2802238414f88e5213249caa3ad47523f9503673681c305463a3ca0688f106da4c8c472540dac1e0a9473681c305460a7c74795e90fbe4fb48918633281a0a6c1b89529018e363c8f5905f203e4a947f684851bee407477086091bde51bea418fd5271251d447951eba3d640caaf4d5e91e922392af4d123053e0a8c1528e6d2bd20db4747946f27da4112af4d123054a39b40e188f929ee51bc84b88e111ca04dc047903aa9ef3d24472504588f6120482f933b2712520a82fc0c7203e4a947f68df7275d4f5e1ad844f0909583e7a488e4a26744647f693aea6474c5c99155eb86d657aaa83d5072265532646d90f111c61e3ca64938711e539b6152829b05460a7c89181c31cda583a72ed36b276e239481f91e31f8a57d430f8e5d11c2581c30093d6ac1f23a4b07905f06da411487888e2a08b3a3c82294f72bd2237c2408f4911c957a6747904529ee427c47c93b72bd256d435c88fb11ca43c4815927329960254470904d27a64cfc9d8938ca08b1b742ed9045213e4e3647c93b71d1e2394939843f29ea3f14470904f11e6187c72e86011baa4dacb0393d7a1564d42822c8f9276e11644728dd5087e413a82fc8e91d1e239c87886b511c60db482f95e90bb641149eb88fb1d1e46749c688f9276e2394a45843f29ea4a0c9bf88f325aa51d49e15045a0be3a3c47488e706da23e49db909f208a239421f8fc529ea023c240904f0c3e182447988e11baa59d4b0386012156455a822d3b72075417e1b688df11ae23ec9eb84811e9223929ebc8f906da41349db844f1bab23948f1902aa9ef53a422894f70dd5583e4748e8f2c1e375446e88f127ae4edc82f91e712ea2384939c8e51e92023c81f505f91ba546c479961b11ce4f5c87888e321521d1439f836d1db2532482f8393070e49cc96190452a52429c31688e10c0223947a294cea08b43c447185db2bba14a497186b7208a18b430c9072a5873cc496180cc9bab237474793d71baa586c47393b711ca3d24a26903f012a023c47085f70c024f7c7738ec91d9a4dac84193d311e54ffe87888e306d251c2961d2c323e9583e1b68e8f27ae2374b0788f127fe479c98b88e4ac1f23a487888e32936583c4ba88e1007253ac99d8803211d53ae9eb88dd21e24edc41b90a91dfe1b4ca7588bb0d424b8c798903aa9d75574a759041011e239277fd0f111c62374aee9482ac1f43c4471949b1d1e23a49eb88dd276e479c901862d11ca522c815843f2506364cb07883f1d923bfc45d8ebd26c641947818edd2b6a53a471988e7090a4d2c0e894b923c53bfe44288812cea3b9c47d88e71dfe11440e89624ac1f42a492b882f1d9a44d484153d786da4dfc7a488e49cdb070c9db82a505463a3c8918e6d27ae586cb0788e69bab0da476c560f91ca3d24792561ba1e2238c46e961b0fc2188c478967506da5804a4d960eac3743c447188dd06da3b64b0d96750d7a577430f8fc511c947ae85494829db31fdc41b883f21523b64a64911ea7af39b40e182a505460a7c89193d711f647ac472843f28de23949db948b03b223746ea88f1106e42a489a4dd58fc24ffc41b51eba7ae23ec46e8e8f23d6375447887e123ce187c472843f2bbd375640188f3115a201499d848b21e2238c9db88e5291640ac6ea843f279a076425d8e3b1bc60bf48f08ee0a3d7200c47988ad100a4cec87888e321524ffc4788dd589164edc472948b205610fca7693cd03b212ec71d8de31baa3b848f591e1a3c240329ebd0f111c623749db8e8f27ae42a49ff88f111ca522c21f81cf2222239caee8369229251bc7e293db27794f5e46e93b71d1e2394815843f011e51bc470897523cd39b60e193b7054a0a8c14f8e8f224623e473688fb11ae4f5c768901f2c06239481591a511ce023ca3788e1107225d430091ecac074ef44ce839911e54ef69e1839911e54f0e46b93b72aa64dac40888e5205652049e14ed19e9223929ebd3d71e9223929ebc8f911ae4f5c46b88f9276e2394a4591111da14f5eac888f1084a0da423d84052b3539b647c848b276e0a94151829f224639b499d842d27ae2394878948b087e41c4a7688e303b240b4ac7931b254223c436e93bca7af23e4736819d031a122c9db82a505360a8c14f912327ae580c83888e4ac07238447c84ab2c06235c790962eac0723e424593b72b22580c47890b7277b) (ReplayFast.packedGroup 6 0x176cac293cb1cba13bcaf291630fc6098c7478e6d23f23c141b58feb11ca4d249db85f70c0206bc81f910922de478c04a9283044e37bc1ed90a905c23fe4ace946f25a94d263f18e8f081a18aa782c8e522c611e4ae988f11cba13bcac2826323f24b0c36e85db279657948b187e31d1e39b47f58f05276e4d242fb8601035e40fc884916f23c60254941822711d237244798def21620f6c81690a92c761dc48a04def91d21f8c6f7910d0776032447d816727be5394b4e4dc987323f5425d8dc924263fe41dd90509e0b574c3f1862b0c6e05840b38fc71e0a523c06480c7253e478c7348def28dd4b0eae986dd0bb656149e584ef22c61f8c1318e8f0bf64b0c31581672cbe3aa4a41565f88f2458a961d5d30dba176cac284ef1fbe148c478836b29063aa63f190a92b9620da9e5cf4911c953deb499108a63713bc08e91f89cbb098c276906b23095796ae986672bca564447891630fc610b4479933b2712098c747836d081a39742ed86eb20d6583a72ec4ef023a4754a41838909563972af2c26311ae23ec1b695e5205a4c6c08e904d1b92375298dd5e5205a458c3f1866711be0db446b88fb09de109474793b702c218ac98d909729ee2384ac58ff4a63704747ef904d1b92031c8f188e4abcb574c46f836d09de10b4212933b2bca23c498d88e127963fd4a7b958aa797574c99d842d2bca23c498d903b11c1579636e9163080a45dcaf293cb11c240ee472808f20754f2eae990f12b1e4f2c81d55e5825623929ddc8e522224eec88484492bc9458e27791631e3a23928b1d16304c63a3c7368fff20d6524a8c2c11d23f1397672e9184ac7743c4ae98f3123c658ec9685163aba6458c27786d30dba176cac282631d1e39b4b078ea906da467423788e51b9a4b0cb2f88fb1fd640cc6f891fb25064e049f990712b1a3cbc77c839510fe42cc8ed51fbaba656141b685db04c61b7427791631d5211bc7f588e5258640cc6f891e31f4d40ce13184ef06da11bc7f5960f019a478c22a8ded07b63f54854903323f63f64952822b1eb25154abc51fb91e642a48fd4feb9bfa0e241ec84bb215240ca961c8e52586023c09b903aa587574c47482632b0a176c36e84ef1d1e3aa48b1846f11ca46741b6960f0da64b0c6f88feb2126478c0638eff1dc23be41ca904307be0f6416e84cb1e6a23c447d95ed20053fae1b684ef04c6413c8f18eff1dc20e547f5935320653bfe6cb8fa6a58743c4ae988e104c656142ed86dd09de3aa48b1846f11ca3734473836d0db654a406492c3019a020c04a8eff2b76413c4798ee10a8a3bec6f683df07b640b485487df25a247042ca86fd1f9a456c76a8e630c024ddca154effaba623848ce836d21263b846f683db1faa3c44a9788f0a12741341c490929b9b46741b6960f09de116410a80cd23c60e2482783df076658728b1c4ef1e3a2392754c36d1be62392a49c8df29254cb6816933b095e4b3a7acc8e504a63d6278ecf492a613d667a491ba9fe313aca7a4df39e921212a73d0f11561574e87888e2a73f4e7cae94d8da6764d9c6c6556584da47e27f5c3951fd54e5e4679396a2c30db427890f123f241ac8b0955d2c025594ac58481233a539c85483db07b236b42658ded1be623ec7f890c5113249bca35888111ce3d64474846108ce3c749968ea922c622f41e38dcd1dfe577471e94c111c21a4c9c885291fbe23c48148de105724d5a77fc36d09e20f6c1ec8df323f241ac8d688f327a23bfc0e192a89dff3bfc0ae95109d5313c4891866725513fc647d836d09e242a41ed83d91be63df4b00955d23f241ac88f914b1fe23aa41ca8835102254dc77088491baa441ca3193b71b2e500431854e786da13c48b0960129cd458627891f906da43c4471916111d2431ca7387e126fe23c4a38961911c9431e8548f7d07b60f6496788bb095a2204ad48480a2c313c41b691612aca562c24084f123f243cc3f1827111f609b4473906b06da539c8548f7d07b60f6496788bb1bda0e5425483892c163aa44408ee111e2577495491231c7a2384863803501a23b2c6cb9001257d577633396751fbe3bfaa73d4e7106d45861b684f121e2238c8b092cf1efa51c447892650fc2539e33393c8a2c310fc47254019ec254a2b1ad1231b493f6e472824b21f2244c8cd52ad84964ab2a64c8eb09e23ff2791c26109de3ff2a59c8e52aba52cc791956111c146468c888e8a84348dc7c88b5d1cb62d32b2ed2572cb9542645d950924de47e2af6d3b702624c8a870c4e90db639b4472958521c2200caf688f311c209747ea9421076e0ec48f194a4a1c31f7c46d90f111c6176c47290e12b0a13a436d94c91cda597c47493cf106e42a48ea94831fd23f6c6cb825d1f4d3f6e7ef90a9270e3f6c47983950e8258d4478803f28014386ac280cd01921f7c27486db21c253e29ffc8e51e925292822c11d1d1e4114278836d27fe458447894e72bba4edc8c0932311c9539e3c794e711e55776aee88dd1d1e411436d960f205a0474278836d07be36b43c788f322c24a1418e831527fe23c4b1f92650fc2486c0d38d7f0fee018c17d946311c24f7c47285232102553431b8083221a17dc9a850459d1e2374b07906b0cce1baaaeec8dd279e199c81195dd04ba2392aeec8dd279e199c8118e6d2bba43d47ff5507a79e42641b6937ea263)) (q (ReplayFast.packedGroup 6 0x2546be94fea18b3e2447d9191250243140988f4900662384a47803f11e23f7c753836d11e63a3c89f86ef27163f34a528083012a53e488690a907be40b47f292d1267619447289377035e3c746d98ecf1c42529a7c4d4c92afe3a9c888956ca3233a9ca6486672d2545a6abf8f492b8d4a060988f49017a40fa862cea7299255fc89181632d263c7446f93ad06da058c7a494c91d4e448cb4984852afe3c7446f930529d223a488888fb218a4a048b4803311c200fc4788131294a45bc04a91911afa54bc7c45693aafe3e1c272969326093a9e0988f4922114d7646f914d25e63ffc83155c791be4bca831c8f9275e37f41c490629d9f1034a9788f09afb56149e950c5a24639b47cf4fbb9f76431447c55d3903257faae8d0a923a9473ea9a88fa9c2f23ac3318f9ea5e723ac7c388dd1322235c47c92f311f609a487a8f1d229a498470b94e911ce473c9ee88f90d6a5742a59cfb911c143c687894b2abd343c4af450ada15a574aa73d4e71af9563eac795d29edf3dbcae9557daafa574a9f1d3e32ba554bea9795d2aa27544cae950efa1de574ab2ad6552ba53d9e7b395d29d0343c47405169a2d2574aab0d0f12ac1595eb2b95d29f2b3e54ae95265a4ca574ab44d6892ba541568789054aacf559cae94f75aba6539c7ba5433a866574a6bacd752ba546aeae994e72355565eacb95d2a37f46fcae95573aae6574ab3ed4e72cf93deea738f7a9eff539c7bf5623ac46574a7bbcf772ba53c5678a95d2ab9f573cae94fe59fca574a87bd0f72ba5474e8e995d2aa435484ae94f4fa1e23d3a950d0f12541507ea0f95d2a8835104ae9549ba936574a9fad0f127e94e2e9c595d2a76743c49d953c1a782574a95dd2bb2ba545fe8bf95d2a3bb4774ae951f5a3ea574a8e0d1c12ba5438e87195d2a11343c4844507da1e241f2839d0732ba5409681295d2a81b14f4ae952e3a1e24b8a7f9cff32ba54b4687892d0ac3b1524ae952358f1a574a8f5c7872ba552be3c795d29d1f1514ae94fb98a86574aa1dc5d92ba545862ea95d2aa6316ecae950798b6e574a7ffc5db2ba551a64c195d2a2d71594ae950e78b32574aa78c5932ba541162d395d2a17716ccae9533d8b52574aa49c5af2ba53db62cd95d2a6271654ae950cba1e2432a951d0f125454ffe87892a0a993239412e94c90386408aa64d4c91e624ffa91fd69511c9391eae994e717ce23a4a0f93391efe391c58e8b3316a650845dc9059247a46bcb2c8bbd20b648fc91688fb26263db2a64c8e52ba65324a49811d267a23a447c81c304ba408c85d904511ba23cc967940b11f653c404a808327a54cf6ae9824d299213c4a4988f903864cf4472960f1ffa42ec82290e711e645ac1138f4922115326a64824d09e2524c47c81c3023a51a47ff94c9049a13c40e1811d292623e4a34836d2aba41e4a98958b22c2102c99d880528763ee283cd4c909e2070c08e907911f609347fe8e8f2c1e41acab288e7292623e4a34955d10d2239409894af23d55326a4988f90386239412e94c911ba047491a8fff90863adc8b05235a1e248d4472955d11d23ffc473961d281a097481f809509e23b3cb4a811d2b8e4b54a4988f90386532446e836d1f8e23848b7935d108a3a9c870956127a623ca753cea711f54d7608e955d09e2524c47c81c32a624584205933b100a225c9ae81aeac3b13c40e18e8f1ffa09744724fffaba648d41b6811d2aba13c4a4988f91ffe09d493788fb1f2a233c47988e504ba04c47679449207e58747ea809528293ffe0e18fff04ba239291ac4f1292623e40e1923511ca09747fe51f1aba643c447c91f10aee3d3a91ac8dd1f15524ea4984ed04c6070c7fe54f3a9e6574aa7bd5d31e4e15240d85507a1e24a827c7d66f1f1e2d7472d9230a04723ac2788ffca79f074c7d34f8baba63e2c47c93cf0cce524c8114f8baba64f3c2ed94ff11ca3d247c588e50cce13c4a834f8b91ca3d24ae985db279e199c37588e51f1613a415094f69f17574c47285db279e199c37590f5023a09748fc4f5f84c24c6aadfc7072b7d59de136824d23094c4ea738c8511e651848db8c7b24b64c4ca4493391efe2c745998b4d2cde2ed4803922b234659dc7af8f8b246a52d4b3e54dd91ca442495294dd250608ac96d53cb872a112c80f557191ca04c4ab854938cce4b0aa32d0f1207e069c7989464aa1f543c8fc52c3a586524c9e58e5d09de0db424095e522c6098c78295d304c64b0c2ed949327963974277836d09021b74ac288e51b9a239c8b187e31d1e113c8268dd52bae478c0b094969e0b574cac285db0dba23946e688e71e0a46743f18e8f11f642c425d8399071223ccad191ad1b563ab4b3a50b1aba62394ac291f90dba176c7dd84a91bfa473485895a3102237b4b3a81611ba93c168fc92a529ba446482f84c1239a568c0b388fb102259d2961d49327963974277836d090257941318e8f1cda1bac46b8fff11ba23ec26092a4a927397474794932ba64b0c47085db2b0a3c14a1780c7011e2392a17c263258623849e58e8f285e24349db903e9e0b11e48b152c3aba61b742ed9585279613bcaf291630fc6098c73692c31e0a148c478836b1fd647e4a8592092a5242a47888319062e0c846c78da9106e407c47987ff0ff20e54ab78ee111ce52f4a1581611afd3c16ae992c30dba) (ReplayFast.packedGroup 6 0x47e28bfc8f9100645fa755c4e923093deea0f93391efe3dec5999007176a3e14b3e8eab28b23fbc5ae94e69f1f3a3c4794f859f0a3e3ab32c4e12cc937664728dd71bb245d273cc3992bd545968b28fd31d7649dc73c92caa9ff4c144725693a60a2392abfd30511c93a5e74b883ea60b4c1447c957f2d26561408e94fead275a4c1b6930511f223747c580c71fbe199cabf967511f63a9c129825d206a23a2753d6931d4e55fc7a4903f1f4e4edc8888f3925e159d6b49836d260a23e446e8f8b018e3f7c0668ea70cce55fc7a484e52aa64bc476c920323ce4edcb3a90a9256255a44738f53040a4984aa2950d11e6200c856561b8e121c3c83956938cce5a4c0f793b7011e2384b0d8f4d09e24c8a7a6d69303de586cabf8f4d21ea57cc0f4808f11c20254798930511f20db47a495ed11e23e7c74794af10064b4488f8fbb0d4245f484e8fb5286623a4746944108aa5a247e14f9fad2607bcb0d957f1e9a43d47cf95f303d20254041930511f223ccad88d7d063223ec80b94a123c64f941c38191031e3c6c9ec5693811e238404a80831e624c1447c957f2d26199c46e916911e6094c12e88e92b633e7c81a8d7d11f545a647c88dd0cce3a3ca57880325a2094c12e911f11d21a847a656938cce5a4c8b4808f11c20254ad88f2d2647583cabf95f3260a23e4753836d1e92554c97893230c663b64a8588f11fc2518a796d57f2be64c1447c836d1e923d347968fd507b623cc85495532c4d56c698288dd11f15a4e7a484f10cce5a4c88451699e9244248b484f10cce5a4a8b4c08f11c245a44ba86010cce56c2b0dd30511ba23e2ad8d3052afe3d2475395b111f20db4b0d955311ba239c3168ed91e9a53148c251699e923a9c04788e1221225d404a930511f20db4abf90f51e5a4444b0788fb09ca199c8b495850da20f6c854955323cd4c163339305276e4b0c87a8f5f04d245a4ac2944911ce1ad435e88e920560db447d904d09d6020c04a962f267d512698293b725863d24a2494e9266a23a2a24d2c321ea3d7c13491691ffe0db4ac29449260a3a9cabf8f4909d6554c7e2861f0da24edc8a68feb2076238481f8dd5012a425c9dd88faa12f56148558d7d212d40ee98293b72075425eb0388f2a60b09a498288e1258643d47af84eb1d4e0db4abf8f490cce554c97893df212e3f7c29188f1287223cc8b495852412575c04a933b0ffe1fe44018fd3223244cc80e5169aafe45a47cf55d78cce56143689577106d50e627595bb073250e4a7f53059e92023c09b903ea587199c2758ea706da55fc7a495b1258609a498288df11ae4534aa988dd11f640f422784512bae478ca4b88e6aad3020cab480cc9d4f3d24753826904a623e447488dd2cc24f5c47d86b9110243748aa914b1d363f0cb2b8869238259e489e904aa1bb3a9c12988e904d223e49eb88fb11021ae4a64957f11ba43748748d970066238401f88f11fbe20c488f8fc120f254c499e95ad25d639ac83b86f71d7a456a9ebd6611b2e00cc470803f11e23d24753826911f223747c5825311d204c4a64836d2afe1394aa293d7090a239c8ce94e92ab656149288dd11bb235f4a975251a3c603349288fd123a63cbc8c6566182ce365a874cd97006623847a48ea704d223e446e825311d204c4a64836d2afe57cc8748f9f260a598481a90f529d2532c47d8df3229a44043f181631d9e4e1c70584271c4a54346be8805079a42a4aa6883905f64e840d64d979e923a9c13488f911ba094c47494c906da55fc6cb93d311e6199c8d6930529d212129e9d4c91d4e09a447c825311d223743338f8b06da55fcaf993052cc240d406390f529d2532c47d809527a5365e753825311d209a447c957f0cce43a2753d4c91d4e365c33396929b2f365c479956d295e237409894c92afe46fc8c895851c2e4eb499d90f1259d4eb6abf93ad2b0a3d24a325191a37e3d24ab688dd1f16365c47994af23223a9c941813106da55fc7e380c9018e238479880951d1e3b3c9688f1d090a520c8ce820f275e42a477e8f11100655ccb00927a9e23239c85481690fbe3c4430b88f122824b4c7268fe2a37f3d24ab688dd1f16365c8c8836d237e55c47e380c711c202547678485275e37f41c484baaae3365c479956d295e3d2446e957f2b0a4eb4ab851bfaada5324abf91bf2b0a53fa8dfd56d095e4cec46e8f8b1b2e46441b68fc726a623848df8ecf11e245cc7889482aadb4644a64836d2afe3d2447c84eb2ada388489195c7018e41b404a948320c64d7499d93891be541b67a4957f299223e42758e212b8e448cab6919106da4464836905f2b3a453447388df26e5571e7c58f6f2b8d3886ab688f909d6365c479919129920db4abf8f491c424bcc9e591a920be4d747c551a98cc60db47a48df3229a237c8d452f39c42198cab688f909d64644a64836d2afe3d24aa992f3018e520c04a935d21993886ab688f909d6464409894c906da55fc7a48e21294e4bcc063809520c54bce7c58f6f11be4bcaa53c4eb1d4e04c41b68f491be6453420694a711e236cc6c681aeaadb5324abf958522d2199c7cf4d979b2e3fc447c4d97aafe23746cb86672be5365e46e8f8b23223a9ca64836d2afe03240638d97012a4f4c47d91112ad946467a49191218a53d446e8f8b1f1223ec940813129920db4abf94a522de)))) (q (q (q (ReplayFast.packedGroup 6 0x462c47c88d9100a210c9e38e9711c23ee4329518b9f0e47dc72281c30fbe448c31995d32aba39b484481990342066c27796372316572c95395b711ca40fc91f9109277e08b4470903125b63ee488b94f121ce18f4478836b2a523fa410291e911ce2364add9164aba73e5c0e187df0336574c34e93a511c2239421f93beaba723947cb84ef03861f7c73690890336448cae988fb259e4c24473959311c23ee42fd911727be4fb447886150c123bbc86980830ca63fbc95b913111e5564e0cd88e5277e10fc7cb55d39f2e13bc0cd8f8711ca56dc0e18e6d211206640d0819f2246574c478959311c210fc9df55939f2e234cac988f307321f7c2fd921d0a465a8c31888e71bb248a46f291e921aa43fc7dd8e649bcb23cc8548de507ba4a546fd93d0aba73e5c27791232bea2384ae988f3073257aaae9c5fb1f722024ae98fdd2a8d3e1e7c38f97206a57347988199033640aa81acf871f2e23940d0819b206a23649be50359f0e3e5c277903521523bc281acf871f2e23940cd87df034248049bec4ed26f93e1e7c3955d11ca1f7c7369089033206840cd93bf254e40fc470906b1e62020ca1a8fb9206a40b474493f5203e236490090a924313e1eaae88e50332066c8918f87207e13bc47c880509d245c447d8ee91e8247cc31d8653217655a2844c11d1e91524e4748f3129264564818569391d6139c13a906ea74723e446793a2a8f3233ca3c53a3900a447a81ad0352cea4e8aa59c8e51f4e4424798891329664b42741ce8311d613c4b494f4f91c249e483b8e351d7646e2741d30511c939fe4728e7f1d063db47a79089229d3e5e47c88d91f155a4e472930511d65a4c47d8f972aba10fca054f9791ca4c14475825d1f2e23cc7438ff111f13a1e8f5969311f6239498288eb2992097477e8e7f1d063a1ca0293e32b0a56dc97892a923f2474c6ba88e9224648fc94188cf2aa659d49db8137033206247d38e3911c239acace94e106da478c9f6936f2b5621d4a0e95089cd7233c73591c71ec23d7473b941d0cf220fc99988110c914f8e8f588e5260a23ac12e8e7f1d063d3c97188e927c609b49569335039e436aa02c8e5260a23ac12e8f311f4e466c941918520d6474ab49c8e5260a23ac13a825d2c1d40d67b692d0a193432481a4f7789be2084aff4f979f2e3ddc136969311d53dde7bb969311d53dde4748f9704ea23ec447906b1eee3db47418e871fe6239413094052af24b44798843f1f4d55e64728e8f11c204dcabc4f779eee200c47c4f7791f23e5c7bb8e4b11d609d446788fa9c974c144724f779eee392c97a88e89f2f3e5c7e094e7023a41ba7cbcf9709de53fc4754f979f2e23ac98288e49f8323ac98288e49f2f23e42738f9711f541be475906f23f13e5e43f8f949d573aac7a450c9842a4322929c8e11d1e1bfc300915aa9cf4c1447251afa8d24b42922d231246e2ee482c9243248a48b48d791b718f6496ca7392532362468c98c8c531f2d3ffeac28fff25515836955930511c9502e47c88cf28155a665998b52a59713bc80f933b26a620da8b6c8d922d959de8ce886b0901570ea0e95c29fd304748548fe89f17502c475930511c9502e47c940b11d23e2cb3b88e7023a093427891f920d609c496594c11ffa3eecb4c822b2246070cb068fc1271e40b447987fd2bd652dc478836d0fc223949f3931711c217dc6d2567789e259da7c5d40b11d23e2c475824d11f213c4ab988f31ffa0db489192b1265a58fc7a952b1a562502c4748f8b11d609342788ffd2246070c08e922911ce4a9c13888fb218252ec470957311e623948c7822727cd4c3698693112b923152a05c8e528164c14475825d2045502ea0588fb09ca3de2967c69511ce499613a91849ef33d24472825d1cda502c47d957311e63de49328693259e0db408e8fd4a4cb3de447c926527b64cec9588f490386239412e8e6d281623ec891957311e659e479c9699298252ec47094db231e550c04394530c5a0db42948f4311e2102415c8405247636d2a29c8f30fc61f7c3f094fb11e2514c8485543a976238409b88f32a861f8c3ef87e11ea253ec47890911d6a514a79ccf492ae623cc79c836d1fad3ce647c92650ffa3d240e188e504ba39b4a0588fb2cf24b3c79c960ea59f5304263960ea4cb3d2447c912324ca4b3a7bccf4911ca0974736940b11f6239c08e8f78a817448cab988f32cf2239447c888128163f043fe930511d613c412e81c3245e5594b078f39a2460a5ca318f3911e214a475855658ffa448c98288eb0386097444088f30d26239c8168ef1023a3864b079565243623c4835946320ee4e4c6c1522f91f24c1447587fd205a2204a60836d1de2047470c960f0462486c478906b28c620ac83b9317245d4ac647292b104ba52349829022a5274a4ca3f4f5389e24752ab4cf31011e52cc86552b191d64c14472548da91a2392978c8eb049648a2a2ed45d2986239a79cc3692935523647c8805259e4c14475912324c9571685483192b8a4842a8bd5172919444691f910aabc32f1c1088bc49ba7374c1ca95e09e9323ac98288e4a06b0db40664ffb86d23fea753c62d04ba5692acad2b3134a447aaa1c62d2a865652b3ad1eb1eda4b428f8d1f129e61642965d30511c9392667483b319cd470647491c11dc6392496851758a3618b2a2cc25d09d2) (ReplayFast.packedGroup 6 0x3604472906707a21202a2fc44d11ca4f7647496690916096c9ee54f7887e23928b5d58f22d6541a9a9d5851ffe4d4c89195749feb096c8dd9176a7ff52bc7ff956127fe23847fa94f6a47b1f8c3f0929d11e154ae8fe836d018d3e468919317281e3692a85d1fd2a1546ae8d58f709c6338c47c854ffa9fe54aa7f4cfe924793cf679e923ca4cb499491e506fa9fe41ba922ce3124895746ae8923c9ea73d4c91e55c3ab8648f2723c4ef24794bc6a7f92f0a817502c91e52a9a9fe4aa27fdcffb24793a9e753923ca8b3516491e5185a30a48f2abfd57f1c62391aa87d50f24793d7e7af923ca6374c6c91e5273a4e648f2733c11d24793f6e7ed923c9c33386491e5563a9fe558aadad5b52479559eab3923c9eeb38c47ba5019a03248f2761cec3247946ae71891aaab2f565c91e5309a9fe4c22879d0f32479468e71891a2ac9755fcb255617ac2e48f29f7d3ef24795816b02923cab3f53fcacf55b7ab6e48f2833d4ff20cd3ff6a7f8ffca8c7518c91e4f259e4a48f2835d06b247953860e1923ca8d751ac91e54c1a9fe5302937d26f24794686abf91a0a4ab38c492a5269a4d248f28efd4ff23bd47568ea923ca37b46f491e51cda39a48f279dcf3b24794216842923ca0d353fc8345477a9fe3ff2a3ec279247959a6138923ca597071c91e4ee7838248f274ec949247945b612e923ca3fb047491e507584da48f27e2c27b24794b3e13a923ca55753fc95554f989c648f26e9d4ff2551520e0e1923ca54f53fc953557784c648f2931d23d06da498ab49d23d0386493412d9692a09f48f49b5904ead2753fc7fe54c9889e1202aa4cee111ca478c4728fa7207e077493e4f7f89e248f2926c4ed24794c767dd931c9db33b6447c565dacba23e29cbd39711f55a36748968ca77f4efc47253cba79623e27adcfbb1eb5491e71892472499414e718905324994c2e718930b24994ce699c8f7ea48738c492152179c62485ab38ce312ce13a46130923ca2eb184c8ba520ba33a55741b68480a79348f4a7f94af1f2a098c95491231006233ca8d88bb11e25574aa993c923fe482a74cce991d225522905d20b26a54c1634f918cac0f2f1c10b8bc4acdb38c4b36568d827e5a32805c139201555feadd8d48ab3340b41cc9276ad1f5a3ca56522da47a139c2288e269c6353fc60c523da9fe23aa7c8ce4920924c2c926930d1f222ee482c923d1c6154ae475825d2a55490e921922cad333e0cb2c8bbd20b649245e38bb922ce48dc58e96989c7723cc71d838d2b3157fe472812b221236cc0d454b3a5061a8ca5955bb91ca53fc47595bb023a57fc47d957f2c0e40f4982826309d65324b0288f32b4a0db43ef93bf11c25a4c85490ab2aee520c6e994f91f433e840665693a60a13aca7f88eb2afe581cb0288f3299256ec08e95ff11f65a4c4738263259e1f7cad2836d1f8a1854304930f277e2384747907523fa20f4438916d1fba40b474e8ee6abff4c1427594ff11d655fcb03960511e6098cadd931b20d6532408e95a506da1f7c46995ff25960e24472966928fa238443a927928ee4e448f194e12a5255dc0578e66a8fb4c14a7f88eb2b760474a6484eb04c656941b687df2c0e55fc46992cb07120e54b0288f32bfe20449df88e11fba41dca3e85f711ce5384a2f8f3129a1581e982843f11c956ee98294ff11d6098cadd843f11c9413e479883907325742addd3052b76147cb3488e0ab7753fc47594c9260a13ac08e95a506da55fcadd88f30d3a1f7cad393b7209e4b2cb0383891baa23ec90196692af937568558dd4a09f53fc4759305263641ac275811d2b4a41d41b6957f2b7623cc469916d209e23ec1ca969311ca4efc815923f1baa238404190212689480e9b5920320ed4086473869d0fbe0da498284eb226a42ac227848505ae40849cf918d25ae59dc3049474ab0345dcac0901f1e4e40b4a835581a2ee3b94ac081a8aaff55fc475811d260a55fc47594c911b2574c275907b20de569483593c710da21d434a92cf11ca59a447388fb06da10fc470922924de4214408881911d2477447983992ba247f43fe95c324ae412c2fb90e729e24ff49b753c7a60a55fc47584eb20de5324ae995a520f61f7c1b693c71efa4f7c470966991ca10fc9df4f7d91b2574cae191fd2ba23df4b348399117623cca3594631fba23849df88e4a78f0db4982957f11d6532427588d92ba6569483d87df2aba21a44548843108a22ac9e388e523fa238485495d127be0e641c4950b2c9a23ccad388e91d1e58ec9da530591f24c147cb88d911d621d443988432ba613c4a648fa522460db408e93c72c1e3b64470946327bd3e9698288eb09e2574c7fe5305a60a2392938cee3246a212437992709b0336047d24eb989c20e2475c54c3a986461c47355d384ba23927a4c8e51e92097498288eaa0473ee42fd86529e474c1479188ea9e933d2498290229e933d240cd95d32aba3a5c7368f870d3a16348fb4e6daba655747c387df1cda42240cc81a1033e066c8918e97231621bc34a8867233248fc88488e511ce3cc40478083039e23847dc920109de4c24b1b95cb2b6e23ec8a591fd0ca63b747d490a90c763b9ca858ebb22b54806736912311f25304402884324023eec329917f2b2a18ec8169479284e379274bc5fb11c24efc472518baba6070c3ef819b2246)) (q (ReplayFast.packedGroup 6 0x4934a9a957723ea58144798de711c25394793907d29e2439c47294f72aee3cec8fa924d026e57fcb28955326d64774a8d881f103a23c48f78ffb081210149c88ee50d26383447395ab2d2d379eab08f8eaca355dcaff924d207e44246c988cf134644649e596511dc223c46f38409080a5602b02d245249a581446788e5248a4934a9a9605073255dca7b94e523ea3c9c79e92632a0e4b8c45d94f121ce554c41b883f21521cac721881f102220749338e3b23de4e4434988e72b56426c4708f4f2902182c7b05263aaee4914926960caa6b54d4816924d248a53dc4728e91203e22b4931960d11f5426e472909b279d5836816836d23fa574497d4f5386da3d4aa9ac8e51d2254d4b06864d254158369228e9123e9498e926924529ee498c1b688e708f61204ac594c90fc646744728e912a6a3ae4b0693b3296623848e8903f2d1a1a4c0978ee5090e12ec9528fc92b9a41549518f67260958361b6902d203e12ec45688a5097e13041f1960d21524842793d5771e4e520c98c4f27a48a55dc9df92452aee47d492694f71e4e3aac0ca923f207e44246c98e470712573c1ca95852b6e3b8483794dd06a6532411691ce9c8f55dc7558195248a4934884923f11ca53dc25d8fbb04764b6c8358f5e9e4f4914793957723ea4934a7b8e471eda432c96895851ffe40b4b3f906f032a12ec118923f20613db67939577249a49148fa8e4711c2147c35386a51eda0e641c495cf072a23ccac28fff24a6531c89181952aa640fc8848d931dc256ac1a994c911ce120447d94bb1bda41dc3fc957b07b53db635286a71eda3c9cabb924d248a47d4723851f29ee407c25d95c52b0a3ffc99e9123032a554c81f91091b2647fc8e08ef92d3e0dbc1b4835311e24d64a9786f5214147feac294f7249a491425d901f0d461a9c77d9359215247fc4d088cf107a23ec76e93092976239a8ffd0a92876147c8ff91e71072163c73a90eea6b30f641ee836126b15716a7b924d248a3c9cabb84bb203e47d49509561115a22944799319032a40fc88495c51b26406298cd24d28ed46c68769286ad2f04dcb4b53cfa3a24f3c7705231a2a259f491891b126324954ab18be6a48b10fc4725053a0924ce4b4c90531f062c745998b53246e2ee482c9243261a497c7ba967d248a3dc490293faa35f46bc951511191ca074c88453aba49a239c3498fd30c5a14a44788e27233a4eac47d86c322214eae92688f11c4e53dc95284c1263554d67558199249a54d495388e5087e4eaaa9ac8e5087e3aaca9a822d03324422a9aceab29ee066483588e5087e493481f9109247e53746c992db2a6a3eec47d84bb06da3ae46f194c91dc13aae92694769f1f407cb02902d1f1d517e926912328ed3e3e7c792a0a5af561495384cb07bd47561b691d4a9ef53dc47255fdabfa4b5a723d5b70d3e432aa7bd1fd29ee391caa9945f1d56239c3498e6711f63a44ad290992b22442481f88f1219a364c89a545fa8be507c99c8eab11ce459c58e94250d262f14733918311f610b44798e471a6a320c2148e9129ee4cec8a08f490fbe23645ae8baf19ea3554b2c9049177a468482d9247207a56147b7916128763ffc8348b2b031a2f9c5998b43242e2d4ca108b4d261a2ee4b379059176a401c2c6906917ce3a4495390472b4e3a9c309860f273659b47b88d2f1a5a3bdc41984c510463afc80a8f152b3140f67488e47207a065c7fe503d885a23cc8a087df1d56239c7238e9129ee4cec81e88f10a521dd43a08ff2a07b53dc7489141207e399c47d88d9207a44246c991e31b9e44dc8b5902d2756590289bd4f71d224efc4705141a9ee3a4473388fb1c8e45044788e27089a45dc095903f018a399c47d8e4729ee45044788e27089a45dc23d812b226e113c7489109207e364c6db8db323c63744a7b91f5085a23cc7238425071240f4b32956127fe0b8416d819d25c144de713844f1d22561495384cb06d20f7c884903f209a0e5489b5141a9ee3a4473388fb085a23cc72384250fc21d048a09177025640fca589585018a4a9c240847b299241342659549072a0f7a9a3c36f0b0a4d1aa58d4f71d22517c21688f31c8e399c47d8eab11ce1f843a0914122ee04ac8fa852926763fcca79907c9fe747d434988f30b224eac9df85770ae215cca7f95a511c255f47f994b0a283562c226836f1c4e45049df88e09d57399c47d8e91259e3aaa733ce471d2253dc73388e726ea45dcb4a936711e256ec22b8e26ad2b53dc7488e47267647f497d4e67a8be1b0c21688f31d2253dc8fa8e6721524d9c39e88f12b761a4c21688f31c8e1094748945f29ee0da4713958b233a45dcacd812b26ea5a548e5918d25aa15dc2ba85730c1e3fcc78a95072b0a3ffc95383db1dce5142733ce471d2253dc99d8e6725f7554c97d545fa9ee4cec474825b28be23ecadd924d085a23cc8dd91772b160da4aa988f10e82399c97dd5a52ae93fd6792819723bd517e472945f11d23fd4891848b04b659a40c692fb220610b447981970fbe53e4a7b93dd1eee405446c9629254e47d481f90cd11e2561483e8095204a598a7bbd4f91bf20e54770910d08ba3ddc70d4ff591d259a4a7c825b2555517ea2f844d11d253dc7fa545fa8be23a4b3494f904b653dc99d8e27090646f447887e326ce20f2a2fc8e92cd2122ca7c94f728be) (ReplayFast.packedGroup 6 0x354ca059183234223ec8238cf520de3f14b3492cf28fa2394a3588e917ce2f14222844322da53fca0f8e5b25524c2cb048d3516564ce49658199033e52ec34991671f062384a8f9293163a5a9c5a891511fbe149c294851916662ef4a10967d18be416c5dc8f85242e41645da930d2ce2401c91591a32ce659247b88d2f1a5a208c412950f09920c6423e88f305b657a4798928eac93314c8db925d208e33d4b24968f282559ce99c8f832d4e2ef482d921720924c2c98696732c3a16342c59506a78b55dc47c8e9d2aba502c47d8f9706d24f145d790491aa6460c8d0904719ea2d748fe906f29363f14b3492cf28fa239488988e917ce239c5e28445088645b4a7f946b283e4aa49858d3516564ce489192cb22ce5a647c194bb163a485c599930d16a648dc5dc90592ce246dca8f91512cfa3e145da90072456468c6298db71ee23e649189489240a3b926dbd06f11c204dc8b683691a5a4feca8784c908fa0b8416d808f27ce36dc82e551faa3e3dcc8868ef29d3b239474e916d1ff93a7674e91232b763fec3f183692b1646d4b21959b1e063edc47386932976426481f808f11c13edeadd83692b16590cacd8f031ff610247db91f522461f8c8da957711f256ac9168ff520ea073c97890f91e4a466c7ed88fb2b0a4edc0ca869312fa2384467940b1ec25584a258e771c225114aba883f1cf64e0c8f28e352c463aec8ad940d2b2e4b8c81683e3252a3c6c7158d910491565e8399596a7074e0c38b91b8a88b41d43fe88a7288a4b8c81790e31b1e45141245643a2463b9cadd8ffb1a6a10241b4958b236a2cacabb88f91aa623a4b2188e7178e56ac916937511f6592c77288cf110238649d1930716ba33d45f38baf11d2507c99c8f8329122d4491b8bb920b23c0cabb88f90ffa527458e8b33169a59bc5da900711f62204467917f190a23cca3096a7177a416c90b904926164c346a98e312cda5a5cabf8ef9289a505a70cd1231dce590cadd88e911ce55dc47c922d11f62204467917f1c3223cab21c3692aee23e4b2191fd2935590eadd8ffb0fc61a4cb219099207e364c1b4848104224a0c4748e8323ea57f488591fd2b69442e474957711f256ec349836909024674885918d0c1218549ed91271df25324b11965ca99323e446788fb29923b8487288f32ac2023c47050e586324392afed5bb06d212047fd87e3236a1a4cb21821125063a0c8ce958b2aee23e4ac29161287656dcafe906f231a184c30793db28a2449c6e98fd507b623cc854957b257643dc37d8f169d0756ec7fd87e32aee23e474191eb11ce1a4cb2192831dfa23a48e995b71cfd3bf674188e72aee23e48f58efd2b763fec20483692b1646d47db959b1e0652ec470969720fa23ec467887f27463e54b2a93369ba7374ca2583daabc7448caf15577a49a55dc474825b29ee4c6ca3b836d20ea448c47386932d2643cc9bf92a50456590e4729099221143ce21f88e49cf347f473c5693ad2610fc4725693aaee23a4add825b263659a447d88cf2d2641d4473924d28ee448c1b6848121e652ec9df88e09e4b3c94b2191deaaef56ecabb9013249a54d492294f729c256e447988e5279644647ff91232b3e554c3fc87ff1b7656ac47393ab0d2642626ddc8e522463b84b4b88e1297651344735013a49a54d4ac2924529ee538447293cb22323ffc891959f2aa6404c7708dbb2d2e40fc7d388e1276e074c28f8d869b77478c472501386a6532424088fb1bda404caba54e1a49a54d47ff948329c22394a9a924d248a53dc6dd902d07320e24a72836906a623c4a97969711c15396479955311ca3ffc8919585254e56dc24094e520fa4b3c26588e707b642a4b4b869311e650ec8b088e12afa5412a72d19d2aa6239495388fb29ca55d446792e5215220fc8ee93c907b620444248ded28c64e5cb4b93951ec136ee922924d2aa65384a9a8fff2b0a4a9c6dd91232b6e3c9ca7b84bb0462434424092d726a623ea868c36911e214a41a994f7249a12ecaa988e5254e434475c92cf098e239c1ee96970d2642a44709099223a20f491f8edca1a30da4478836106a6493425d88e5254e23ecaba90a90e820f7486892951c764d646d68e2b263a3d6c9e79111094a384c9908f56a9c34934a9a8fff2246561495395b71e4e4914a7b9615100653844798399097608c4ae5955328be57fc9db9393035248fc81f910924ae4b6c8188d931e021904b0d847b09024b5c6dc561ba87656141b7836906a623c49ac85292c364a2aa2fd5532b863d82a9acf27249a4914a7b95352aee47d4a2f836d08f61f8c7af88e52bfe04dc93e88e11f1e147c6f388ad11e63a0473f8399097638ac84692952386545c85491b111e13d7ea9a95771e4e53dc0d381a9249a49141b6958b08f6517c47295ff207e44247af82371b2636e49529119279638b47ad8ee1094656ac8138f549b7323ec8918db91006228c3fe88f3073212ec7168ee51c1e42348688e011b12486c7ad8819094a4c9c9dc545faaee517cb02527d88f6562c93e5605ac0a23ec4728f5f86da53dc92692452aee47d475c907d2d2e23846f388f3073212ec24084c11ebd41f61a994c8ac0b4914a9a957723ea3c9c92694f72c0a23cc6f388e120fa4a9488c88e5026e5a5caff81a92212375cad58353299238b411e8f552a4e3d6a83ed4f7248a))) (q (q (ReplayFast.packedGroup 6 0x478caea87f91d1e1bbc9878e991be23f4ca839289259a3f3496c8e570e1238dc7528e4f0f3a15fc998879eab4345b47bf947706da448ca418e2723fa4c5ca4b96352b4246cc8f1541fa83e4ce49249699177a2d7472d8f1eac6b45b4b1a93bf11c13e46713916d1efe520c8fe836d1f2251dab1ace270a4623e48b68f7f295e520cb1a88e723fa0db4a3b914d24ca4614978940f2246081c47d88e922124c1c9db8fcaac6b58d430085f711f2389c8b68f7f1ffe47f41b69477229a4a9ca07912320d654bcad494c11db23eec26094b6ab53233cad48fd4ac6b389c291916d1efe520c1b69477281e58d2713d16d1efe23c4713929d0812512c47d95a12ca63fb425e84c1097e12246ee91e3025640fa7f6d653289623ec7bf88f11fda0dc48b694af1d7245dcb2c812b277e40fc4708f312b1e4a84ac2904c9d73594c7bf944b11f645b425d8eb91ffe3dfca2588fb2b42478cb2988f106e245b48fe83951f4e48cc06656599efe512c47d95a123c6594c4788fed22da45dc095903ea36747f48265653a9062cac7bf88f11c4e512c47d845111ce459cb2991b316ba59647b28fff2b42460c69a929d06e240b48b694af14fe23e46a991a119ea2ebc8fe9563208e51645de93bf11d22f9c26084cb0992416c470930b242e53041ed8fd507be34b498689a121520b844798c83219e3dc47478f3123c649dcb3a8df50dfa31c4a2e8f74a3673dfc4788e27289623ec22888e7253a1f8c8b69483236619846d28e7911f220147ef86611ffe0dc47bf94af23fa558ca9595f52b4654a44748f31286a23848728fe91c8a3ee428b9023107a448496886391cfa41ca73cd4831ffe3dfc4788661253a1f8c713944b11f61144473916d236636941b891fd209a568aa25c8f120df3ffc7bf929d0fc6389c1b8916d295e520c8fe93bf20de2384a258e7911e637b46fe83892ba243f49264ded9efe3ffc8b691fd2b4a4a7471383712906568c9a088e7292e478c04a8ded275e0b841ed53419ffe47f47bf934123c64322a25d1fd2b4a51dc47c940b119e512ca60950b1f76473488f92791f97570c318502da05a23ec5e28bc722da3dfca578fff29063f2c47c940b119e5574a60923d1f76447c75b87f727b64efc470937511e25784b5193df0bee19eca5b5375978a40b447d8fcb281655748b694af1ffe23e446794c11f764dd47ca88f3223e4cec7bf9341178e3fb4713929d20160844b038ee51f4e44249558e2b23c606546fb91c29f9745b47bf843f1f9623c4713960726353f2e7e595e1a2da3dfc89194769f9710fc5e28bc722da3dfca418fcb011e2384b5193b722120824af092a7017e12027e5c43f22da520c7e5502d978a45b47bf92649f972f1c81f93bf276e3f2aa57cf7f22da52bc47d902d2aee5834aae940aa05b52bc47d916d205a10fc8fe836d2ba24bec99d9436a95f45b481694af11f210fcad08ec3203e478c72a8f22a95f45b48168fff290652bc8ea88f323fa0db4a3b831907be41bca56912311e20edc26591e30fc24c5c7c98fa0a49b10fc9268e9123fa4beaabbc8f9114e22847c54fff9efe3ffc473957711f249a44d08f8b2aba56f493088faab7b45b4abb88f924d226847c58f7f2b7a3ffc4739483230a55dc47c89a11f1655743fe8f7f20d641d49059085106241dc9c9945ea4d33dfc7ff88e722da55dc934955d2816499447d52699efe3ffc473957711f249a4467926111f549a68b68f7f1ffe239c9348e9d259e583447d4e9d9efe45b48c25269a2da3dfc7ff88e72aee49a48c24fff9ffe23c47bf8e9ca01710248054fff8a521a4c8b694830fc23dfc7ff91fd2b4d3ffe7bf916d1ffe47f49534fffa76e55dc47c8f7f1d3a1f842948fff0d2645b4a41906b28d651dc8918e850c5a4474a4f95c311c23af475f8f8b281623ecb3492cf11d2023c8ac9567246a3a048769513258a15dc74f523591d255dc47c9235112a524c8f89030a8d73dfc7ff916d290651ac8919476a8d755dc47c87f728d63ab4759906b276e1f8429486930c5a425447d966911d254b4889902d246a524c7a991f1215258e4976552d8fee3ab4759909511f659a483593b70fc25574a96923f0e8a57ea7ffc69322da55dc47c94832b0a3dfc74e92a71ffe23c489195e30a5246bc75e92b31d0a51aca4f51afaaee3e2c8d79531208a3dfc74e88f1290645b47ff95e3276e14a489195b72b0a4a9c8b0943b28d21a4c47c92b30fc23a14a0589a124de51ac9f78ea722ea23eca4f911d0c1e59a475f88e111d24a1c1b790ed0b0a3bd433792c9268e4bdc2228e73221a1cfc7ea92baa50f23a447887e1250e023c39f91592c5a23fa8d7cf7f1d3a23c4294948322da3ffcaf191232b6e5614953943b28d21a4cabb88f90fc23a14753952d1f16502c47d966911d24acc44a9675110a46bca4f94f326264f04adf9512a56756148b68f7f254e55dc47c943b2b6e3a744788fff2246520caf186931d0a14a43f08ea72a5a502c47d966911d2570c9db92b3205a47ac91a933d206245643378ee31df60db4a5691e2aa5b1854ae187e1276e5574a968ebd247e425447d966911d23b7c76e95b32781520e8b694831efe51daa89d51321da49c2983c8f9119e4c1a74ed1fd1d3a5574abb940b11f63e5c47392cf20dd3e5eabb8e9d2aba3e5c1b488f92936444c9e28baf2092) (ReplayFast.packedGroup 4 0x520c5958e272aba10fca3b8baf1ffe558c47495a52a424ce47c1916d1efe49944739167163a2ccc5a994211772507c8169059248647f41b694ad1bea31c41d88fd5190637e45f383db1aa6502c8c191a124e633d469a92cb1dce392422188e1011e57d49f3952b18ba00b4b388f7127f64ea46d98059201d59c699c8f83163a2ccc5a9942117724164b3891b718f6496c824930b261a4974b369315200e33e45da8f131f0a493cb3e8c7722a231947b98c511b8e311aa3bd16d1efe51daad2d16d1efe389c21f955d281623ec7ff926511ce459cab18be723fa56946a991832342411ca3b836d175e33d469a84452a3a110c8168a7f29062cac965911322de4edc09b812b0312066447093fb16862d74b5191aaa2273dfc8b68fff1c4e557421f91fd2b4a0db4a5791131f76502c47d88f91f162684221844529063b84a91910d089e42aca7d92bd1faa427c4798dcb107a57d4b4894569c4f389c3f08f9111ce58d48b68f7f290647f41b6914d263649949a095a5262e582c10388fb07124424aba93b7267618c4ae1901e9f2358d4713916d1efe52bc7ff948323fa0db4a3b914d26363e44a0793172246467410b906b276e53b4a4b923f22de023c04a88e10bee1804b0595a111f64e74aba906f209e4cecb0a88cf25ca585c88c92a511e6)) (q (ReplayFast.packedGroup 2 0x23e46a9955d1f16110c222902d22da3dfca578fff14fe51dc8918d352816268467a9183175e47f41b692650762558c8d09049295a239c7ea83db11d22f9c9858df522ce23cc64190a918e22c745998b5328422ee482c941f24864c346fc8e8f1fba49dc77b86fd1ee2530cb36925f20a63dec8118b5c9bf3) (ReplayFast.packedGroup 1 0x8e52b76389caae843f2906502c47d5483a9062cacad2952126723e0c7248e27087e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000101002000000000002010002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000101002000000000002010002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000101002000000000002010002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 121, 169, 180, 188, 224, 241] 0x2000100000000101002000000000002010002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

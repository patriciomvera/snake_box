import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc53897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45588d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1161fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1ca324628c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3284d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd219c32863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbbd702de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b45282d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1a631461883) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde19c27847)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32829) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023846e8a1)) (.fork (leaf 0x20220430841) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x10e1bd) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x6b056)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4d81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbfd782ee)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c6284d)) (.fork (leaf 0xee1a433863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045e8a1) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb4d62234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x10b139) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234467851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10d19b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a86d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc5a899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e636c69893)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1a632c61883) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b435865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1101a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x10c175) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x17a2e45a895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb8d6a236)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2ec5589b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xe618c29833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb0d5a2b2)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc53837) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11e80c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x2023045f8b1) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11a804)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c48821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043f87d) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235462895)) (.fork (leaf 0xee1d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10615f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xee1cc33863)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5602c)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbcd722e2)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f45682d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x19631c61883) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102175) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e478881)) (.fork (leaf 0x16a2cc52895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb7d68236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x79072)) (.fork (leaf 0x1722dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc0d7a2f2)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1322240c809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc598a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x116a2b)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c456891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d45683d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6604c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11d88a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x19a324628c3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43582d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239471865)) (.fork (leaf 0x15a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb9d6c236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb1d5c2b6)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11018f) (leaf 0x110619268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc2d7e23c)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2023045f8b9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb355f2bc)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc3a873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44888d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x4f01e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xbc5712e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1c631461883) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x1722d4598a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11b806)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x1722d44c839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de3ac738e3)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1da1c43684d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62b4558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da374668cb)) (.fork (leaf 0xee1bc34867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2023045c8b1) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1e62d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1722844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb5563234)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2022043e841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45a839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622b454831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234467891)) (.fork (leaf 0x1da1b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x5b036)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11519b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x120890))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a16f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c72869)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43584d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d2394718a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1722d452895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb956b236)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb155b2b4)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc4b837) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11e88c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346588d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14620c11803)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2023045e8b9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb4561234)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121812))) (.fork (.fork (leaf 0x102139) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be35c6785f)) (.fork (leaf 0x2022043f879) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xbd5732e4)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a3144684d)) (.fork (leaf 0xee1bc33847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2b44682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c728c9)) (.fork (leaf 0x13625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1c631c61883) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d1a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10f1e3)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1ea2d459895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb8569236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde19c17827)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63cc758e3)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c71867)) (.fork (leaf 0x19e27c4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a839) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xee1a433847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x19631461883) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19623445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x108153) (leaf 0xda19426845)) (.fork (leaf 0x1762cc5583b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1762dc59893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb6565234)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x20220438861) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722d454839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456831) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1da3ac728e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x17e2e45b897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4d88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x420740c815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da39471865)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213425845) (leaf 0x87)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xba56d236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb255d2b8)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc357f23c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23140c988ca862b2a14384431382b61072187c6a70d5a0aea186c1dd0c7219cc3184247848e2d1c120430b919a2e6446543078e4e0bd2182c7690ed62c02181c84d172e214217ac85d10ae07320c8c50903fa064411e42f19002286c42442ef95da158c42e882485c30f1416fc4e5097d0b2e48a891d16010aee46a82ba858b24244828b00857f0e241bb82bd868e0d240e14199833222c415dc8d903990ae616581c2856f01fc37142b589ca139c38742b3823a047c0e542b194ea298c26342ad90f621fc0e2422984520e2457042a1873e2bc446a88ce83332bbc456819911610a7e7ce8fac8447088c6ec429d8446375a14dc2231ba90a661118dd2852f088c6e84109821233b2146c10919d50a2e0848ce885130424673428782123392101c20319bd0a161018cdc8507080c66d42818406336213fc20319ad08161028cc084fb081465f427b840a32f213cc205197509ce1028cb884d3087462f4261843a317212ec21d18b5095e10e8c5884ab083461e4213842630b2129c2131855085610a8c1e8443085460e4209981e08841048c00849b08845fe423b95be195211ccadf0af108ce56d856684632b74156414795b2051a114c5a7045108be14b87b315e508ae2ed8ab30ebd08a6570803d01d9089e31086231601089608a8ae2844737340008dce843f330c3238cc484331c5438b87190e36073443a887716010846479838f06f5083e0e78ae68417253c4a881c4840b32d40ee8cb68407334c66a815d82ba2b9a0fbccef19e207ce0c68ae6821333840f08ce281f7322407d8c8a8017002c64d8c89191607cc005821b043a326c0848c4f18be31c40058c9d18f2320a0f9cc63165a3192084cc8b191231145918c468017088c084821d18c2086c62982191886084c619820303ee0814105820f03e6002c7d58fa91785002e0058bd083e707cc5ef420f841e2fa2105c20b17ed08161028c0683ef07dc60b420384223092084c21d04360834109821518ea31dc6318c6518be313c6288c45188e30fc6168c1f021208241018bff18022fec5f780a517d904266078c091816042410f422398f2321a110c22117d607645f6422184062fba10fc5f715c5087662a81df18ad086e10682191881083610d821d041a08241018c111826302c5ff8c0117f62fbc0518bec843b0854610421b842630ba10cc219042a08446114219842630c210acc190006306a109cc2703b630a2108c1f7041a30520fbc20503ee3012102c20b040a2fd2105c20f04162f9a107c20f04223ea47d38bc08423002c5e7420f83e62f72106c1f70412300a0fbc20503ee2fca102c20b040a2f92105c20b041a3e9c7d28bbe841b002c5e6420b83e62f6a104c1f704062fc20fbc20503ee2f8a102c20504123e947d18bbc8413002c5e5420583e62f62101c1f717c2080c1028fa11f3e2ee2102c00b178d080e0f98bd483ef07dc1018fa31f422eea101c00b179107de5eb81f395ba2f4a005cad9178900260048b6d001507c60048b6b0015079e0048b69001507960048b670015078e0048b5f0015001e0048b4d001500160028b11000d07860028b0f000d077e0028b0d000d000e0028b0b000d00060008b09000507760008b070005076e0008b05000507660008b030005073656f8adb15f9072e56e8ad915f5071656d8adf15f1070e56c8add15ed07060058ad7001106fe0058ad5001106e60058ad3001106de0058acf001106d6562800a83672b0c00541b1952e002a0d7ca95001506b6513800a8357289400541a99442002a0d3ca1f00150696499800a834724c400541a18fbe001a0cfc7dd000d06763ed800683371f6400341998fae001a0cbc7d5000d06563e9800683271f4400341838f9e001a0c0c7cd000d05fe3cc800282fb1e5c001417b8f16002a0bcc789001505de3c3800a82eb19b400341738cd6001a0b8c669000d05b6333800682d7199400341698cc6001a0b3c661000d059632f800682c7197400341618cb6001a0afc62f0005053e3168002829b173c00341458b9a001a0a1c5cb000d05062e48006827f171c003413b8b8a001a093c5c3000d043e2e08006821716fc00341058b7a001a081c599000503fe2cb800281ef165400140e18b22001a06dc58f000d03662c6800681a3162c00340c98b12001a059c587000d02c62c28006815f160c00340ad8b02001a055c57f000d02a62ab8002814f153c00140a58a9a000a051c54b0005027e00385490009026600385470009025600385450009022e003854300090226003854100090216003853f0009020e001853d000101e6001853b000101de0018539000101d60018537000101ce0018535000101c60018533000101be004852f001501b60048527001501ae290800880d3147c004406789e20022032c3ad0011018e15c800480c30ad4002405f8516000202ec2890001016e143800080b30a1400040578502000202ac27f0001014e13d800880a305ac002404582ce001201dc161000900e60af8004806b02ac0024033814a0012017c0a3000900a60398000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bb22c4c69b15c9161e4b88af28b0b2084576458383e22b1a2c0c82515d915fe4658af08af72314578457994a22bd22bbca5515e915ae0048acc8ad31b8c574456792ce2bca2b2ca5315e9157e5278af48227044c571411182222b8a260c4c115e9156e3098ae286170c2c578454f83b61672291c61715c511f63068ae28877185457144358c1e2b8a13dc0090a45097621a843b15fd08565798a0908fa119201ec03d15da159457240bd84f602f46548cab1942327c63c8ae1024a32246478c7d042a032e63180cb18c902f612e8c890a9e2b8463c8c7d042a318c05e8c64888f3a442238e928ab3034c06781c28aaf0e3c48383788aab1acc15d434d869a2bca1dfc3bf0385045e08b8ae28aa727ac5ce89e28a331464606425d84ba324a225c44b1ee115462258f6e8a9f097464a44fd89fa30e20e7c1cf1891153657787af122622b22a5cae90b4a151a2a4c82315d9151e57487190dcd15165778389071e2bb43d788b4866338fc1988e408a8735dc38e8d788a832ba438b86eb02c21c4229fce9111b63a4a29ecdb304c236c229dcd851aee35e45a445399c7e217c720453786ea2ca41bf42ff82b6109217dcaed05fe2c5417d404f809e15dc571453593f61312181c8510606108c3e58af08a670bd427981cc8a630354285824883af075c573452f84c21de45738ae309260134107452d82ae2b9a295c5a315dd14a61bd8b5306e9149e46b88d31601149643e888105bf0b7c57a452195e60a5421784028a3f169c28ecae101ea2c54078451b8b6e0c52191c7f5062f1584410426f8ce619e40e2426184de1e04571425583fe07f40e142318b6e183210ec8db15dd086e33d867d038908360ec855a840b0c8c18b837484072bb43f389f91051042657486eb16fe1b9a07dcaf1084a107403187cb046103e632787170e19037644388830389002e28d851d0212080c1098cd1040a098412a800b041a086c10e8cb1193e32cc6318c7901f2318c64f8c3501ba2b8207ccc3d18a203ec6328c631942327c6228c4701f217b457140fb98be313462e8c73190603ec64b425584aa31b463c8c8084c331e41308c831932002c659451d83ee33ea28dcd0d19f909f60fb8cf8842709f428d825d1932084c1308c848a3732bc12e8c931912322c6568ca11662327a12ec21318f2320210ac20918d1084e104825518dd082612e851b0a3a084c10a85190411147627e8c3a8a37073c62545198a322b8c604857718151466604804f181514266df80071b8114166fc80051bf5140e70385031c0e0b44704450395da1fac7044387870e2b8c765839f1d990e1e76583871d991246572849115e63d045068f4289233d0422d8f428897112c7b684911ed5112e2258af48a033e340f88f8e84d33e540048f9684c309546398269039e086c627425584c2140427e82548a03073c62644fd986a2ba41908c3689f32bc46f587cb1bd913de5748a6103a7191437141cf988a0cf4623403995ce073c01c81d289eb07340ef81ca89e71ea4414418195da208c414856303020732278c911121e2c02275c491145a1322274c7190e2e0bd226bc0010592135a273c84910a615cc25781cd10c62c02271c5a315dd137e2b981cc895f218425744d9942a27d44f444d785260a3a268cae90c8a2ba4530876d0dd113164f58b9f13c912ee3748ae88973191437444af90ce0732256c9fb13d1129e24084a689571f9c4fc89e886870d0c42f8aec894f1fec4008376894b2ba40b281610dc9128e579896d172625ba24fc4990e520d4a24ec8ab15dd126e3708ae889331cb439882f4892f0d1419d81ca8923134423e8af28917131457a44879282250c0e244858d3a2b92240c7e707122bb223eca7315d111ee3b18ae488f31f2446744778ff21ffc0e2447181762b8a027c04f15cd11be2178431039502fe05f80c3038511a61c38ae282172b8c308810b0c19119e4568aee88cb25a457944639e3e266c790445d95de07342d082bb1165116e23d8a0315d9114e25684ab047911462138b370841046e08d81cd000a0aca227c6b10d5a2c02226c6af0d6a2c02225cf6b1eda299457744498e461c7c580444791d623940e644458fde253c4f2441b933a267c580436d86da2bb2016c02d15c110664648af0882f25344a581c4882b34ac6a044138f4622ca208c7a9039910364678b771191046608c8ae2881722d45774409919e2de446643fd86a6208a1facae304d6046a1f8c63b0c610fb67aa81e51ead0f96132835687af2b8c1e9c27102350f1e08d8ae2877307343d488b4822b2b8c5908114875f29445c78a56875b398c73c43ab9db2078c76d43959eee0e521d3cae304d604521cdc2bb11910e0e1c18aec86c70d8c7c0439586c63dfa1c3c92b15e108061008ae90e2e1c4a1c1c8391066208a1b9cae50d3a05a434d43718f7623321b7c7c111990db60e682f50fc61e74412436993d22edc4f343679e3e10cc790436595da20845cd881e86c73dec0f38f7c86bb280434e4355912a0d521adcaa715990d660a681cc86af07d411e4355912607121a9c85910b62c020a2c14503990d3e4258b9b10910d363d78a5f12d106660cc8aee86831f9c4f3433d8b762bc2199c4c315e90c960e682f50f762142190c5a715dd0c7e57983ff080e011421781ca863b2b9c0ad8489041d0ae616982b88327) (ReplayFast.packedGroup 6 0x1d7a374c22f15dd1b9e06c858e8dcb07ec0fc86728dc3190c4d885668c9f193c38846db943a15aa09ac137026a2bfa36cc6750ce207121e6c56104190bf64a983cd15e90be617c8b4f05f91b5e57785a314e21812369c10f0286156a302caef0f5e1812363caf30b0e16543d586430399066e2ca819b08c91ad632185e48d5f24ec49e81c48d4b1e942e746a18ec619dc3af45338a662bb234fcaef0b4a179c0a685b88d3b16ac38c869b8e262e043874699932e26640e64697818a2bb40158ae50bea28042c043bf8cee27ec4f743bd877a0efa34ac75f0ef11a4e0fd81f903851a460aa859c8d1f0f2c1e481c28d1719dc50084c48a6b19dc29a46838062063c015467f8ba6153a33ec91315dd19ce16d82dd038519be4a28947038919b635e8ae88cb32514307c7c10b9d18364858aee845f08bc3d88aec8c133a147338e708c0b2bbc48384668c073bf478842999dda3b0414c45f99d2e3aaa2bece6d1d0d14f67368e808a2f391472d425384a638ba284ce1b1c5d140e28485028a0b35f46c845019afa365a27ccd511acd13d66a88d6c84ff09fc6a044ef9a06347226acd031a2d0a5e140853d1c8d0a0612985051c61094e26a825305020a5c6f144d589f23872129c49104a6183c6d44491892218346c94491850e18246bf4287850e18146b44287850e180c6a9428784fe17e46a1427f83ee0a1c69641f783ee09fc68c41f784e607dc68243a389e60e8a1a2c34510ca21bc19d84f483e31dac0f88911141e29bc563444b957e196213bcabf0af9028613b80a0813b13bc04e408789de021a110c51709a9052628b81488413082464782210a02329a139c20904e6124464843ed87da112a30ac3ed0c29184630886148cd73c7479846699e363cc2333cf1d1e5d199678d8f2e8cc73bd478546619dea3c2232fceb7053919767478ea48cb73a3475246579d1e3a8a32ace8d1d45194e7318e7a8c9338ec72846319c7a3942317ce3d1ca518b61458e2684473674111462b9b3e088a314cd751b11188e6b98d888c4335d46c5428d9a923572005c00b1a710826146820918d50a366338c7e84d33e1413442859f0609a213ecf851f1109367c18f88817b02f4690400b817a002c6914213849a341a05ec62104fa0a3414280bd0426333a310c24d1a15185e1268d0884d33e1c13443639ef20d8a225cf69089518567b3844a8aa33d942a846139ec615421f6cf3f07d9184679e83ec8a333cec28c44fd9e7214621d5cf3509f90a76764829c85373b1c14d43879d8a0eac1c38ed287570eac770453d9c5a141627c8e18851737a414542899bce0a22141cde50505140e6f0828089f30a5c28185051bbe13e46f745058a0a37f2281c5031c15088e6d7822284f336b413c42579b56095a284cda704a50a5e30782970a12369429e8db48a1314246e1460f9b1e18366bd86099aca18166a786039a7e17e669482879a2a09fe0fb8d0084e7329411041f78a0207dc143827f198e328c13941f783ee33ca280cc8d0923319c63d41cf97f6073a14fcbf9039d09a614f82690a023e4a134c2691f350a7e14f84910a023e42248c2691f310fb61f68f5309223d221f6c3ed1eb9146628c8f5109223d1a28cc3ed1eb513f627e8f4f09223d1227ec3ed1eb10a7614e83871dad0a761d58ee485370a6c1c38ed485370eac771429985320e1c768429987563b7a145c28b053213e46fb42998a0a3812145c5031c250a26144828b09f237d2145c5051c050a262818e1085070a0c14484f91be50a262828e008507140c707428185020a0c27c8df0850714146ff42818a063832111c223050214f46de42818a12372a13cc29d04f214f46dd42798a12372212bc29b04ae14f46dc42578a12371a129c29904a614f46db42538a123712126c24d051602f46658282849b07dc67b422184420a241408279199108860fb8cf4839f095c0e784fd04a6088412685188bef192457445f5807a2b822f9cebd07163aea279c92715e111a638a8aed0e321c6c38b81cd09e213ca08dc5b715c60cf42d7811a827307740c3815502710fc60f88a9d158d0d065008340873f0fc41cf846887e323c41bd407b83b602d4049807a876f07741f8428f80020a4c1db828e88e3246c493892508e20df21adc1dd030a055c09c400980120d6a100c1f504010b861708af48bdb08fc59f8242898f2ba43758b730dd1130e57a84c716ba130a264caf509922d1c2614115822a04620c9c19315e117ae2638af4897f12fc57a45e989922bd22f3c6e715d117963728ae88bbf1bac5744007800e1e322e8c6a315c9173e000879a8b9b079451545cb92d62bca0f3c1e71535172600287e081e303c457045c783be17422e2c8b315dd170e4668af08b83231c57845bf919e2bc22dec8af15dd08ee0ae823a812f0cf456e80968b77000414745b991622bba2c9c0030b25078e0f189348b4320a4576459f904e2bb21ffc3ff15e516760ee81388763078c1d8459b83c219ba2ccc1db00f503ae0758ae081eb03d457040ed81da2b82077c0ef15c103ce0798ae085ef0bdc576402b83b200aa0eac1d515cd101e2038af28807100c579440188022bca202c40515e505be0f0816e8943079425041d183a22b9a2cbc1dd0c610bf617e8aec85f30be4576459592de2bca2c8c69f15c9163e34c8ae48b1b1a84572458b903e))) (q (ReplayFast.packedGroup 6 0x1632011c02315d103262c480c90b19068e2f68ae513fe27d419e8ae904a2021404485b715c609ac11e81850386166419080df056e179c1e3868d0d0e1c6c38a804f0f72149c25785b90346164a0b7caf504aa13045748721097e019c034833d018e17b45728ae90496093c12885b715c609ac1c9823d15fe06140e18599064201f406f82b70bce0f1c32286470e3a06f40e38af308da11bc290816f03951ee64fa89ff16011ed613789e48f670b3c16480c715ce1e0657a8255098212fc57885ed04a22ba43c087210b5e2bbc5728ae915e22a4c3b3863f09761c5a07fc5ed04a21ec457281db01fe03dc0e18569030a191c1f2859d02ba1c223d8caed04a22b942b18a010e4e0ee407087a304de12123d0caed0bda0944572856314021c9c070878f0f3f121413581f304791e7678b8f2a8f372bb442e872715c9008e0118aed10ba2b943938aee8f330e6429b47978f92286c42947959e9612547a647938c2213f41b18613049a0e54142479188562bfa3c7c0b101b610d23c6c7c10f4a25042e7436f8e320732011caed018e2bbc573878d15ea07d45768ae715de008c57880c715ca07c425284f3124a248c1ba837b15c619f41358a010f1e2a4c53d8b7909d60dba3c7c135067a03fc2d787068f1b17b4128874f0e7f13043908af1097e2a4c57782bb033219f45c8839f0b7a1e0408287668e0f1c8c29980e70c7e1c5c1c1c2470e22192c0b18382894b2b9457a81f515de2bb457880c7140212945728aed140207d45778af10e7e16dc5498a7b151a13ac1b78b9101ea08043a7816702c61da438384f0894b2b8c135878d15ca2bbc5768af1018e2a4c53d8a8d16f213ac1b7867d17220ddc07a82010c7e1d3c3258163094a094407b87888f1b04d407f878b8b5e1d9c31f87170e9e074638882510c96058c123818903a11e261c182468e0f0d4c50a85cc86df2b945778aed03321cdc100874f01ee0d46325876906a616842a487a306dd0c661368afe85572bbc57680c70f0a19f45788af515ca28043c587850f1207d40fe8aef15da2bc41a8839915c61cfc2db8a8f152613ac24981990e6e08040ae841d054e0c6415582550b86062438388a50b091e2e26085ed0e4209443a781988f130dd43c3c2d905aa09523c2c37b16ae0dda398c7150a4d008e0118aed15de2174572872795da158c50085818a922e442c045418b46153a011caed15e22bd40638aef004619f41cf83770a8212fc549872715ea2bb401180c70cfa0ddc2a084e5097d1c9e39385af0ece2b9c38b85ed0e220944398438395ca009c0e8c1f30705046e2db8ae30b5e0bd40e683250f76013c4298a1b15ce09ac24a811b02a200e40e8802700a2095402c84228f0706842e1478195e212fc54982df0e7105165788ae30b6e15fc0c981450ab51ce639c87190e1d1dd657682f5039a1eac10147718b4a22da398c161098d1506063867d073e2bbc5c88af103ea2b9c0bc826b0a822bbc5c8817904d62bc45478a9316f213ac07a87170402057425281611146131c2e182510f96091c20e8ae5092a280439845418e4e16bc2da87670e2e1c44325816302c2131c128839b848e2b9401381f314020e0e12a859100020dbe2b081c482f307d45778af115c616dc39f847d152615d427580f50402129432585a311460dbc0e240f595de2bc415d85bd0b8616943dd81cc80472bbc5768af1018e1dd45778aed15e22bd406381f502f22b9c011826b01ea04d42da838315e22bd40fa8aef02f2031c576802301ea04d42db85af067a2b9c1358a6914de2dcc3b884f3122e248c45f837b0e46171407387a9048e0734572854114021cc43b4839a8707066438b87110c9605842638251048e2b940138a0107051dd6260872103322b9c2f682510e9d0e6e50a8b00826b2bc4393870f172a1c5c1cd40f595ce2a4c5bc84eb0ee9008e57a8af115ce07d45778ae3124a16dc39f847d0ab62a3c54985750bd213ac0cc87370e2e08042d385a302ba192c0b081c5098e00043d187c10b9e2504128825515e6009c01184cf099a091c07a826d026a1dbe215848308491a5e38c85af0e1d05e657a81f515de2bb457880c70a6e13cc573817904d61dc40cc87170eea2de42da876f0e2105e60fa8aef15da2bc4571873f0b6e2a4c53d8a8d08fa156c275804f0aea066439b82010e2e168c3258161038a131c00087a302f209540c4869715ca07c41a9477595da066438b826b15de1cdc10085a30edf192c0b084c704a21dba1c1c73104aa0e0c00081c48ee309ac57a81f515da2bc43908b730bd22a4c39385af0b6a1d9c38b85410e220944325876f848e2b945008731070606240e2800104a90e0e5768a010ac219e41c183cc8ecf2bc415d81cd0f7616fa2c3c46502da161a3b2c5630a921d6607084848ea705d40b387108e9f2b9431f84c70e2d1d1e57689f90e8b1ebc1dcc58501a216820cccaef03320aec2d283b88e7f2bc42db87268e770aec0e687a90b891cde39b81988e73064c387871703991cde25282008e6b16cc2a7447f88fe115a398c18b03e6279a393caf10afe1c9c387472d8496097c123472b95e61ebc32282148e4f1c5c15d472595de073415d85a50b891c8e57180d504d6045a390ca7515dd1c7e2b4813f09751c1e2fa8ae1018200aa2a6caef14e21532060c0c1018a070a375c7630db2) (q (ReplayFast.packedGroup 6 0x1c8e5788722900327244e28a588fff2b945748af3127e13443228719033603240e6440d881a2bc2276c4ed09ca0582210c42116a210923acc5630eb21c9a3f0cae50c7e1aac2c647df91b216b42bf47dd946228bc4f247db849a0a1234fcd4d1aa91296252802315de298c57444a595d22b9c1c48aed0cfa129434f80c7026a17b234fcaef15da1a7c57287d990ba1c9a252c135018e2ba438b84a50bda2b9a3ebc26b048118ce1378632827f053409f85b882cb1c3c0b287088013287400447d5940227923e9cae90c7e1da425d44678816050423347d18f46173a3e7c49515cd1f3611783b88f7b1e3c39347b585b20b540e14135804604d41558ae915e22a140b08a6315dd04d609a8aed10ba2b943938aee8f6721345ca884e8f632bb42b18a110b011e8657185730b6e089c21a479f8ae6146c428815d0f9610723cdcaed10ba1c9c572479195d21c5c252478b9e1a0d9c3328f171e561e4a0dec1bd15e10d6657885b7124a064c2bf83590e1d1e2675d867d1d791e066ed822f1bb91c8e2d7857f029a1c3a09acaed026a008c5788a850e46058239fc42d0f21009624a841d00b2070c0138025041d1ce63d789728e6f093c1258afe8e472bbc5318ae88c6718cc2cb439b950a16dc28d81650e1d05862b28bb70af104d65738023026a008c5788a85018e13cc5728a0115de2bc40fa8ae90e7216dc5718ae504d616d43c5413595e207d45428ae9018e0dd41bd8aef0cfa298c09a81990b6a16dc38b8ae30e221294135864b02c605841cd45938e2a164a34fcaef15da094434f8ae5039a2804383c7a90b42067420546e9839a14cc3d4859f96de167a327c7170c9d080e57687af04051a363228ae489732b9412884b915d11a1e19080ec894b2ba412884bb0c7e2b92225cca1193e04b409981ca82db05b425d40f581ea2b8a11dc487095503fe0e682bb0f76234207ac26b0221008e57a80c715e203d411d84bf09822a4c011878507122bb433e844b09e60dd416c82d515d21c845738ae915de17b407f87b10b4612942a0444b95e203d411d8023018e1e142258ae68b271c6c58044af9d123a7a252c8bf0b7101f603e859888e73a7c759444b87122bb433e8aef018e17b407380c70bda1e843d8833d0b661c8c1cc8ae2804708ec07a80231cfa2bc472b868d15ce164c063838906ee0b3479982c9059e12fc1bd806909e617cc7158a931eea13040338f611dce34f47538d8d0bda112c06385ed15ca2ba4125824f04a20b2416784f300060ba4176885d0ac628041a8884d1392032424286450c8e03641ad840303860e0c579444b84a2093c1258e171b462ba46a58ae519fa12bc27980e10162034434380d101c221bc57284bf00d213040338a930f921f043e582df089616dc2da8ae304de0e4c135848515fe08f44fd847309062bcc21584a50941112e06880e115ca13cc3c78709072609ac0ae8aff047a120c0f98423090a10ac2254687909226d44e48484895f087c72084af0426344c4da8a1b139202f468d80c91e1a002c69a864505be1e541468d4715e63be46b08d5906ce150c3118d6f15de399c1118d850a7e1a1a257cae5109a214c2b980ab015e15c41a887c115c626f413585d1047a18e40c284af03891a3607a8aed15ca21743938aee8d0f18b46cc864904f20eb414486551c46197c71b86611c9a199473087931cea3cac7448f171d3e3c14759829b1de5164e6ed86e91bb912be0ed81c2894b06ec211444b93f62bca1c1c4f308de10ac03e8aff0b320e4c19e843486a315cc057879f15c50ade135818b047908ee57a82ab01ea08ea154c2a90b7502ce05980ab08690aae063838906ee0b3c164825484771e6c57741b383662c0207acae70476130406380f50f0a0e24576867d15de2bc42f6825115d21c840cc874e8477031c07a878507122bd43c38ae90a6e13cc1558ae681eb031c07a838906f60ddc27982cf05921e0457340f581ea2b9a108caf10f7616fc0ce885283a309542f68ae515d2094431f84bb0e2d06f608d8179857615fa07ac0f515da031c2f6825115d22bbc39f874e81eb2b9c57a802301ea07d45748aed15e2031c279892506ea0dec1088ae315de09ac5728a0102f20cf45bc85af0b6a1c1a0bccaf1124a2b8c572826b15de07d45748135152622f427585b90332168c3a782010c7e09440e840f581ea2bba0b7c2f5039a1eec429411b95e22de42d7876681eb2bd40fa8ae915da2bc406381bd06ee03d4128874f0576046c2e187390f762a4c0e684eb0a9503d65768ae51402031c0de837715ea07d45748af101ea2de42da85b702362b8c38b863f04d60e0a07acaf503ea2ba439c8af1152613ac5728aed0046031c0b781b31722129407a854102f2080431f826b03a3192c0b18788837b2bd40fa8ae915da008c57880c70cfa2b94500816f16f216bc2da85b70ece2b8c3a787170c7e09ac0e8416f95ca07d45748aed15e21ce45498a7b151a13ac0cc87370e9e08042d181b506a1008e063802307120dec1bb8ae715de0b3c57a82c904aa031c2f6825109e61ecc00182cd15e205bc57a825509822ba43908ae515e212fc54986db0af615fc3e487c111a6235c16f87090e1e1c543dc8ae515d2022457a8255037a191431c864704760d6c22581c312ae076c4aa87b4837b2b9457485690b46228c1378583089e) (ReplayFast.packedGroup 6 0x7322eac5d50e6911fe22c847e8f2704840918afe8f172b9432289fb0b1109ce104827301ee32223c4c5d70cea19ae2ba83cc8cbf07840e6446388c61e243cf446395e61e2478c866b08c61e4a316c7890f15185e3c487928be717cc32f42998f2a17cc14c43ab8f120eaa1c3c5f3070d087e10f86168a071e0428142838f020a0a144c78105110a063c0862c8427087c10940bd843e02f20e7c21f0f02073c1404253839e087c3c08252850f087c0e78286852f073c10f8781052e396a248c21f039e124213fc21f039e09fa0fbc21f039e07da139c21f039e09ca104c21f039e0822146c00b051918463c4861087db1e241f646158f12185228cc7890a3113f63c484fc8cc71e5433146618f2a198214dc5f305350a762f98eb9053921d63ca8ef090db1e54779422f845e2bba0acc1590b3921ae0c2818903851cce57981cb08de0a54200472f8e661cbc0e647d186560ec457f47c38f861f42433c5bd172216e242acae30176045a427ce3f068a3902426caed00620be2190c32115d1211e16482cf038521162d784188197032c57048278cde209c0e244639e563cb42318f0d1e29210e78f88231e41099e13380b904850cb60e7821f1a2609fa195c32b065a2bfa41cc7fd106f246c48147df8fbe2bc22b7c56f0aba0832198c3311c66385470f48358f123c643cd866b0c2a13f4412c3630c260e54412470b8e162e1c38448338fc61fa40e246bf8d7e2ba2418c7190b561c32416c7e713d120a64fc89ec904f2bcc52f873b8f4e1192005c21f19fa1cec00547959dce0bf4774421f95ca087c57447898f2a2b9a0e7c1cf15c11e063c08aee8be717cc3c48aec904b3e2c134473b842602f22d8c73b15dd15262ea85b10a9d065e57685610646065c2a4418384a20a7c2b4403f830606742e1402d807e00b40154823936226bc0e64495892a12244f34821831606344f246e18dc22bca07bcca1024a327a052c0f7014a071240fc5d50bb20712383caef0e0e2bb240ec19d0306170240cc1c5082e194418647cd95da241c3e64813955a24fc52c4811950a2a4c2f4480f95ca071413786390191202e05780d908691ec631c85888f570294051847c8ab7156c056847c8f0706543c146c795e62bb40e686c70f56067c2d0416195ea2a140b047a195da21cc4f985a08dd3122422b46b595d21c5c35a45a795d21c5c32184ba8b3f282c276c45b15e512964fe83f086b32b9c0258ae70926056c0c4820e82d715a40b585e684230a9c2dd41d1833a060c20c41a38e3a0fa209dc4cd099504d630e861b1601049e57682f50dd1023e57682f5039a1eac2d0407f8b3e1682035caed10ba1ec2013c4e509950096047807c8047116457f40098046031c252837b06ee1e141ac813b026a01fc5738ae909e6031c132823d030a00240128a6315dd009650d815b092a0994578825109da009420e87cb15e22ba454288010af62b8c37d807b15de169c2f3400995d200245318aee80132b940638265047a062c0f9836914022bb4164802715e213cc00487970f922a041788161042215ec2df80b1024e07440e64009818e099411e818b03e60da457884f302b613b4004839d00d62b8c20e87cb10010026276815b0ede031c132823d004e2b945008aed05922b944fa89ff15e213cc0638a850f22058400484cb099a2bbc39b81bd0726068c3d088d70afd043e08781430869202653e8008900f15ec10885bf024e0732400caf1150a1ffe2db857a80ff2ba4011807f14c62bba3cfcf190cd61e4c3cdc3671e5504ee06381350bda2b9a082c13b020a10d2398cf151e4d07b669281ed1a4d1c8e68984d48d1b2ba438c85a507d1146e57487690e2a131a1f4cae90bca2df42f3420998f208221c1c3e908490d66063802315e624fc09a835904a20a7c5748ae514c227ec268871f033616540ba81cd019207cc573823d04ca01fa1acc0c7026a17b45734351807a03b214fc68d15d1073e14f803d039d0c5669286ab1a4d0c0e78f89b11e4103461a9803d0b0101fe06384a50f0a0dec1bb8023026a01fc2798af1150a1c8c06380d10f2217b457340d185ea1e5c5788a85018e2b9c2f6879101a2063411e826b15c60d642b9885d10021eca068cae715de031c2f6879115ca2804574824b049e09445788a8502c213cc2a581bd05ea000c3cd80c90ac60b3c16482cd05d20bb43238645090a0d441b483ff08060d6c57980d9092a12a426681c30f3e0e0c1ce8ae280ff2bb416782c9059a2b9c0638af1150a201c279880900fe1f2450d88130f2d01fe5788a851032200424a80c709e62bc45428807101217b4125824f04a201fc5778a1515ca2ba42798af1150a00240b085b70a3615cc2bd873102ba20b44ff83030f3e1ffc270873f072602cc405843480ff031c5788a85100e17b4128880f092a13cc4048ae515d2092c127800915c60e4c135839d047a06140e1873f062a0cf42cc807f01be179c1e3871b0e2a013c0e3830301c2219c06888109033031c5788a85100e13cc3918211039a20640c6823d04d62b8c2db85730f1e1eca40cc4f315e22a14004836915de031c57289f513fe2ba457884f303461cc2409c0b1109120463dc8484862b2bc454283150af6057441d882d0605203e5728af313f61ffa405c0d9090920260de8aee8e632bc42bf87310e1d201e3c885ed15cd)))) (q (q (ReplayFast.packedGroup 6 0x1afc69e49bd818e0e241bb49a795ea269c25f437d87120df23fec8af1e2d1fde3fb87fd038926ee162840a8a0b141428149b9873202ec1bc437d873202ec1be41f781962b8c64580f703ed26de578841917521702296c1c50a5a173a4dac34b06e909ce065827293631db471b49ad8eaa36323fac7ef0fea07124d3cb630915269636086c30389267e5778907081519ee4f58ba113d10d6e347835a8b2f19ec2cb499d830e063c15e499b87220e141bc495d84ae36046ca44979c7e125c720454791823c020b5c54702d5095e4ae82568a072574281427992ba09e2315c95d0c55088e4ae8222839f25740e7425392ba094a14bc95d052d0ef61de899988c2115a4cbc2650479034e06980470055225644788948853056c214499595c6013407a4993928623c234fcd850a76150c34f495f928614d2451c00308dd110e57682f50a66158c2c0414182822294451819c8883110422181ca88b7116c4af82fd07fd26465788a8f0b6a25124c6cd250d66349a4c5caf10f76235420449899c7e21bc72048bb9dee3c02453c0c9117616322cfc8a7114a159a235c46b0b3e2bb24c3c5d116de1632323c64715d1261604580990b61260657485a30d9615a24bfc7df0ecd25f600281cc92f300ec2134971808a101a4b7c7cf14360c4a4b6c18d07c925ae04888c492d310bc15949678d921b2c0e2496589260c4a4b0c45b15e627ec572418395ca29c40c1404995c60e64024802b01c608924aecda30bba368205ec0bd1a26346a312cae914c215a230fcaf30c8a1ebc2b38bad08c9057e30f86250399040e081815f0389256e3e08575038925661c0838d070a2bfa4abc2a30b75255657287630f15254e3e582a710910c4e2728312929f174c2eb81c4928f2c0438d8a690bcd2516578857b1746170249ec9ed1706278a485c50f0316092247fcae914c61af41f448e584aa0f042ce438b87162bb2471ca8b0ad505ae0b581cc81bb1e8c06e85ce919b0984132870e8f971f2c578486d8f922bc23d8c8a108c918a679385188c4318a43108d771af235bc5a48d6084cf07d413347818ba6175c105474f95ca076401581c5007a1ec2331c74f15d119864728af28be717cc331429d853a198a141c29d0cc1095e12b8282817b02f469a466390da198a1c3c86d1e0d0a2e1c38e971d610a261448781051638a243ac2891c491db61448e22870f0e1c43a429b9d6a0a6a351c5f50d4517e65788a928bbb2b943b68ae881af035c2ee8ae288272bb457789070f461fb40ce8412802b005447f407980f217e23f5c0770fd5209e4138af28bab21e42d185d48c1b183448547e390fa238a128c251053e16323e1c7e30f85224e128829f0b110aae5a382aa8f1b1fbc3c646599126196233fc6c30b4619fa341c2d30d050c8e1918aec85ff139417f44d38e42134a32fc0831199125e432849710de197a433c86715dd202649188088b03160457649398d8218e4338859685f30be4576408186422b6404044ef843e13ba49ac2610ef2091a08bcae30122045a46fc6bb11bd200e4028803038924ce279892512362b8c06a837a88eb03543c2446d88ea11b457f493195e6297c0cd492f924a2b8a2b2ca630ac924b6542856492571b142af40cd819a1662204c40915e1242e483890b15d9249e3d78aec92433acc14d491583122436025802a92172b8401880f291ff1a3c108416182c22bd247ec5f501e5058643e8a630d7a058247ccaf110fa2a142bf48e790fa239a478c63d0b2d23be57a850b091523ae550858394de160a473c20b11c5239620084070c8e116c2c448e394c61af444a43c3919a0712075c0f3164e03aa1e0c3c10786070a168cae905a215a20c1cae90eda191416881829123224457944c995262a1426483b515e9237e2d1845e91a30e641c048cf83de07ac57f48cd80ee01cc35c8818919717d42c448c98bea161208ccae3022e2c6408c48c78be619821a1ce171c3d0cfe19f834315fd2316571811716360f1a1dfc93714360efa461ce9b118321d47578386889b34942268d26917f2b8c02683a6917b1de43af45559a4a349c18a85548d9f1b3c36681c4917705cc0e648b9803e00742258ae088e73a24239829a868738fc1a18e408bf3121c3d385ce867f390471f833f0a722bb219bce3f16b6390219ac335066e2bfa14cc5f9053122d62f185e1082d0bc63e482f09167049457047218e422ba20a9c43102a61082448c64513f611923f5c2ad0a810b465c3849a82630b443f58aec82571cfc095813108dd153e6b085431ad63602139cae118f209ca031c41d00c61092297cae90e2e0fa20a2c55b02ca0512296c88d1122071222fc8910b6a153a12ec52d0a5d0486090812304ba0aca011c45f004514ee6c3853b1ac235aa122c245164e08f205fc1c3017e00aa397cd770e5e35e2458c46115d9191e3238ae4915f21b478248ad89121072455c489084922a62f185e10389044e0888b250225226619e857a8bef2bcc2fb8566912f246c2bd4895950a2962445c7790e11010e021811491131b145318a5890ef21dc573488594c615a2209caef120e104a0ebc7c50b9d075657381d51632075a441ca0113dd11e648d84788f8f1f143e3842689ef13dc5744877808209c410744f78d8a13da3cfc225006604423cace2b1c92392c29c8e170a1106762d083b9033a) (q (ReplayFast.packedGroup 6 0x218e71585390a2d2186430886295ef0e241bf4aeb870a0e4c1bd4adf870a1cfa56ec1ff03fa095442385ba8b63095c2a7cd550a9d03162d880c485ab16dc2bf421185aa08422d5c55708cd09f62d5871284d309f41344adb8afe2e5420c4a73956a176c5394ad9867a046256bc72114c627ca56ac25f12152b4e34182be95a329c45154acf84f20a22515c5a51455119e233819d08150a6e74d829a91a302ec4684acd90ea38da565ce9d05352b260fd807a8ee323643b84ac796f21c4a562c6b706de131a533c4f514cd2b0e0fc82e0958307ec1704abf8d6e0dbc376428582e20aea126c24d0509280e74f8e9b1242280a55ec54f04ad057e650815f193d2aee5ca85a8957316942d785c687532d9426040a1874602841d44ab79282183a559c20909a92ac671b8a079c9a26124c4c2bd05bd180e7818f151e5a13f41f6824d0c060a12298c2550a611cbe571815f06de15cc21a46598ff2196231bc9430d9a18dc32585968a13294450389890a121cbc2824a9f85360a72501c8c108c5180e1ca83ab1e4e3ca41b38ef70c0527de7458e9e933f1ecc055858091cb13c40f14813951a15aa36dca8d0db51fb6483899f0b8b2dcc2e2462b91b2170a16cca85102508461a38210818b073415d85c68093031416c80488027005c00988e486b707f4009835a81bb1fb404180dc8adb2534360856c851318ac144422384460a22140c62b05010d8e111828084fb0d8c13e424d86c60932329c9f70ca527f64fb8e76930b27dc73a40bd817a280a13ccd9b04f124be69889fc827f04fc5774887920e13cc489837b15c202ec49746958d7e1a52307c87b0c1d1fae04f898480f301d403c47e980e21faa00ac011002909662ee82588a93221c2a445cb8b962bca351c6470d451e263f48788828f191c0a341038152040a54dc41714d520de483883684c72b8c3c9826315fd2686438859280872b8c08f80428ca326840f3444b8ca2222a002cca1193e00142254a99922e2c02445c5b711152a5e1598224952b07e40fd884695231de42ad45418b6a15021bec2c307120df45ae89b895172ad43fd89e2950f1adc3af4a839b02140253ece7d1d0929e639481cc94ef2bcc4fc87af08c929d648d8796893f1f2424f4a73923e292a536c50b03fa1e1c15e853694d71fd451b81c494d3105427a49cd89fa0eac4e64a079c96281a4e4c8af139124ae17e83b51255299e2a18d8094cb053445b45218a42072a2a8c3630aa1293e6508c9f149e112a495caf5155e24aa4a3c94715d10016002815e94bf2bd40fa850b134d0e1e1c38f168473013c11c48699c7e21a47204a0f9c7e39044c48a0e8f2b213c28b4337940e0cdc3ca4a5d9c66294252dcca1026e327a097c12f0255295e6cc827888833c7c2208f2094ab34bc4fe4a5393ce2ebc4f145498b461522528ce49140d293e0f0815e8a931aec2a449ed93d22e144f644ab8fce12aa51cc4151aad1f6e20a84f88aa31f6c1d583958aa20e52281c8af1ec2140a414ce711e023a1446142579b2a095a281cf171e5613f441244918922140a3cec665115e1e7430b44ab926e12ac50d8b85105112ae50d84aa91070aec0b781cd05ea2e543d485c8827704ec39b4683808e02dc34148198fce1e2440c464d8cee220a31ac7af13f228e2131c263044915b631a864d0b2d126631f876306e616342b08171134a131a183c499060d09de13b856c949b18fc2634a4b920e1fc44814a4394de29a4580467f838a16ce2d9867e947b0ac4433488992922abc54088889473190c4b945178a12145a51bc7a303ad28c62c480a505a104fe57485a5027e0fa2517c7a3145b1ae435d81c4945723644334a2995da0e2417b4a278f5a25ca089c11315c524ae57a8a631255127e23b849e83a72ba453881d2944b35dc38e8d789447191c0644a218c8e174250fc6470b11220e3f388828b73149c2dc497f95e224944bf4a1390de0bea422c7bf081912763d7849c8b532bc446c8844861716a41854a1184c209124f7cae914e21914168445d88ba0712307c7a70c1d18a633288af0c5127361f68551139924a64fc87e713dd15ae494856a8c533c5c7808f2b1e2a18a441246598f4e196226ec1df039904ee26e813a84a7094c28b45b18e321c5c2d849c193822bc2507c865039927063e489c094172bd426684db0bd1218e38c87170b26218c0e649cd86c60e543ed49c195e224942db8a8f1289184e30983949177130c316c4cd099e2bfa231c9cd070e118c31688ba906b2734231432d939a20d2065c9c101960cb24e4c9cd0c59185e4e686168a2f272428b46539392194a1d6c9c90759094e06589c104a50a1e06589c1050d124606589c1092108260658208882b270420a428d93820a32005c9c1001635246af4363939a0d8a1cac9cd0729281e4e48e5e940727046a349fd938235124fbc9c91cc1127e492857510910c1e24f830706a527ce57a85e9168a13021bfc37716560dfa4f8c39901aa0dd21b7c71706dd0a5e2ac8374839f27044e480cb039e145c4ec8296904b273430a88248b97191c2e58baf0bed09fe4e080cb19fa09fa280c50104ad19ee4fd867a93d727e449f89e493b71de435b86a0877b0ae41de49d9866e38aa4e6cf730bf23dd24e4caef1caa2bc44408e568a7735c429d498f82ba17e44c7842082db05d40b649c19a76) (ReplayFast.packedGroup 6 0x119c0cc87a3101d151e74d854700ad18ee5768af30f5e28045748a710c8a274c23241d183a22bc230fc1dd0c760af402588cb005500565708a4906960b5c4de89d315e216dc52482d70cee187c43d834b0a6e13cc5768a01072e0e4443f8ae90ec6015400a8a0b0c822bc42db8ae90d6e292457682d70a6e13cc3b180d7129e1e1449c8639071e131c0648ac50dee1ea440e89dd00fd1b4e16b801515862b0406081c3030e2c6a320c77905ae1234582818b087e031c3a7847f0046095439b8ad48c3f187c5708af314920b5c33b89fb06960df41c4853706ee13cc06b89d315e62ba43228a710ec61654232819b1142229c0e9849b0e861b4a30fcaf315d2191453889fb15da1ebc4e984648b17229c2ca45699116053c583456595e6282430f454d88762dec21a44e395ea1b44496445d82b622aa21fc18b0a1e115a21cc1e90395103621f843915fd0fae46982bb0ac62c3a1eecaf50d8a15921dcc5270afd0a1657687f3062d0156574805515e205820e8c07f07720c8c0e8845c829713cc1cc8144827b04f40a5801280ab0b5c574822f00aa0bf41dd8af314e2224202ac50700a9075e2f088de833b075c3e589648277131c2c680c905090156246854d00aa2d3c0c5845680af3c341b3873080ab2bc402a8aed1402241c43c8ae9045e1fc43e680570c7e171202bcae90ec6241c43c86de80ab15342468055169e062c22b40558cee2bb45008ae115e204ec570854d15e2000402a8057033a1e645718aed15d208bc1ee83231226031c3c243dd891a269433f894d029e062c4b2888b08ae0fac264419d95c2015c3cc8ae300022bb45788ae9045e067431c867f0646244c0638784833b015c02a800115da15345788ae90ec6123406485890b1a15844d284c702e20aec48e856909c607142cb819d12ca07d45528ab1111106760ae8001038a2ba44d280570f322b8c02a848d05e61b5c211413b8b162b8c576854d15e22ba43b1822f091a1904323863f0c7204ec1a5899d0b66115c3fa83dd0f8e1edc35b877913a6031c4ed894f02fa1d6457885b70576102420684f3131e155c38986dd033104ee57486410c7218fc2a68af1045e12343cc853709e6067429b8397072204ea0cec7eb0fd2275c063887b02fa1e14204838f11b206723f5caed15e208bc35b87790b6e1fa443d87ef146e173c58487cb15260f84408458b95da2ba43b1822f0f3226e41a5838f0fd618fc2e28563090a03842c547eb86962ba43b180c90dbd17160cc82bb0b891b7e57486b7158a131c04f87eb0dbe06623e3c34b05fe2a6c0ec82bd03f204e23dbcaed15e20d2c3d081d906b60af23d0c6b70b661fd433f8a6b0b9e1f2c3e384231526057444543e187c2109a320caed15e22ba43b1822f019216242b086410696267458e87ef0f4205f44e389d303e21adc3bc8ac51026031c26388d5081213cc48c8557163d1e8657485cf0f6e2b12320caed15d21d8c0648af1045e19044eb89c713a607c45768ae90d6e1de456280c71026131c3c2838f0b421e844d0464195d21d8c2a6858d0192190456b86bf0d8a0b7a56bcae90a9a2bc43b184c702e2031c5748ad715da12343c2838f033221f44f983eb0316115a320caed15d21d8c2c4856101922bc411786b7158a131c58b8af10b6e14dc279848d0b2e0bcc0ae86f7128a1f2c21183dd0c812c5e3f482ad0fde2c5a58fc7a10b252c761a585b30cfe077415e80c11637012c3a7413b818e062c13281f508fe04ec4854b178f6e173a33fc2ad0cfd1fa64a786b70b6e031c3f48785038a0e3c1914aa589820fac0c58456923b015c29b84f30f322b8c02a854d15e22ba43b1848d0e42298c56b85e915262b143bc85b70e1217040ae87bf08461b5e1ee86418316115a2a6caf115d21d8c1178af313f629c432285670cee190406482bb0a9a0b2c35b454d845e2bcc4fd8ae90c8a29c4232854d15c20df457189431282274c4a789da85972bc443c858d035a2ba4538871f0976229c0d8817b032a102448e82cb058a2a942c1454d8a9a2bc443c8af3045e27ec574864514e211945768907045e1b5c585454d95c22bb4579822f13f62ba43228a7108ca15345748af314e227ec117864508ca274c579822f13f62ba43228a7108ca250c4a0894f13b51536571879913720d2c1c7854d0b462c2a34acb170d292c663af8b178bae121a0c3c18f030d014657683270fca217c03f403b807601440ea407f80fe2bb258ac6a90a4d2c4e3918cfc962305444554b0f889e12121dfcab5077d1e6616b8798961b02cc40585908d632bb4358820296170c8c2434b098afe2bb4578814502ca035c15d87850ac61e3c1c7858a960f2bb43c482ac8adf15bc0e243bf8ff60efa582c04f009a11f2214c4e508511c8e2778723125d2a5e31d846484631de4118403995c600e454b496b95c604744b548e582a210c4210429787320a5a320caf3012a027c32088a70acd061e0c381c28d6301341cc885f064d0366358844f01b2038429388e4956321f45784a679a9635545338ae8949314345578af4822f2b8c08e81168897360413c42f3951e112a176c2ed05e60dda13bc76d156108e613b8238948b2abc47341f795c231e40fb4553949229142a94b039c9a194a501ce8514052bf631684c095f714142a18ae895f314e470b4927924e1612415c7af1055))) (q (q (ReplayFast.packedGroup 6 0x72c2378b108ea722641e347499d3a230223cc47915e11d164428ae8842f056c1388216811b013c424407d811a01f23a1c7790e151cde29389ba8e631c7c0b681cc8dbf2ba453889810cdd1b4e5d989e48d9f2bb43f2844284332bcc4028803090e2a5a0e9c1d310e20862358c86b12191a566aa8d710d3d19ee48d87fb0f92212233ac1f30cf507a60f48ae68717244c1c545319d0a248474d88af11823c5c7808f2b00ae146429846719e5613f4298464d93f6279231dcae3073203544ca4627867a15fa303c8330c1d15a60e1867301a514de70a88628a631854412861314920932271c2fd076a29da1c7c38f15c1123657485a313dd10e61e288ac85ab2bc448f82d483db34946938ae703da10e2235c33d0c0e04421ffc15d0f96107203cc7f500f207120bccaf102ca05e200ac2d70029050e0a18af286471dcc00341d38b2621cc10c40e595da2824493402b88de0a94213401580562bd45748a63002a03942718af08343082c32641998fca20da072c02b15622bd2062c5070f3102de17f84e507b617aa015c02b15d21ada02ac2ad153500ae0158ae0809725c41ff402b80962b8c026802b03420eec24685070cee0e6405d8ae90ec622fc0c5845708d6190407a833d03420eec283848d08ae118433b846b15da241c3b187f1079e2b8c0928af1120e21e40cc85c516e61ea4062404b8056141c0d083bb091a062c0e98af080572b84283818b009600540158ae913b5012e571804d0f3226e41cc80bb068e22fc07280e7016e09ac298402b834212341dd85070316115c2308aed15e219dc02a821108d62ba43b185d700562c743d187ef0696035c5bd80150c82012c2798557079e1712025caed0fde07c43b18af10e62271c0be8813064500ae02a81a10776084400a85070cee2ba43b180d71336174c2eb8af1091a062c22b846115da11ac23f85370f0a0e5c1c788e71416008c39b825f12160954025874f00561fbc3d188c889ef3c0402b43fd95da1f9c1fe44a383260dba165ca9315e102de05b802a83a721e422b8a731161068657989fb15e62ba40d08af50d8a1d8c27b8a710c8a005449f87b10abd068633b8af313f62ba42b486b715e62ba453886450ec61c7c0e980c90c8207343d6856715d229c438f88a703420b2a0e9cae90ec62bcc0e98ae10b46128c571837d0a0e0e640638aed0f5e155c585456995e627ec5748763052d128e574876315e629c432285691302128c33a867113f6209a251cae915e61d8c2b484f70b4a19144fd8af3127e24c425188a68c3f1de454345f58bb6276a2b4cae10ad22ba457885b3002a2ba43b18af30cee27ec14b87790d6e2c622b4caf50a0e2bc41a58879137a2bc457a8507069621ec43f86d915e62ba453886450ec6005402a8aed0f5e282423282fd0da61a5425f86b7152615a22e7c389057a23422d4c27504f50c9e1528329064d15960ba8ac70ea5156606083768a47168c0e9449b8ec619142c6431984be0c6224cc6d901910fae45383d18b4a2afa1e7c76515d90dd62b0858086cb1dcc2934323833a102214bcaf315d227bc3228a710b4a128c0cd88a684c732843138c9e802b00545578af484bb1d145764015956a00520cec8d707d5045631c867e814b12645744015955e0054571839905ae292405283bb079e0f445798559052e0de44ce82bd13f6034c12e8ae0814b2b8400a819d15c60df416b8a49137202ec4cd80a513ba26fc57881150ec62ba208ac11515da0b5c57183990176155c246899d069619dc3d786b10c3e0c8c3e58079038a1b3c2a08ae8822b2bcc08a425d8bea2b8c579837d071e2bb43d78364822b0b5c33b8ae307322ba405d899d009a1adc08a826104ba089415e80e501a502965248aed05ae2b8c1cc80bb0aae27744df867715e21d243a8873d04c62bb405d899d06960b5c24687af0d62187c2c287cb00f202940e9426395e6045624682d7133a115c22c838d15da2b8c1cc80bb0aae0d2c0268ae90c820dd446c85a5027e1c8408a86970b5e1c6438985c7131e0494216822504ea098a08acae30176139408a85eb01ca07e406982bc88232bc454785a886eb2bb417a85a10e4e10420cec2d7002a2b8c524839901aa0dd200acaaf0029052e57882bb108a073200ac3c50029050e5388564802b2b8416b8a49002a12340a184610316115a0a1cae90ec600541be8af10cee2bcc4fd864513a616245748af314e2128c232819b0f4e229c2d6871f0b4a1d0c3a889a50936028c0a18522802b2b84574876305ae292431d8af115da280400a867713ba2a8c4e98aab02961b7c1a3899d033a2c740ec8561057a16240fc85ce8dbf292400a863b13ba2a8c4e98aab029627cc26682d70a6e0e5c1c882d7031611fc06381f504ca1b5a2e7c647027106763d1819d0b9d1b5e39b82488c832ba431f858d02e2131a0a5cae905ae2bb45008677029626745788349068e1d8c5768731163a07642b081c30f6e16220a5cae90d6e2bc42db87790b661d8c16b848d15da280433b80550a6e13cc1c883970422282c0a58ae90d6e1de457885b30ec6035c2eb8785071e190439087070dbe1b5a320caf10b6e2bb42f48811056a1f7c4a2819302ca08640c0414b831619040a58457010601d43d1881107b61e823dbc64706b51cc657687a30f82173a36fc0890dbb18fc56246d795da) (ReplayFast.packedGroup 6 0x217e65088b3193d0f7657a887d07b906a645781a88c3b1a5452b43f78c3a171a1f7c3ef07ee28a2089c38f0f0902365718729011a044a1b2c7110ef60d9241bc59308161b6a21bc4371d21201657887c9112d18c6152842f106d18be317863113b238da3e9cd4b0d291f1e13984d4802f003c00b82548efb0b6c16e82548e6b1f9c0b74729809a0e6408946ed873229b212bcd8d1216095a365c90b04f1102e3bd859281db2bbc205838b01d91b261c68ade8d572bbc43c840a8d4b246c3e0857a8ce335bc6c24659890e1932312ce2b0a72297226ec7730ebd086e557821a86ab263426e421b84360d522f2c4d5025d15160638ae0863b056c02784a5063a294a107c20f15cd02c60588852832716dc48f81928a1f1de42db8164841f124c107450993122bd2280c6ab15c9129602787cf041d10f6544877d143215aa1d7c3af15e910de3e38e9286ab11dc43240c39402030a1a8c4610dd1082e4a8820b06aa1cd219dc5f9150a17aa124c0cb1a9613e4139872314ce2ba42808a2484630c3c58a420d900a0832113cae90ec6148a090c121086e10f43c941e390be0cec57641718fee246c424416982d205c437641b5849e09220d8ce3314a2142472041af844e078a0d4cf170cce19c20d2c849035221420bdcae3124a08c20bbc5f91502269a0a6caf115da053435f86c50d961b240bd8ae10fea05dc0d281af0ac219644b341af912617b457341a58a1e14544f5417b84de1964578414d95da1f9c0a64177818e2b820a6caed14c22b8406381a507162444487814d15da0694530892d094a1ebc49f82ef0f5e19144b981ab033e06bc0bb86450b4a17920bbc1cd13561f4c278414d8b021c9c0da8a61125a2b8425287af0c8a24fc4b981b102ea05340ba803d018e24fc496864502ee1ca40bd81cd032a1a941a8852304dd0d4644786870c49053658089a3039a16940a68866836b00f432284b90d0e17920d7c1ab033e06c40ba8a7909e10696530892d15da2b8406384a50f5e191449f89730e8e249c03f819f034a05d40e685a514c906963d78a610c8a24fc4b9892d035e0c8457081b506a206942a2435189720d420daca61036a1ebc322893f12e6067c49681af0b4a07344d581ab16021ebc5308645127e25cc0cf87d30399129649f8aa714b229fa0dac1f1036a12920d7c1ab116e1bb40d781a5060924b643e8af081cb1584072492990fa2bba3a1c74314221c2a48ec36f05762ae40e64577929615da061c7f1117900460618031002122f633b8ab50da5137618a84dd03d91b4636888bc83e719dc0f9899715cd244e50d847713d1242e0fa854f95d2352c2a7452d838a1f0429648ed8d7e1b1416f43af927e0eba474ca710e3623b44d481e691c32bc43dd894491bf2b6c57848cb95ca2bcc32289fb01e609bc2c548c995e20aec3dd88790f4122d634b82f4875f29841d748b1890e24a2084cae9090e24a408488ad942a28742c948ab927218e437b84c691470b3421f48998e4228cc2f445bd95ea09541d440f395e619144fd819a81db16f419080ec81e32b8407880f3007a224a0a9c4e5076a054a447c9fb04a1222e2ae85710419207600a8ae48cbb068c42746179ce23a2c32e88c70cca207430b488995c609842db847c90cb252450d89e28a13294428488651c7d22162ee837290db2bc42d788d9150a21f455d88f88e6f1fe455b43a995ea0ea4245470982ba056c38446d995ca1b642c446b1955e082c3ea40958132025407b815f15c51ab605e821319f908ce570803d046518ce39b8aee833b067457240b7816e2bd206cc6ad01b1173e16185ce814b029457241a1955e068214bc29715c917162e28aee8ad30e64279886d069d01de03b8632802300443584187830e15a2320c64115c90f3e1e78ae490e72ebc5854871958a2ba216cc88f05b118d65388634893f01c424f456582ce15920ccc879033104f6007813c846308c4571454190fe1502409ca2b15dd1d465688aee8aef21ec51b455f90fa2222009c00f002505661e581f902b10ebe57a85771756157a160c3af15e90a3e160828e80fb02d403e4711958e1c42235c26108d515362a68ae28bcf1dfc4094211879208422d9c87f0b650d6e007835a81bb01d406e439f871e0e7a0f4c1e91d21068e010801d03d9043e27182fe8217042c087873d0ea2179a02fc32114c61af40d1405980b2017c20e47ed95e63be44e444eb8fda2bba260c6bf0e4228d426042cb859613aa431c6bf0596290425f47ff95e22a3c3ff484581921cc241bc4271672108a397c53d0e911ace10d81c50fea253c1e6421d8d6612120f4c21d1d2504be63c8ae119122b8c20a80cb1a4a349c18a81e9000904ae38b872e825304ac097812908dd13465728ae90c8a1af42ee84d101920dba3cfcae3073201343cf46338c9618ca24fca1b093d1fce4a487f29067286c45a8a8a8da71b4c4f3425b95e22a3c2d7894484b31ecc0518580810f0964043825a8af31b145308578851f0a9c147482785fa24fc26b8af2904b0a944b247d58cee1f5240ecf2b1e2e22bc4908a7d1d41148e2918ae88fe72ab450d87fb127913b650684ec8fd71c8453089f28fd325e420e47c791c223a458047b785962a1425f47b18b460fa2015c02b03950a4614889568f4f2bcc0e58295063d1e86578891b08111e6645184508ecb)) (q (ReplayFast.packedGroup 6 0x105e4d384bf15e60bf44fd8aef0bba0a5a10dca470e6101ee5748a630bba200435e854b0f22262c3e587990399017e272807b0126085c02f408d8a160b340468af314362a5416480c10262086c57243c78e422984245436195d21cdc4d281c50c7a131a10dc1f30959023616182c901820b3c15e8847152a0e24577808d15ce2bc428585ed04ca1f24499817705e2013c4a289c1067a0f1c06f8598811b211c16782c305920e2420b808d082e01d4166884703b601cc10d82cf057a2a541b084e5134d02365788a1b0262030415e87c9025e2b8c049808d0a160dea20bc2cd15ca211c16782bd1436076c54a8131082e194c49e468b9236201a046c91b011a2b9a329c515155e13944d3462f8c821c7c17cc1cd0d32289a01bc03705f108762b1821c8c5723040f48e9a8c3b33f4104460b99fa0c722d6caf10b5a18aa303ca090e7103960728aec8937126c5724601945a1c322fdcaf1124a25122fac86106dd16863d789070b411126469852708921a9c2cd4405880a2d3c20045f19ad6112a041c5f909ca020a2f2c60703890826104892f1a262aca2e3caf315ca25544488561090d16ee14689868b5f002c26a86210c3915e600584d50c4219c44c445779c9e26122a7ce4f13f9150672786528a5b39344fe44f990ea18ba27ac8751c7113be3b6862e817b02f46ac44d5817a356a005c0bd0015032e06584f4863b032c27c42798196355a139c27309dd082610484ee83830c7457341b98d9a22aa085ca0904f10416082810a836f06e40db81c115da0d4c3f2807e86a30ecc1a8449f8fee14b2160c2c115dd10f62e38af087430b0c1d04415911a1a92163c72915c5064e0c98af0843f027c464421584d62222008c2c70021020e2bc8af480ef020c03b40eb81d62b820f5c5af0b750556555843c827b1fbc2bb412f80e6127a038c1850279008635d8540803f151410f8ab519fa344c00f827309a9007e67e8213017a01c400f8d611a26346c49780210a9e2b3a038c12f043e29243ad874115ce33f41098d131a3625c470b8071017a002c6a58d590c42105457a8af112f22b945008d251a4e0c540f781eb042a0d2c1a482bd04fe05543c5858915e6191c009834710d5085657a81f507120dec575839d042a0ed457e421595ea07d45728af312aa191440b82df07520bf410a441584e6295426a8695082a2602097cc8904122c4c6898cfd09aa084c05e8d5b0d3e2b946a58695159e04bc53344459a4a233c693421f98f209cc10f80bd19fa1c8c34f85e5088a1ada2f2cae3191603dc065896714ce2b3a222c27319fa344c26a821f017a1c8c34f8ae50bca09cc10f80bd19fa1c8c34f807112e2385c2228273043e02f467e87231ab6352c34a4445959e09cc67e872315ca1d8c57a89db140217d433b85f10c0217ec2fe837d15e21f9c57785bb088917962f2896714ce2b3a222cae514ce190420a898d064909fe2b1881b102e171213cc6450d321ebc5388972844719dc50086d284170b342838ad280e301c4573820b05fa24fc57984610912228a105c20b04e6265a105caef155e1f8c578407195ca1ab41398b130d3e09e41118aaf12e2385c5008677088a1d8c3628d1318f2267c07b827f19161a2c3c089510ebe182c35987810d8a01c4295820b15e11a2e557868a933f344c2f28cfc84f3259c1448a6704f11b4655787810da1088e35682731626356c34f8d8d0446295c6a586948bcb09cc2f249878c42261a4cbcd8d043e02f467e87230d3e356c1118a571a961a5230ec2231a961872459c8b31b1a1a7c6ad822314ae352c34a498994ae088a4c0c9810511261e30e82229303299c13c497192e202f4139821e92e3002c6a58d590c420a044b8869492f300c40c482cf01a525c61398b1292df082410f49679ab6355c29d4965955e24fc29a46719ac2150c3384957956a17d24a6c29505f51a7e0058d5b0c4100866ad8d6f0d3d007e6b0800b0c4618842a18d4d1ab1006e00f8021003617e4547802a92970b0c16b80c315d9252643e8af0850f0a1c57d45378a6e2bb23f6ce2b1c660cda239cef90cae231c23987ec86e30dc4578408d95c609c4046493b930e2b92498c3531602285c429492d87120b341bc48078162201a3a9c22509e61d4a493c7d515d9242e16682be800f1da400347c395c6253c548449d92de2b9a160ca71093905d657a887d150a0b020b3c16702ea1c4a307c03d0b11171e2db891f0af5137635b876109b905fe49d860f02fe1f0a058c0b1109116ee2d2871911b2171a1f0c3e10b75217657485a513dd1a7635b87790d390cde19b8a508dab2bb442e899e88ab2b8436a845505ba0b6c28885dd15d22bc43a080c7047e09540b046d58daa2b944f7430795562a8c18346d5924e2bd44df89cb13be277428886d515d216942d182cd15da190417a890b15e11b5657485a50b46249c57a8a71059a2bb43d789d3137e272c4ef89dd0a221b544b9858d114e05cc42b890b15e1249e57482cd137e0534572490b859a2bb43d785a10b020b5c16e8ab70f66096405581c50e6a077415e8886891f25045748487134a089a1d0c38911a109ee1d0848f04f50aa611782a8916f0a9c4b244ad926e12b2459c0bd04e6087a44bc2cd0a0e115a36ccae500ea01c450485610db1223e2ee87630485219630a85190c26144e126851304d1) (ReplayFast.packedGroup 6 0x14ae57180f71916182a25ace1f0c491296488858286730ce42504109862a263408440b58a5a02d42a741a989f20a841d681a8891f19dc4ff8aa30da50cb6196850d106902263b18089013e1b72235c4f905420f221ecce2b0c5614e412942a19c562b34150438387b20e0a22fc9c513aa212222ac505066f3884719833687930eb423943b38a2e0d860428089141d0d3604c809f141d0cbe5048607069a10cc1d9845c8543281c57c865c82eb19bc0ba423b81462bc411acaf50d8a0cba085ca710ec61914113871f021508ce4a48a8502f107b62d08aec821325f40f640f98a86358451c8d6b1506352c3ed40ab875e11ac07c40a395ca19dc4aa89fb0ec619140648af106c208ec5788ae115ca08d4055867712aa028c571823315de2b943b180c713f619dc32286bf14e21ebc39b83c9090e17942e383c30c0e07744c983c5086612d4105848902ba1eec0cf8203084a19f4488890f0bf212cc1bd83770542115444e810886c3028c1b08aee87931afc113423b95e208ec572867713f61d8c4aa80a30c8a03241b08aee84772bc4055823304762bba1b0c5b716e21914352848f079108ee57286bf044e12ac572864514e2138c3d7867712aa028c35f8487047617942e386070f9e20ec42089930866057421285f9128a1bd41b0423595ca19dc4aa80a301561afc55a89570ff608cc578845f11621c8c3aa899302ba08d40c584a488bf1afc2f0852b08bd0d863b1822706c11d7e26a87d30d9518762b28634845739f41158e711d121874501427d8e3209f23adcf610f391d560e284870f4a127a39ccaab11c502ae0558aef16e22b9433b87630f16028c32289fb01922bc42d986a50b6e121c1e4c763079221c2363c389057a009428446ab9a262aca1e4c1b911c102ae055823395ca1d8c32289fb0cee032411942398ec61b0c2d186e2846716240518239046500961e483cb0049042e357810a8b63241c355416d9a9616c2057c2f50b9102ae57889f915c22bbc53887af02da0d241a58751015602bc5788aef14e227e44b18ae50ec619dc34c84f081572b943b186770c8a181c34c80c70b1a1b64453817311aa06542e28323081201e427981dd0aae19cc05544f18db2121c25dc5a30646235455f416d815e0ed45788aef14e21adc4fc8ae10f6e13c457287630cee191430382270d1a1a64063816d13de12ec398813b0db2065410f85e511e21bd446f8945113a13cc294877489e302bc577896315ca1d8c36c848e8647168c43f8866815f2bbc3d78a710d6e2b9433b82270b8d02b655a88a9033102ae4fc87e705ea27b450a8a1d1076210420488d311ae0aec05680af015620ac48884f10b261d84191458794e21ebc2c3890710f209743b886c68d4b1cdc352458b876a26742acc48908c2225a012c0250ab103ce5798ae50cee27ec32280f30b151ca612d82f48c9f11b425043a795c60e6409283a6875f2a3c327432f955e0eba088c5930e21033e0ee87b4806f2bb4161832f006d00a657183990f6a033c01481108e4727e424389e48e3b23940154437886e111a366ca6105b116a6270839d0b5107063fd8ab50cee0702198cacd06611aee4ae8a248d671c8432384048d5b399c503465d9c3e08aa0d8ce1715da38cc0d88a510cba1f6a352c5750cfd1a7e01282be8d3302bc05584848a8f3a142a344378d5210da345c7370cfd13d62d9805486ff19cc1bf422b89ea08aa30bce690c2d19ee50a89f513cd194e3bd8773148518f657486b70e3a131a203caf30782101a315c31d0a0a385c57685170cba073a30ecaf11cfa14fc7428e9f1d362a7a2bbc62b1e010cc650383310aed06a674486571d3e231c49081a88b2b138426d8afe8a83286c33d44fb8a8a22fa25acae50ec6032439841b589f606d2245cae915da280434682ef039a0dbc31f84c70bba1d8c2f6413990be073a007c00f0d2604e2169caf108f60354403423d84c21de411e418f85a6063c1a8447b8d162bc2238ce711ce6145c73489071c2d107e20f8b650845105e05c87d6864f124c0268399064d0f4e1668af6878f03dc30e844b1ad633f413c43299ec212d47af4273960602d42a04037871200da115ca070aee02d64ec8e3280872b8c1cc804281271934579408795c6024c02682b3016a0f4a040c0110385014e5768329129900d601a8053010e020210dc5dd0ec608fa0f9c1310586249a0cdc273125e344c3e340d589e611c45ae837881832bc42db85fa811b0354135823c80f7142c0124027804e2ba202fcae90d6e152c23d402792ba150a012cae5004a0b2406082cf057a0b3454a8131071207cc03d8aaf12ca2bcc57783b51292009c57487210ec61b14046875f033601ec16782bd15d22a544238aef00be2b9a0cdcae304561e041bd89e309e612743e58800811b2ba401286c5108e0b3c15e808d06420fa4379408d95922b8c3bc407b95d20b3c15e82c901820b3401284e5152a12fc17e89a715e614d40f989fb09161c84079872115e619142ca87630eaa2112012c4e50592030416782bd152a142c57385ed12da2b9420b8ae715ca0b24060850b152a17b42ee8ae912da139416782bd059a04c40cd8ae715ca2ba416480c10a162a542f6808d059e0af41c48af112661394423802515de0ed44a4805f15c601ea0cdcaf3053e0f1c4fd893f0192066c4f2821b0b29))))) (q (q (q (ReplayFast.packedGroup 6 0x43c06a893305920af412a835b07f217aa0bacae312f2003c572896515de39f4578875d004233f41098c8b041213543388d610016150c311851518f20f1c144823b1cce03dc4fd87630c8a19dc064849b15462aac06b8ab51d4e3d847158f3309f20a841d686571d123a7c490829d08c6230474d8e851ce20cdc08789171a9621c424888e9089903b657686d90fce1ebc0e284870c6e136415d8127064a0bd433e893308d2220425c80ec82e31bdc4704149924a250c31b81cd0f5a1eec4b9819f01462e7c425412f98f20922087cae50ec6031c4fd86450cee03245788235021e2bc4098810a821f0afc0ee847702171adc43884c70f7617d442840d7888e1a9c21b403b95da385425a400f95e2003c2838234801f003c57883c50469003e085800f15c6035c5788ae50ec6191436c8aef14e216cc00a892500761abc3e486070bca24e411d897b069d00ee57885b315ca1d8c32286d90076122457885b314e22b943b186450db2043c0978433090e181a097caf115ca1ebc2d98a710ec6191436c8a09090e119201dcaf50cde00ea085caf1046a2bbc40e800f15c62bc408581490d8204bc345414995de042c57289fb0c8a1d8c53889370cee0c62085caed059a2b944fd86450ec62bc40078ae315de207449285b314e20e2406b84890cee0c4c17f860f0f96042c0a486bf0d8214942d6847701e6271c11d884882932bbc5388ae50c8a2bb416689fb01ae122417f83890ec619dc307810b015e051a085caed08c20f9c17b40af8f5a26bc2b340a3924a2142041c4f3123626d42d5400f801e08d4578403b95e221f43228a7101060cba007cae50076282457787af0c8a29c400782fd07761192007c03b15de2bc4007817f0215003e0518ae50c8a1d8c01d86d914122bbc3d78a7101ae2bc4244810f029219dc0648589007a02bc4408349068e26743a881870dd2208c00783df0b95042e57286450ec61b644d28a09021502be5728a090ec61914064848906261f2c538810f0f5e2bc4476871f0c8204ec0a38823015d05263228a710912043c272815b14121ebc09886e505ba0b6c177852502920af43a8800f10460e0c2fb41498c8a29c427282e10dbe0cba051c03b15de2b9400a864514e202ec5788389059a01140a48af101461f2450d834e8293138c57880bb15de2b9400a8389059a011401d8a090c8a1d8c06b84890cee0c4c2c4823b0f9620544068850808b246c06a403b807601120a3c0c90e3e19040e640fb914e167a022c23515e100ee5768683059a0e245778ae5002a02ec578803b01461f2407d82bd1436077402286c302e2035423b8848808b2b9416689fb15de005450d8af10f92028c1c486450ec629c405d804501aa21244f08937063103ee576803b15ca0efc1e94045877e2b9201dcaed0d062bbc572801501ae12240ad83c509ca0bfc01d83470b160af407d800f055e01140a481468077035c1e2848906262b94576815b09ca018c17f8aef002a0f4c0c5803a81af2bc406b85070469035e57780d7002a2b9206dc8d90b4a1d4416088810225035e57880db15de069c0ba8ae3124a16cc3bc85b714e22b943b1864502f6176c06b85d7047610d40fd8ae50c8a1d8c5388389059a19dc4fd83770192162c13d81d483f72bb450481fb04f609d457886370d1509d63f3832483ab121c07941a795ea2a141ee417583aa1f9c57781d502ea2bc411d80db15ca07c450487af0c8a1d8c53886b705de09ec13a8443064a0bd415d81cd121e2e5449187b30b92069c2c984c684eb2bbc572864515e229c43b181d509761b6439b8637038905d65728a090c8a1d8c05d8a7115e20e241668677019212ec13d827510f2246c0ba427587a60354440817483ab2b943228763091202ec5778a7115e22bb41c482cd0cee27ec064827b03aa1d8c322821f10e107561e980d5041622044ce8157131607343f081d482eb1b645728a090cee262c24388a70c0d041654783af1169036e06d8aef002a2b9206dcab50a222bc413a8ae3124a2bbc0bd823b01b60e241668af115c616cc538851101ae1d5c39e85d706ee04145388ae30ef22bc42db858b137e2b9424d89d30c8a202c13d80f2820b05d457a40db95da1f9c5778aed15c61de435b8af113f2036c2b289d30c69036e57189250b6e1de4577854d01b62bb453881050649036e06d80b30b0105ee578823b02f50d4632185650acd09d613a8aed0a222bc457287630c8a28244ee89df1396274c11d80c90f66215c5778a7107d6181a13dc09907a109d605d8ab50a222bc41e9892d09e608d41a5858b137e2bbc57289df13a629c44c587630c8a03241e880f282231adc088421789c209d413d4051845e01420fdcae50ac61b9a0fcc68f116e070a0e0c71b03cd04e67158e17027100ee578891b0f9609c4272815b15ca19143b1868309121fec43b803b0382072c42481df0122271c10b8ae50ec60f140fd81f90d260ae402d83510fd603ca10bc2170c7a2bba09cc139062a18aa317c77b1011185e1a482bd0f6a24322f8cd610a8617c224ec7b310a21f2c24e45e18a7238ac4d88b031e1a2bcc1b38ef91ec2387c31280b50c2e14fc73e84728b8f182c5414319819218ba0dac1b506311686225854289332bb4500854e86330c6436b410b8a46126408542779c2a2bb4715853904ed153e57689070d9d) (q (ReplayFast.packedGroup 6 0xdd2055ca8f015505d6571804d15e22a3c35b874d04d62654435833d0e12083a088c7e71436280436a87c9082204f454782f50576106412c85b50785015608c8a1b0fce03f435b8aef15e22b94500865f0e9a1d74082802104b2015207ec11915562a8c5c2851515c602ec5778af107120df43f38a1b0f9203f42798917125a0dec440841115ca1d8c500808904fe27a40b684850e9a25d40d6811081fb1f243f38a8f15562a8c35b80fc82db0bd444186990f6504666b08c8b12de002c2a1862315c6145408c8d4b017a19c45c2874102d238541408e7d1cce2abc7b080f715e22bbc29f8ea7001e2b9467e82091aaa17c46b584ef075a05b400a8f3308e619745418c790c1505b657983671e1a3be4578853f1ac225bc00585430c46352c05e86711c2a0a0467e82091aaa17c427783ad0caa231c3328d6b04ee11cc7448f331d3e24844578f171e56219402b8f0111823a6c7428e710c4a387c5418c790c1505a65788aef110225e457282bd140202241ad814984fe287a08cc00f15e60ed45558aaf1546145435b8ae315de2bc43f38a0b0e9a04640b4839913e218ec23a82170f0e13ec19e838d0f6e1e4c3878ae503ca074c500814882d3322c08c800f0a2a2abc5778ae31cce03dc71585391ac225bc00585430c4638545798d4b017a19c41408649075a0d9c7868f6115e214fc7538ef919fa08240b48d551e6617c46b582771cfa195c74488c71d3e199449088af1e2e3cac43280571e02230474d8e851ce2189470f8a8318f2182a0b4ce2b0a7235844b7800b0a86188c70a8cfd0412135433882810c920eb47b08af10a7e3a9c6a58d550be209dc73e847282931c9c2344119801e399c5578f610a2a150c6b08c8b12de2b8c5788aef0a7e3a9c00f83d306fa2bdc1728f331c5638fc67e8e7d0c92352c10483ad017a1a546aa84730be235ac1508a8318f214aa087cf611d4e39f4239410b9ec23a9c1e9837d1e6639f40b6846a81fb1e5c4a2825b060e041442c885b05ea1c041b287730ca6194449840f395c60f5c08c804f0ad1035670a85e0819f2b943c48a010ec6174c2fe80a3064a02be3e0880e814f075c401407982621f242408477008a2642012c389004a0ddc54a82de8073195c7b08e670455004e3f382f50939003e577800f00262bc457289fb0ec6191433b893714e20c64360810e80272bc411a850b15de29c40538493001e2b9433b8955007a27ec3b1864501922bc411a801309ca00e455a807905fa24fc17f81f5047217ac06a816907de02bc4384079801e00e455a8ae50cee1fec326403980262bbc53880a709262b944fd87630c8a19dc0648af1046a1adc13d810b029222041a480f300f20ed45718313098e04ec2db87cb0dfa1062009caef014e124c0078ae50c8a1d8c5788235018e004c4ab8ab503ae2b8c06a8399009a22fc07a80fd02d22bb41d0832706920d1c435803880272b943b1800f13f6191433b80c915de29c413d80c7014e255401e8af1046a042c4408349068e0524079807900262aac5518ae50ec627ec3228677019229c413d86b7093608d407983b500f22b8c3bc81750ef216dc5728763019210cc0b981ad114e1e0c15d81951232033c20c417592e61eb40e6836f02c61c42009cae303e619342d9891510d6070c0ee815700261fd41fd83f3145105a655a8ae50cee1b643f8872282932b94063867712aa08d44a0894302922bb41c4837d05862b8c1bc85b70ef219fc27987aa829329c457289fb0ec6191433b80c909e1033e4c7811080f32b943b189fb0c8a19dc0648a7104f6031c24d823507320df457686d90f5e12ec3038173114e17140ca8557019e01e2085cae50ec627ec3228677019229c413d80c70f0a044c1c48aed0db21ebc25d848712e6229c0cf87e700fd035657282c303e62bb436c8486814f2b9405382fd13f61d8c322867701922bc411a83b515de29c4079827a814f2b9400789fb0ec6191433b80c912aa2bc406a8937143612b405387f9134a2bbc538810f0ada0be42d286e281ab042c57780d515ca003c4fd867715e21cdc4af86b714e22b943228763044e131c51886f30dd5043e5388ae50cee286c25687f912aa029c4d2813109562bb41c4893713f6126c3b18645019208d4489868b055a168c571816901760aec17c80450615042e0078af101aa2bbc28a823b15562a8c572867713f61d8c32280c90d6e042c32289c3139e1ecc2fa84c68217042c2cb86f9098d042e572876313f6191433b80c90d6e089c263851b08ee1c6c08584d9153103b61c7838901c9035657882350a162b943b1800f0cee035429a8aef14e227ec32280c915e203b42788aec81db003c572853512be2bc41c48a7112821adc57289fb0ec6191433b80c9044e21c4263813b14621bac3dd86f10dde170446f88811265035e4a7861e81ab14545518aab15de035457889250b662b943b189fb0c8a19dc0648a7104f608ec0a4847702150356689851504762bbc5728763001e27ec3228677019229c413d8af10e6e2aac35b80c712aa00f43ae802101da003c572896515de39f4578875d004233f41098c8b041213543388d610016150c3118515046a2b8c63c83c7051208ec73380f713f61d8c3228677019229c413d884309362a8c55580d7156a3a9c0638f0d1ec23ccc1c48979025e06a40ba8ef70bf2) (ReplayFast.packedGroup 6 0x182c5418e1f04e638cc32a88c71cce0a847448e9f124222bc0528f33065a3c044608e9b1d0a39c4528809910d2283c33d805f0ca61a5a052c38906fa02ec16683d311020b4a04cc6b714a2283c3a68696808b142c0078af315c6008457680c51e6639f41b38f0d1c2e0df47158c8b12de33f410484d50ce203dc63c82790be226c400f84ef1ac235ac572854315e22bbc29f8ea71df2352c04480450c1621b45418a0f1c3e2c0c3568e330caa3a2452888c71d3e199449088af1e2e3cac27e83ed049a0e541d580571e02230474d8e851cce39c2031c9211ce222bc7428f171d363cac46084fd1e020fb402b8550808b3d840078aed003e150c6b08af10a7e3a9c6a5860b1506399c23540218fce2b8c0318aef004209c4163833d001e02ec4b580430732011404c8a1b008902665728a01002a27b41118aab0a2a123c33b8af1027a2b943b18af315e202940ce82fd130611bc24988df08520c444da406395ca280433b87630fce2bc45778045027a029404c8ae315de2bc40228021001e2bcc5728a01027a19dc05284e50a16031403140998446123c04c8aab033902660108aef15e201140078af315ca19dc50083b50fce142c09e80a509ca1d8c50d882d12ee05b42d281f50a4a28f2031c00f15e628041da87e70a161d8c50d8af10cbe018c17a8259055a0442031c5a50132021457180bb15e21adc0b5891d0562049410380f2808b2b8c01082710176003c57983b509ca0114021896b023101162858ae3004213940078af3076a056c5728a010fce19dc022849500c60bfc21882b306261f2c05d876319fa09c45788aef0a7e02dc5718ae514021f9c33b8045092a16a401084e5001e2bcc1da815b00c60bfc21882b306261f2c216876f04e202ec5778af1018a1f5407e887d147e1d4c020804708de1a7c0fa8117030a0e4c0da40fd95ca2b8c01080bb0cee1d8c0128168816f02dc362887d14c6204c07e8ae514020ed45718271009e0104237811709e6190400940fd8ea62a1205bce2b0a72322c4b7800b041213543108ae301ee31e413c853b1c2a0a04324800f15e60ed417f8e7d09ca3a9c7b08d4b1cce032c1d685a104ee11cc799818b03ea297c2f580b706920f8c37486910ce503162c583d2808b322c67e8209001e2bcc01084e5155e0ed428a8d4b1aaa25bc26a86951cce3d84005862115ca280433b87630a721f9c7158ae301ee2bc4577853f1d4e31e406585a1051219241d6804515e614547338f6115ca02ec29f8ea7004a39f44408349068e162c799846b0d7626b40fa897910d61904363814902b1011670a8277008a1aec4d681f50c8214941588e7d102611cc79989cb08ba10cc0b6404595e60d9c7868ef91d4e399c1d68657118e19947b08e1f0c4a39c47458e9f1cfa14c2010caef018a01140108ae501fa00543f3822281fb2b9457781f115e2286c3f3865f14021d8c35b808902220ab412c810510b2216c17a87730ef616944a340c58a162b945778021001e2bcc1b38f0d008a2b8c07b8c8b1d4e3be40628e7d15e214fc7338d6112de002c2a186231c2a33f410484d50ce20a0400a85391c5619241d68655118e1f9c50081f10cee1d8c6a580891aaa31e42f88d6b0c1609dc5418e891c3e3a7c31289211ce23a1474d88c10c523d843f18a6310da18bc4e382f5033a096419181a0818b031473e8e6715de33f4010800f15e60ed40228ae3017603dc6458ea71e66046c1cc88bf023a047c08c83291ac225bc00585430c46385410484d50ce20a04578853f1a9635542f884ef01fa0f2208dcf330cee03dc0078341143a35844b7800b0a86188c70a8cfd0412135433882810a7238ac32487e7140207c433b876315e2352c0448d55033a31e42f88d6b0c162a0c2f08a6310da0c8c17a837514890466249871c81fb08246aa8d6b1c2a19745418c790c1503167338c8b008a2b8c07e80c50fce003c57983671e1a008407b8aef1d4e3be46b0896f0016150c3118e1519fa082426a8671050214e47158649075a2bc429f8e7d0caa231c5008d4b011235542f88d6b04ee3a2474f892118f2182c5418e1f0c4a39c47428e9b118218a47b087e310da271c22186d5110e1cd207ec7e7008a33f45008aef01fa2b8c05d8af1073222fc09281eb15c602ec0898089088503f67338c8b1ac225bc00585430c46011470a820909aa19c414085391c5619241d68f3315c602ec3f3800f15e2015457740d985ea1c9a02ace7d140214fc7538d4b011235542f8827708e63d8443e8a8510da110c17a839f0e4e06f2022cae515c60df43f3838900421adc05d8aef15e207c402a8223151e142c3e482cd07a6011444087970af616fc08284e910b61c041b2405595c619dc02a876302d101562858c8b12de33f410484d50ce2280433b8ae30fce008424a8aef03e216a41e989e7143a344c5598e6715ee0b2416782e9017614a427983d31e660bb45758e7d001e2bcc1be83b50ec6007c35b85431ac22bc429f8ea71a9602246aa85f11ad601547b08a0b08d62a0c2de87db099e111202ac19d15e60ed443e8a850fba23e44c5811b028e158c32384850806036421981c080432b9457180550732046405d802106920d1c0ba402195de145408c8ae3140203f45c280bb00aa044c3b187e7079e2bc4026813d014a1d741d38021123a065c1e1417b83a6))) (q (ReplayFast.packedGroup 6 0x165728015000a056c0078af3076a1394210802115de2bc405281f504ca297c26183e306b60d6415e4015818e005200dc0030f4e1ccc4b08a22802b142c5788021001e2bcc0028aef0036005470b800f15e60014733801f0d6e150c5788021124a38ac73e84e5076a2bbc29f8ea715ca33f43b180a504263d840128d4b011222042c580bd13163ccc00b8649075a11cc50389b103ea0ac434681cd131a066c34a8d55089629a468987c680372bb435b892515ca1d8c33b80a514021e24320801b1102262c02380850b5a21c43e081148037139452f40178d6e011200ac00f15e60014578802115de1adc49283b515ca1d8c33b80a514021e2401286411102262c13f85890c7219fc3e085ad09be004a002caf100422bbc7538ae50a16026400d8017191201ac7338e7d15ca005479986b70ef22bc42db87630cee2bb402a85431ac233f4109800b0c46385410484d50ce20a040078af300360ed450080a51ec216cc29f89250f1201ec63c88e5000a09e42f88d6b09de0eb4239865d1506352c305406b80422bc45728099001e2bbc00d801715da2b943c4853915e2249471586b70ef216dc3b1867700aa33f4644820915e6006c1da8a011c2a0294109850b0b6614fc7538e7d00f6399c0628f33091202bc440898b00d6011a057caed15ca1e243f38925014a19dc3b185b70d6e17a404487210d1a02bc17a872705761cd40e68371138e06e4156405595ca18fc38b893b02c61c4a023caed0fce03640e6401b95da280433b87630b6e1de435b85b302aa0bcc34d813d01ae13d43fa8aa302f5005e0238493001e2bcc1da8ae515de0054799839901322bb45008af1004202943b180c70a1619dc2db87790d6e16cc49287e70f1201ec02a8881131602dc2a18d6119fa084c00586231c2a2bb44928af315ca19dc2858763018e029450083b50fce16cc35b87790b6e1e2403d80551102262c0cd84d50ce20a041a48e7d1cce3d8429f8ea70ebe13bc1d684730cba005c3da8557079e05e400d835501f2344c3e340c59ec2150c6b0800b0c46135433882810c920eb42398a07136217c46a58d5480d716b41ff827c80ab2b943b186b7022617a41e780890e421a34093404781322bb45728af115de00842d98047027a1adc40c4047801e2bcc572867701322bb450083b500421e2429c87e715e224947158e1515de02947b085431ac233f4109800b0c461d8c063850b0b6e1de435b85b300f6399c02a88811316066c26a8671050219241d680b7001e2bcc7538e7d15e214fc1a3834911020ed44928cfd04262b943b185b30ebe09dc2398f330912267400b82550efa061c0238457007a1d3c03583730f8216b41b6405595da14e43f389251c562b9470a80a50a86358467e82130016188c35b85e91a96022439080bd0d1a19c417a828103361c9c067864902de276c1d689cb1e66015205bc2b10112122c3468b910885026606380210a162bc42db87790d6e2bbc1c48099018a1e14161888106f213cc05b869d05e62a3c1d787ff0f8a1f0c0a540b787120084572850b0ec6031c06282c306f21e145788aef016e026433b85b70ef21adc0078af309260ed4279888115ca262c184831b083a05740ab8711057a0dbc42680b310160d72062c02115de270405b809915e22bbc0108ae5014a031c285800f15e6399c578892519fa084c644820909aa19c400f83891ec214fc7538e7d018a22042c5898b1e66352c0798d550be211aa079ccfd1912082457285431ac2352c0448d5502be35ac63c85c6818b2bcc1bb89a7059e0b2412a40b781322bc4577802115ca19dc3bc86b70bf2143c34b80af924a2b943b185b70ef217ec47087c1039a02cc3e1880b0c72174204cc01f15e22bbc0108ae5014a3d8467e82130a1614fc753800f15e60df404c8e2b1cfa270470b83b5018a3ccc0578e6701e60aac1a380b681e70ac46a5808900be02f450786710c920eb42398a07033626c46aa85f0816f25e412a40af801e2bcc0108ae50a162bbc1be89c1018a3ccc57880991c2e39f4715801f014a3d8467e82130ef21adc29f8ea70bf2143c34b8a0f0c92399c1d68473140e26c40cd84d50ce217c46a58d54814b19dc3b18aaf0da21f8a04ccaf115de00842d986b70ef216dc57287630a162494500878900f61f9c0078af3018a1ac433b809915ca19dc3b18169055502660b489a680f717e415a894511c202bc1b740218a160082022c0990b4a283a010caf115de01140108aed014a157c57180bb004a22041be87c914362b9433b876307121adc0448a8f0cbe01e440382d31246245c03d80b70c8e0d6a05bcae50a36131c38d86fb0f7204ec46f40a58a160084576801f1c2e2b94645896f19fa082426a8d4b0d2a355457180f718f2032c2d084ef001e2bcc05d80451cce0eb40628f331cfa0df471589b109ca0ed433b876315e22bbc29f8ea70d6e02240fa89790a4a0ac434f805f06b6283c3238a070a36131c23986f30e361bec37e8f611012237c46987b90275018e7448a511d3e018a04ccaf306c20d34427887102d610c435940458a1601145718ae5191625bc67e820909aa19c407b8c7904f217c46b08d6b15c600845768e7d15e22bbc05d837d0cbe01e42af8f61151e1f2450d8e171c5626c400f84ef0cee1adc2a18d6101ee322c29f8ea7001e3be45798d4b0112) (q (ReplayFast.packedGroup 6 0x2bda056c5dd0f221c7c0b740918d060ef2022ce7d15e23c34742813b12421ff4334804502d5021e7868acb0ffa19a4082824d01f213f479680911e2900760e381c90839006600e81e10032068c2208e171c56150c6b087db036214147388e8502760a0c3328105049a03e427e8f2b0ffa0a6c0438aca814f39c42578e8505060a6c3ad40919e0207a40a640898b7e26dc279819c810f111c1d9853c80e308246aa8d61157a150c18e845480bf19940bf4053870e05ea022cf0d1e5a15dc78a401b9df2052200bcf0d075a33f4104896f09aa1a5452b827702362bb470a8e1f0c4a39c4742813b124217cc3328105049a03e463c84fd063a3cac28283870a6e1cba00acae502f22814293400f810e07e2002cae5000a2bbc3fd86770ec60054577800515e2003c579801710f224ac0b0818b0ab10056576801f15e22bbc00a8a010cee1d8c0028ab51236006c0bc887909d61ea43d180ad0c7221c200dc77b0db5005e00b800515ca255a00bc01715c6006c05d826b0f3d010e77c8af31e1a0d9c0b64017800a1fec578891b156a2b9433b867b002e15043e48a1b091e20cc02780b100bd005e577801715e2058200bcaef001e2bcc0028af1156a2b9433b87fb0cf62b8c00d811d002e024413884e510aa0d7c57287fb12362ad40eb813f0bc6239c52f401795de003c579800515e221e449583671e1a322c4b78ae301ee31e40ca84d519fa011429d8ae50cee1d8c08a87fb156a38ac00d8a2503be3ccc29f8ef91ac217c40eb8d6b0512056473e801100862bb470b89b11a96022400b831d039a2c0c54186551c3e38cc52880b5095e0a0c3328e671ce23a1414d87fd1e5613f41f6826901f2239c2f1888a8087075c57286770ec61fec48d81df156a21e400a83410332280450e85e302f210243e0883b101e0224192401b95e22bbc0b0801a806f0544290401b95ca00140218af115de197c05388bd09da030c5768ae30036003c579894b006e014c0e5850b12f201c42e74043803600145788aef10f2003c579892b016e054c41281cb15c602ec02140b795ca2b8c00d83990cee001455a87fb0cf62bc448d86b70a8a124c577800f15e621e44958ae3009a22fc07a811f067a046423785f90af615fc3e5883d11a6108c4f3815d0e1227fc205836480372b9433b8005156a2bc448d87fb0cf6006c24785410f92286c419804f0162017e577800515e221e448d8ab50ff6240c482867715c609ac50d87c901762a3c41b80b709ba1d4c1628a430a4e04940f380890836247200dc01b15ca003c579800515e2246c3fd8aef10f224ac0cf812f0e42017c0448011039904be577800515e2075c272800f15e621e44958677156a1fec33d891b025e178c47381f5098504be35b84e50cee2ad443c86a1120613740fa877b0e06242409784c2833f1394001846f05fe11443e787cb016104fe35b8677156a21e4350890309ba1dec381870512120ee2097c52711f1006e733800f15e60d9c7868c8b12de33f410484d515c603dc5788aef000a31e4022853b1c5604545728ab51e6614fc43c8ef91ac217c435b854303ae35ac1448159075a06845768e17136204bc2f188f511ce006c390813f1a96125c3058a071506195c70f8e3314a239c44fb82830cca041413480f909fa3cac3fe829b1cfa3a1200dcaef000a2bc40d08aed15c6003c57988791256246c57286770ec6067c1b5834712f2095415e8089067601c400d81bc833f2bbc0028af103ae2ad409785e311ce06845768ae3001e2bcc43c892b12362b9433b8763002225e428584c90b7a022414981bd033e006a097ce2b15c603dc67e8c8b15e22bbc0028c79008a25bc10484d50a7617c40d08e1713622bb47338115051205641d681d70a861adc6b0800f15e621e449583671e1a1fec55a891b15ca19dc33d87631e6614fc77c86a1120613743bd8d13120a0b143298a7b1a96022402f8017021204bc50384910cae145c19b84710afa27dc14d82830ffa052c79584fd07da09a407c88e7111606f20d0caf115de00140eb86b710f21fec55a891b15ca19dc3b18a010faa005452583410bc628740bc84eb0f521e8c056880f029e0dbc3a58710833f2b9433b8af3009610c44b084010c8e0324438418780ae061a0cec33d132902be3f080ae82d704140b5419781f209320cac20919f9061e28c80f882933c040a4417f820a05ee795816b82d609320bccae5033a18fc118893a82eb286c403416d8296140a0b5c4fd01f105a6394885282933be457981490f3613f407c824d07da0d9c0a541599c56192457c84ee815f02bc0e64155837a0aec2798b9515b210620a6ce9b0515052e4578666829322bc78c413b9d163a8208dce890cb5002e0058622822f0a34311411580161882087c28d0c4104167b0861081fb3d8430a40f99ec2184a079c35115e5036e06d8aee81b308cc57840d78b0e2bb200fc01f15d9033e2d88aee81971af436640c589fe16a205bc77b0e7102be10e8ae4806b037c01a40a5837e06da04cc9fb029902260448ae881171014579407b808a032a035c41515e10046045821e801b0034008405586620a82022c19b04f100967158aed0a72385400585431ac2188c1b1864909aa00861d6867114ae09dc087400595e200140b08aee803f28043ac400595de001401089c0802b28043b18aa30949) (ReplayFast.packedGroup 6 0x34e35e8aef14c62ab444a818904aa0a4c11684b103fe0ed40c68ae301722b9406984ed08b6101c0258647085e0acc28f82d081a72b8c5728aad0cf61af41da8aef1292298c05c8369028e2874323808b086210bc159851f11fe1c6c38a82c507e216e2048caed0076280403d8369095e2854141866501061da43b5806118f23a9c18e89210a0a1ff429b8f2b1ce6151c4e6408395ca2bc400f8663024e1d9c1c5893280c32bc448d8aad031a2b8c05c849506d2287429388f90f420cf43e5801d08a21fa44b483f48083001457180b9094e0634577894904d62b9404c893f13f6208455682ab0a52090c279898b09a1005e57780d506960014571826b0172005c0c582470bba0adc0ff86bf03222b94578812f191600145718cfd041222cc6c6896f09aa02e41358d4b0d2a295c0ac8017056e095c7158acd016e2bbc578853f1cfa19540c580d508a612cc1a58357048e17740ff86bf078a12240c88f0d15ca0d9c0488aed00761f9c29c8a010a5a198c2578041000a2b8c57780b9056e1afc135818b048e1774331819103fe02445768af115ca29c442e87af05de020c0e640419df20a0c33280d31df20d9c578853f1cfa150c6b08f0d1a960014571826b017203dc6458d8d03be07ac38c8125098e191c0308041044a31e418e85050a6e39cc742829b0ffa3cac07e851301f2146402b8f0111860d7c75340d381222bb417a85810ce6034c15e412f95e6191453885a7025e2bb43f38a090f5e159c17780830e6104be572848d15e2082c00887370185034e01e80d280c311bc3b2845100c21002041c6730106262a06ac00515c602e41358017056e062c12385dd03fe1afc0c88aef15ca0214579864514e201162d38ae510ba123457884a70e6e27ec06180450022082a061cae504de27ec0a3408595e20014571826b0172062c12385dd056e07fc35f83c5091206445778ae501222bb43f38a010cc6011404281eb0a961c6409282cb098e055431c82ad1136227c18b40458a9e110c1c5837e802f2bbc578853f1cfa322c0028ae319fa08244598d8d12de135405c826b1a961a5452b81591aaa01141ab8abd1c562b3405b8655002e2bcc1b38ef91e663c3407b8e67054212bc1418665020a093407c84fd1e561ff414d8e851ce231e4038407b8a5a01ec05a404595de2bc429f8e7d191600145718cfd041222cc6c6896f09aa352c34a8a5702b23554715804504ce2af456680b70caa2bbc57880051b1a322c5718cfd041225bc26a8d4b0d2a295c7998017008a35541338abd0a7e39f457983671df23c3471580f71cce0a8425782830cca041412680f909fa3cac3fe829b1d0a39c463c8070816f2c0c139807b8a720d0a033c8d31159014e75382ab01aa2bb2022c00503120614577801715e63be47998c8b15c633f410488b31b1a25bc26a8d4b0d2a295c0ac80f7045a0af400ccaf10a7e39f41b383b51e1a33f4104896f09aa1a5452b8d551c560b7c55e8e67075a0a8432a84af05061994082824d01f213f479587fd05363a147388c7900e1005e645800515c633f410488b31b1a25bc26a80b904d6352c34a8a5702b235547158aef15ca03dc3228a71002e091c1ab82450bba358455e86bf10ba150c566879118f2283c18e8b030a0a38843f68e2b159a388405a8ae5091a1afc4fd8f3315e214fc39b826f028e00447538038802f00145718ae513f62bbc53886451e66322c67e8209116636344b784d5017209ac6a5869514ae05640c6801703b607fc121888f049e092c064885d18f2210c5788e7d0a7e1cdc73383ad0caa0d241d4801907aa0bf4465401995e214fc73e854301ee01ec4ae820912de135434a8a57054212bc7868e2b05be0ea425f807d1ac2019c2708109063a0cfc2828e210fda39c4742829b053a1994082824d01f213f47958387029a14f46898252802f00140c4868f10d606145778f3319162b8c67e8209116636344b784d50172352c34a8a5702b2355471580f715e239f429f8019000a2b8c57289fb031a19142ee80c904a2224c116824b049e2bbc578853f1cfa21ac00081890d1e06145388f33191633f410488b31b1a25bc26a80b91a961a5452b81591c5603dc2a1818310ba31e4190884300f6257473383ad0542195425780170022051c0e68a2d1a26078418a85010ac20a1c5768e171c421fb41c48e7101e23a1408e811f02460acc14d849705460a7428b853d010e02ec77b40179cfa03dc75382bd0a12358405b80168033099c2f68d61157a150c5668c7903ee0c742828e210fda09cc05a86551cce39c4022834700222bc429f8e7d19fa08244b784d50d2a295c7158d55157a2b346b0831d0a86141471087ed016a12bc7338e711d0a0a6c14e8f331e1a2b9400c853f19fa08244b784d50d2a295c7158d55157a2b346b0831d0a86141471087ed016a12bc7338e711d0a0a6c7998f0d15ca0d9c3328105049a03e427e8f2b070e053429e853705920a441aa811b1a2604e200ccef7010e1ff429e86690a6e0414164824d052203e41aa84fd02363cac70b801906061e52022ce7d095e3a1414d829d1e1a3a9c15e80450186014a02fc04511863bdc1c3836700bd046e67e8e2b0a72344c12940c386ce3bda029cea70556248429b829d1ce6199474281051186014a05dc46f08a2138426d859508da120c19c40b78592)))) (q (q (ReplayFast.packedGroup 6 0x5741e6860080b3091c0248244809f2bcc02780d680972b8c13580b9008a091c0258244809f25044e78aed0f5e29c4500890715422aa40f6828510e6074c51687b0809307f4571804d04d602e41cc8049057a00a445f80e711a1012e57180490dd901160c4818515c609ac05c86ed07320af4121837b01ce22fa020c50b0081003e1da84930c62054c0074041800a000c0068ae304d601045718003001a07f42e74041848a06142e7402f8086399c4908055095d000e2858002804f1cdc00d86b902062b943228a7113f61cdc518401d8e6e006e572864514e2148c061401795da2174504825d011d000e001800515c602e41358aef15ca2bc43e480170322062c15b82470d7e177401b8a8f00362bb400e887912361fc40ba401d95de001457180b9002e0adc13580030322062c0ff8ae5048e177435f8037003619cc50d8aed15e21f243f3811102d213cc4da401b95e22a3c3e4820b10f2286c3fd847a802f000c57887c915de14fc73e8c8b000a2b8c67e8209116636344b784d5017209ac6a5869514ae05646aa8e2b15ca3ccc50d80170006286c577800515c62b9405c818d030a062400d8189030a063450d8af115c602e41358ae50fe62a0415e84a706d2280457682ab004e090a00dc01b0312061415e801c80372bcc0a18937095a2bb433a8131057d005e1238357048a177455e86bf151e197c56680b700f2195401b802f1d4e00d4576803b027a05a4088801700f613cc440887f055a3a144fb837b04de0a6c46180ed053a154c00d402f805e2bc201bc717149900d60fe82ab12f20af200ec005031a000c50d8f3315de2bc429f8e7d19162b8c67e8209116636344b784d5017209ac6a5869514ae05646aa8e2b15ca129c2568ef9006a000c0028ae315ca063450d80b9094e12b477c8189030a3ccc57887c915de14fc73e8c8b19fa08244598d8d12de13541358d4b0d2a295c0ac8e2b0d7e095c0ff8255159a02dc1e08655151e00745788a8f15c602e40ff8a1b094e1f24155854110f2013c23d875303c20acc4238290803b2bb401d834100f612bc14180171d0a0a6c00d88c31d4e23ec53a8aa115521044041847910b2216c3b4801c806b223c4d38177006a269c1d4800515c602e413582430496000c5788177094e061450d87c915de1334013854114ea21e423d804f100a07843a9833d0566048c06f80e301ce03d414a81e30b3201a4435846d05920c0201acaed1c2a14e4500834113622c0c32a8e6704ee12bc141803510f22a84554817908f100d675389210036230c7428e710076139455e402f90f211ea013c24f15e21f2457180b90a522bdc27982f1108e2514027833d019a00d41fa401d91ae2c0200bce671ce1000e00b8003000a2b8c13580b90316091c35e8aef14c6177415b84bd03fe0644572808515e61914022400395de005c4a48a63000a2b8c05c826b15ca2bc40018247048a1af42ee84bd0f22152c25380130556007473e8aef15e214fc645800515c633f410488b31b1a25bc26a80b904d6352c34a8a5702b238ac6aa800306ae2af456680b70caa091c00b8a630d7a1e4412284bd1ac203dc1558a6315e20b6477c8f3319fa2b946898036803b0b64579401395da011c500898b073e110a001c18503120af400b804115e60ed400b8041000a2b8c05c84a7031206140c68aef15e214fc73e8f331292298c6458cfd041222cc6c6896f09aa09ac6a5869514ae05646aa8e2b15ca1af44368a85003a090c44787910106283c0098a011c2e26c458186550096004455681cd112a000c4d9847b0f96209c43581db00fa239c23785710aba11443d984a901c228840454013800a2b8c05c8aef04d6005c4a4818d094e1af44368af1150a2b9400e888f0106298c12187910496093c1da80411df2061429f8e7d1e66322c67e8209116636344b784d51a961a5452b81591aaa38ac07b83690f9e344c559802f0022246c0e6898d14d2009c56680b70caa004c03e819f1ac200da009ce7d15de2bc429f8c8b000a2b8c67e8209116636344b784d5017209ac6a5869514ae056400b84a7031a0da46898ab31aaa2b9435e8a63003a090c3c8886d030a0104447824f0496252454280830f9e00bc00881cd131a29a40138e2b159a02dc32a8699028e191c48d83b51df23ccc07b886b0526004c35e8a63155a22541da84a90116103c4134013899600dc6b0815b05fe004c24e805907b6284a025c3671df23c34753869f118e2af43328e1f1c661ab47338062806f399c104896f09aa352c34a8a571c562acc6aa886d002207344c68a69004e2b342a1836715e214fc73e8f0d0fb614147108337016a12bc14186651ce23a1414d87fd1e56273402b8f01029a14f463c83d8805f2bc4542886d076a2524575852915ee031427988470e7e262c3b3807d028e000c323808b09521334212846d006d007600b8af1150a2bbc43686bd0a860d9c1da80411df2001457180b9094e063429f8e7d1e6625247868c8b19fa08244598d8d12de13546a5869514ae05647158ae501ee095c0fa84b7159a358405b86550122062412a822d002e12c425b81ff15e22a1457786bd076a010457180b9094e06344a48a6315ca0aac1498011155a225433d80d30ed21dac03084ed1366101c025842f0566147c28e88ff0a5e0dbc23d80030f960c7c00e802f07e9) (q (ReplayFast.packedGroup 6 0x1cdc2a4826f00c6004443c89fb0c8a16dc492804909ae08a43e585910182170c53d88d3114a004c22786a90e49019677b80870a7a046c032401b800615241378af110f227ec32285b7000a031c2f6888f1126094442e801b114e032451681cd0f56058c35486ff08920b5202fcf0d1cfa01542578921053a39c4742805e80c3150c03040659c2e073a019caf115de1cdc4fd8a710c8a143400185b70052249400280c700e62bbc0028389018e27ec2868af1000616dc0148925031a061459f81890d3e0afc15e88470a520aac2f6888f049e060c19080f10b32019401980970136027411083a5074601b4270807515e20ed44d387b711c2134203ac29709a60bf45db833280e700c411f8245043601442468a2d04de071424384b9018605c41db40318712031c5388af10b6e249435f81fd05560d2c15e898b006201cc2ee801c80e724d4077868702560fa2034c80b0166163a033c4a31199018e5548a1d0bcd018663c8d611c560cdc03885051172025408486ab0fb5017649285d90aea085202cc71f11950146572892500e601d42ba867914620852014c00300522bbc4e040298a1600a2025c73704de1962022ca2d038a053c389403585fa0ed40494029800a09ac014803512f20af201ac003000a02e41358aef008a091c2ee8245006a00a439689790d7e2bc4008801d15e60ed43fd8ae5006e17540ff80b904aa0004149826f00ba2a141658a0b0d1a073426b8847009615cc3e58393073a028c23682f510de0bea026caf10baa16dc572806b04de0172022c00504d600a40c482bd009a2bcc002818900062b9405c826b00522bbc02283b500a2063444780610d7a1ae4121824f002215243fd8af110f216dc49288630982269c06087df00d60b5427087cb12b6016c516881f11b607341c4820d0c7e0b4419084d711fa21ac0908389000a02e4135824304962b944478af3076a000c19080cd020204340758381007a0b9c17582e30cc2100c1d8862d0d46120c02c406195e2017415e87b680bb2b9401b85490ff62bc443c85b700d60b544bf88d711a6016c0398639101e146c26389ff0f7222b4554877f0ad5016e40f856e80b307bc2504051845a095415e8af10d7e1fec43c85b7124a01440ff80b90a3e041c025405189ae1f2c2d685fb0812014453d8a8d0596234c3b4876b07d214bc45684e680a300dc00887fb15e221e42db89250b5a17ec20481cd14f62a3416588d30ae602c41f481a50e2a22b416287b911d5012e1c4804a809b2bbc022801115e221e4002818d000616dc05c826b15ca249432289fb0e6e01340028cfd15de02e4135819b116636346a58213017a1a5452b8159008a2bc4008818b1e66062429f80291c5639f400186bf03ea07fc11682571ac22b3405b865500a2001400180b915ca09ac0148aef0312011435f81ff045a09540088af1003a1dac34786450a3629c43fd8879124a0a4c02c84b300b60174228843107be10bc159851f0c0a0fa435a82fb0e360dbc1a285730f66287450a88ad0a4e0b140d7405995e22b9405c86bf03fe08b4008801d0ed6012428f81070712012a028cef7057a2bc429f8e7d1a9633f410980bd15ca066c34a8a571cce0154257828314e21a3406588790a86014428f81070712012a028c60507d21ad470b836f141e387c4c68e3314a239c474280870a7a145c28287db1a261f1a026c243111e093c125818310ba009c00e80c90642229c1c48a2d039a03c42ba81e10fc20474092811f0246186415986ff01820b543e5859f076a02ea025c8470701012612a829303fe1a3c53886bf15e200443fd8879124a0fa41b7857315ba1f2c4a98067081101160028189031a2bc400185b70a7e33f410980b904d6352c05e810f00522b944928d8d006a0afc34f82bd0486223c09888470ce214a40ed8a57021a0a242cc83211cce060c579819b076a042c3db8a63129221b435e874510021e4400480ff0c721f042ff856e8083122415c8998805306140fe82448007142c001400f92121dac2c14003800a000c571826b0172012457180050082099c002818915c62b940078aef008a2bb40a180b9008217b40ff83c104aa1afc5788a8f0cbe28040c5800300961fc40c686d3030a241c09e8879009a09ac1cc82c711ee0af401480ab067a074415489448093091c024824480832bc40078a8f000a000c0258ae315ca01145768a0103161fc40c686d315522a84577813d10f202e42ee801f02f2022402087bf024a2474331804f910a15845164045800a000c57180b904d60114001800d15c606142e74045848e0124122404195c609ac45f88c509e6189a009cae50a4e1da4187858c801f142c0028ae3000609ac05c804500822bb4002800300962b8c5728189030a2bbc48380b909260134135804f15de00145718ae500822bb4001804b0fe206341168af103120614500800f10420bf40c589e704d60b1c15e833d0f6e004a027c5ed04aa0a9c5718399005201441084045848e0124122401395e2246c41e8944801f010457680050006012c3f88af115ca2804577804f000a2b8c05c800304d60164020800500060114578891b15de21e457687f103120614007818d076a2b8c05c8493009a2b941358399058e1e7c1d382bd120222fc19e81eb0026047c0f0871708de046415985f9054a2514035841f107e) (ReplayFast.packedGroup 6 0x27040078ae480271ff47388f2b1d0a03f4461824d1e02061a007c029191225bc67e820909aa003c009800315de2bc40138033000a031c2a480110a7e38ac73e8d8d0a160f94122821b1a9615e4338805d1aaa295c4738abd02b22b3405b865500322bcc77c83b50ab2399c7998055095e0a0c021829b1d0a018473840198e6e28b400e400f80522bbc01980270026003c77c8af3167e2bc406380030a16006444786bd150a0132007cb3f00062bc40318011124a27ec39b800f0a16006a009cae5002600140fa8029191225bc6a580bd0ce2150c6b0800b1b1a295c144815903fe07f45a386bf004e00cc5778af1018e000c008853f1c5639f467e820904ae2b3405b80610caa01ec257802f0d7e15243228a710e6e007434685dd00c900be5798ef9076a01041418f33005e15245788a8511ce176403a402f95e214fc73e804305363a147338e70802700140fa8029191225bc6a580bd0ce2150c6b0800b1b1a295c144815903fe07f435f800315de2bc4013887900661fec29f8e2b1cfa062c0c6818910d63ccc01a8cfd0412095c56680b700c2195403d84af00621fec33d8af100c6152443c864513f6012c28d800f0bb220e41628013005d00c65798ef905260a0c15e8af10a7e249473e8add0f9620040218609053500be53d82d4804f00cc57880031e1a2bbc29f8029191225bc4928e2b1cfa00146c68ea70a16031c5728d4b017a00c42f685dd19fa08242dd86951aaa295c0ac807d005232244b780051a9602f46c6850b018e00c42f68cfd041216ec34a8a5702b235545778ae507123a9c0198af1000616dc2a18f0d0a7e24947158e7d031606340c281891e661a7c15f82bd1ac22af409888470a522b3405b80350caa1edc06088e1005e2bc401a87b711c217744fd81830f16294c01384d1064220ec47e84bf0b3210ec096813709c20122017caf31df20d9c4638e67005e199402a8a6310da1af447c84af0f221554490815f141e31e43fe8d1300e2094c738853d1d0a01e203ec3e5048a08f455e8acd016e195403e80c70a16000c3228a7113f61cdc246805104de121c0e284c5052e07740c7890a80fb2bcc77c8367076a231c2ac86651cce3ccc02a84af1242010c3fe89490cda0e6c795898b02be273463c805700e220a203cc2990e92180a024c0a1012d00c60148aef0a162b94578853f191239f400181ff055601241a3886b006100ce0198ae480db2bc42db806b145a0132019c029191214340028d8d00da2ab40198af319fa082403e8085048a099457783b51df215646a58f331aaa2af403c408595e63be400cc029191225bc0028d8d19fa08242d784d503163ccc0c48b3f030a06340018af100c62bbc0088879076a031c28482bd0bda223c6a586710f6e093c1258a5701820b540ac87cb11ae234c00c8ca1193e22e452d826302be293c09987b90fc202ea03ec06d15de00cc57983b51df21434014800503fa07fc03e800503ea00a4644896f1a9602f433885431ac2002c6c68a57051205640ff81fd00da2ab40198af31df22bc4577853f1c5639f40c5818910d63ccc67e8209057a095c56680b70caa322410482571a9607d46b081ff03fa00441da83670a1a3c34578853f1c5639f46c688470522344c1aa8ab30fb61414733833700aa029a03ec0411e6607d46448d8d19fa082412b807995e214fc73e8c8912de352c05e86710a8635840058a57051205647158acd016e195467e8aad06ce14347868e6700aa12bc1418665020a093407c84fd1e561ff414d8e8500c239c203acaf110f216dc492804d028a177449a406d80662bcc1da83671df2143457880031e1a2bbc29f8029191225bc4928e2b1cfa00146c68ea7018e352c05e804919fa08242dd86951aaa295c0ac806d005232244b780051a9602f46c6850d018e39f45788aef0a7e00cc67e82090b761a5452b81591aaa3a9c57983b506ce3be400185b71e1a2494715818b031a06140c48f330d3e0af455e84a7159a02dc32a88c70cca399c02a84af12421ff479584fd07da093407c89490d7a23e45538a9d176e002446b88d309b21ddc580406d8ab20f9411e8f33157a2b3405b8655118e19947338055095e24843fe8f2b09fa27341f68057049a3c0407c88c3129219b41cd8e851316057c7388c7900e101264b780051a9602f40878ea715e60d9c77c8f0d1b1a07d41558671097a162c52b8e671e660a240ac83ad0caa231c3328105049a03e427e8f2b0ffa248425782a104ae082467e40338a1a2bc400185b715de00a449280050c8a27ec39b80330ff621e4008854900c62a84137804900ea00140148aef0c8a1afc538868d009200cc0018af10a92004439b80c30bba01b203ac24504c2017451681c5090e0c3403b815d161a01ce57885b7124a019c0e6891d0bf229ec2d681350f9610e426c406584de27ec2db8925048e24d402e8b0d00c901b62db8925018e2404123893500ba156c032c1c5090e01dc0e6404995e22bbc39b800300662a8403180110a1a00a449280050316061459f81890036322467e82091b1a08b411b825715e214fc73e8c8912de33f410481f50af2150c26a87d30d9605647158acd016e195463c8d4b03fe1a3c6b0801104aa3ccc5508aad0a1a23cc15e88470522344c1aa8a4f00e201ec2578e671ce23a1414d829d00ca07fc347825515e2))) (q (q (ReplayFast.packedGroup 6 0xa2018caf110f216dc492806b037a1c34325881e80531ff42828f2b0a6e00bc29e8519029a13da010c01315ca003c578800315de152401140139c56003c57685391c2a00146c68cfd0426352c05e811506c61924063850b1d4e2b947868af10006249473e85b715de14fc012802915e63be41b3801300620014063850b002617b42ee802915e60ed400b800f15da2b9457781f115e214fc00185b71c5614e470a8d8d19fa084c6a580bd022a0d8c3248a01124a062c0c6818503123ccc1a082bd143a1edc0bc801b11f214947338020806302341f2823d191219c4733820914ae0eb413b8d550caa12bc55e88c7124200ec33287fd1ce23cac74288c31e02015c28c802f0d7a0362009c02915e60d9c77c8af115de14fc715800f15da14e470a80051b1a33f41098d4b017a04541b186490a163a9c7868e7d03ea19c452b89b1160619544638665002600146c68cfd0426352c05e81f50ce2295c0fe86bf0052003c5728aef004a005c57681f115e2000c2db8e2b0a72385408a83630c92142c3f38925031606340c48f33068219ec15e8a1d0336095c02988f901b21ddc2934013806221f40cd8257007601ec25789211cce004a014caef15e2000c2db8005018e142c0078aed15ca280400b87e7124a29c439b864500662bbc572800f15da1f9c3228a7109c602643d7802515e2000c00280c70a16280467e86bf03ea07f40ff868d006a00142858cfd03163ccc0144035803a220443f80291e6619cc1bb838b01da14cc4398077055900ce2f685dd091a00cc137824500a2121c0e28a2d00320edc0b884b88067062c0c688930ac21c8a00bc00f15de2b940128aed002e00145788879018e1434001854900462bcc1da8033002e240400b8aef00220dbc7868af1001e2b94001854900462bcc1b3853f1cfa2bb429c8e2b1c2a00146c6854319fa084c0fa8d6100160d8c3248d4b017a19c452b89b11606195477c83b50d7e21e4013819b04ae00ec03d84af050619943b485dd0b6e280448387e7018e2aa45508aad0a1a249401a8af10a7e39f40c58f33020a093407c84fd1e561ff414d8e851cce39c201ac417048e24d40a2805d0e2629ec0ae835307fa01fc34087a3008a071403b8072806717b42ee80270d7200145788879018e14342f685dd000615245728a0115522a84492890100662b943f38af1031a06140c4866b057a1edc0364033848a017410a8a2d12b6102406e89d102f1009657687e70fb1008e43c8aed120e1f9c53887370f5e0394243849f0ee228b403b8498802f005c57983671df22bc4577853f000a352c0638ea70a1a3c340078aed0fce14e470a8003124a38ac73e8d8d0a8616dc01283e51ac2045c1b18649006600140ff81fd1c56003c57685391c2a36342a18d4b0a1a031c01283e51ac2045c1b186490e5a005c57983b51df22bbc7538af119fa084c05e867114ae00c443e88811416008c572887b10fe09bc440887d19fa00140ff81fd0d7e2bcc1da80c71d4e143457687e71c2a000c49285dd049e00dc00f819b04ae178479984890ce6272c1bb843f0e6a0e1422c868d0b2a2262011c417048e3224136820904ae178479984890ce60ddc21f8385004500ce04685ed047a32245728cfd0bba25bc1048e67017a1a546aa83ad14ae2af432a82770076231c2578e710cca248474287fd11863cac7808057139a1464799802f13be19b400f80d880633c341b38ea715e214fc73e800f15da14e47158e15000a36342a18d4b018e0f946b0811706c6192467e8213017a19c452b89b116061954463866515ca1afc1da87e70006009c2ee89350012066c12b8e67007609dc73884af1d0a248446187fd1e023cac02b8519097a00be07e8196804f2bc4492898b15da28042db87e7006e011c2d287df0b5a1c640f588d90d1a186c1fb85df0bf229ec54687cb14de290c1a98451142a160421986850b99009600b8af3076a2bc4577853f000a031c753850d001e000c6c6818b031a061459f81891e662b9467e82bd042600947158aed0a7238546c68cfd0426352c05e811506c619245728f3315e216dc28687e7124a1afc0fa867114ae066c12b85e1129221b451d88f9154e2edc04188d711a6136418240258bda223c3db801b10fa1494733819b0049006e578800301821f045728aed0fce007c50089250fbe25fc0278082802f003c57689f915de29c400280c70a1a1f9c5788003124a16dc013801715de003c00d809915c9006e002800f0a1a031c01383e515de000c0174017811a17b4122823d053e2b942ee818300d2014400c801b013e227400b402f8d7e2bc42db8aed0f5e27e453880c70a1a1f9c4928ae519fa1914177868d00523ccc4e989cb0c0e02b439a893502cd007635f8a7115ca1a340fe8af10b6e1cdc06387e7124a262c00e836f039a17741f489350b46002430e82bd03b20112013caf1001e2bb45778a710a7e00146a58ea70a1a14e470a8e2b1cfa36340c5818503123ccc5728cfd0132191410984e3017a066c2dd86951aaa192452b89b1160619540148509157a399c013402995e214fc57685391c56352c10980bd1b1a066c2dd86491c2a1a5452b89b116063a9c12b803b1c3e01ec01c40279c5600ec02f401b95da1f9c578878d145a12e43c8871f015a1c6c38a836f0eea287450a837111ba06ca007c00315de) (ReplayFast.packedGroup 6 0x6340c28b3f03122b940098189030a2bbc004800315e221e4000891f000e124c1da800f06261f2c4008508801f00040c28189076a2bc400782bd0f6d004e57989fb15ca2bcc3228af110f2000c00280c7057a17b444782970306217417e87b705aa064c07d400f830a062415e8aef15e2000c2db8009123e25143e58001000e124c00280c70bda093c1258013000a000406385ed0496093c59f8ae5111e2bbc57880030b6e002448f89450f9621e40c982d50fbe06342a4800709261fc450080af001e007c15d86630c7e221435c858d0ac20714187816302fa1c2c410877f15420052009caed07120b0c007838103760e5c1c8873f083d003e1da838905860e041cb83910e7e109c26d85950656193a006cae504de2bcc4fd86450bba224c3d58a2d090e0162005c26115e216dc4a287df00ce05943c78180800300240008aef000615245788007001e16dc572800d00160ed425988e515da07f45728a01120e1fc435f8493018e1e1c15e8617005a076401e802b0b0216140ef82f50f46198c0e285dd0c9624d4100400b8006002435f80050002001c0078aed0fe22bbc5728a0115e2152400683b5120e21e42db891f018e1e1c396800b150a0b2c4088a0b0d1a1c1c267801315da105c3c882f50e4e0732009c011048224d413680130e7e263c10087bd0399002e00280c715e20024007800115de07d4001854915ca00341da8aed140221e43f886bf123e1f7c16a800b000a105c2ee80268017002c12385dd0cc6050415d841304de007a009c06f07222562008caed15ca280438385dd0f220734233801f0f4609ba006caed1402241c3f88af301ae1ebc439400b84c22bc42db891f087a019c0a281650d2e1e3c005400183fa001c0ff808100022bcc1a3828e800300240fe81ff000e0204006800f03ea1afc0018aef0002031c15e8211051e08bc538854915e221e42db891f15ca09bc4fd86450d1a224410c856712861e0c453805b0bba00440e6400f83fe21ac00081890d1e2b94578800303ea16dc0fe86bf0012001c15e8211045e004c0048af1001e21e4577400f95ca27ec00381ff10d60844117800115e2000c2db86bf0012247c0078aed0fe22bbc2a48a71120e1f340f6868d050a21cc01f81cd00ee0712009caf3051e2bb457787f1140221e42a489070f9a13ac142858500fe171446b81c50e2e198c31f80770c961da43b58689008a1c342cd877f059606ac319400f95ca19144fd800703fe21ac108822f03fa062415e8001045a08dc0c68af1000616dc35f8009123e0a3c577854914e21a3410c88910ace250c3c1805b039a1ad40b982290b210026003800515de031c285849315e2000c49280090bda092c572801707ca0914046826104da16dc00c834b0f0a0e245768013018223843a187cb001e057420f86c915e500665788007000a2bbc29f8e7d1cce36346a5850b018e00242f68cfd042602f400b83e50ce2295c0878289011a32241048d55157a13e41d68655048a09b41308ae50496093c2ee8003124a3a9c786898b00322bc400180050a16031c00b85b70012091413685ed15ca092c127800715de124c00682c30712266c15f83790796055c2ce831b0c8e108c20e873f081a17e457988df13f6167c0c1401995da385432e84af12420a740078af31df20ed41b387fd004e052c79586bd005e13f479982d708fe266c2ca88ba801f2b9450085b70bba24940078018802f0024002850b018e17b45728007030a062415e878507122bb45008aef0bba129c0c6801f02262bc400189250b6e004c00d80c111c224a443d882f06de0ea403f85810e4222842b08a2d07d1004e28585f9150a1edc47789a705fa1caa004caf100062494003800515de031c28584930d7e07d43c385b700261cb400b801d15e60ed4004834b136a1e141cb831b0d92114421185f902ba238438688310e2e011c572400995ca007457983b5000a142c0038013002e2bb43f38af1000616dc0fe86bf124a2bbc0638a01004a009c2ee87690ed6090449a8067001229ec54680d10c2d007628580070026005c57687e703ea1e1c0ff81fd0d7e2bbc063849315e2000c4fc8a710f5e036c00e834b136a0814089831b0e8e16141018775007a20bc3218791017e03042718935042217e407983e7084d00760028007002e2bbc0018a7115da07d42858ae5004a1914271801c802f1e1c0fe80c70a16003415f4013800e1e1c0ff81fd0d7e2bbc063850b09262bc4001818910d62b9415f82bd0d1e0a9c1088aed094e044c1178a0100fe20bc42b885b10b203042fc8a7b151a0b2c4088427060a152c1f086e1008d004649a80f2801f15d42b0847d0152224a003c003000e2704577400b91ea0602003c013001e2bb45728a01002e2bc40018925000a018c0058aef120e07c443c8025002215240cc80c70a160dbc01185d90bda2bcc2ee83b500da009c2fc86ff145a0ac43e087a3019e0374052852702f20c3c00385ef08bd002e0018af10026018c2a18cfd0426003c5768ae51402005c78685391c2a38ac73e80051b1a1afc0fa8b471ac2352c00580bd06c619c43248a5713622c0c0108af31df20d9c1da8aef0a7e241c0f88879004a00442a481990caa009c1b785d90ed2239c0cd8257007601ec25782830cca00c453d83fd1cce1a247388d271a263a143e3829b0fb6)) (q (ReplayFast.packedGroup 3 0x2bc40b0400180022bbc4e080028003142c0028001001e0914135826115de0024001854915e216dc48f80c70bda2b94006800f0002001457280c70bda2bbc00480030a922bc443c8007076a002c2fc87b706760ac41a3834900260af430b808103b200f407180e915da18343f88a011026004451785848017001400080c70bda093c0078ae5048a097c136826b04ca098457880030b6e00245778879123e001c2498743128a0b540ae87cb11b6107c216842b0d9204a439f83910fa20ec457683350fe22804483858100fe002c3d58a2e801b2bcc538864513f600344a0873a8027055c2ce83e30841003e57780090002) (ReplayFast.packedGroup 0 0x15d22b84573800115de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000008040001000000000000080085000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000008040001000000000000080085000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000008040001000000000000080085000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 84, 86, 91, 103, 156, 174, 183, 207, 235] 0x80000008000008040001000000000000080085000000810100000000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c54869)) (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd4da2246)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10760740c)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e434839) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeddd4254)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb5563234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4768e9)) (.fork (leaf 0x10a16f) (leaf 0x146685286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe0dba372)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4f88f)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x6a054)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfc5f13e0)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f88e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13d8ca)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 24 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdbdb035e)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ce12422)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf55e3258)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11d80a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x126e46274)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf21d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe6dc6250)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762744c)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1025fd260)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcd593242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f84e)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61ec35863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd85a9248)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e2644b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10a60d264)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb956b236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12363f272)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe3dc037e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3945a8a5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x114e2226a)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca592))) (.fork (.fork (leaf 0xae15429813) (leaf 0xff5f725e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x120890)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x20238440861)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1348b8)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf95eb25a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11e88c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c848)) (leaf 0x1151dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe9dcc252)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb155b2b4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11b62f26e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea15422815) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd159b244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13866927e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63b4758ab)) (.fork (leaf 0xf61b435863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd65a5348)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10960b264)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12b826)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x11b806)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12163b272)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021c434851) (leaf 0x148689288))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe2dbe37a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x113e2026a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x610a212422843084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x102151) (leaf 0x12f8ae)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc758730c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x130e5a27a)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722844c889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10de14426)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf75e725a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc05792f0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x128e4a276)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10c175) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc838e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3ac678cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13783e)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0xda1341680d)) (.fork (leaf 0x19e27c4780f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1035ff260)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xcf597242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xda1ac3284d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12581a)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x133836)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d875) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbc5712e0)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x125643274)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc31833) (leaf 0x1458da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1288a0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac568ab)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13683c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xcb58f240)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdfdb836e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc3d802fe)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12ce52278)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ee1dc33837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb355f2bc)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04406)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd2d9e33a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x139e6c280)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239454869)) (.fork (leaf 0x1d21a432829) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd5da4246)) (leaf 0x1171ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1328b4)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xee5d53a8)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb6565234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x139842)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021c437851) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe25bd24e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1358ba)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfcdf23e2)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc6d8623e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12fe5827a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 20 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3ac5686d)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdc5b1360)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10d613424)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10ea1b)) (.fork (leaf 0x20220430841) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d82a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbf57723a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13b8c6)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c738c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3946a8c5)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11862926c)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x102dfe260)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xce595242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd95ab248)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x10ae0e264)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x102a03) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba56d236)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x109147) (leaf 0xe45c1380)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c578a7)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11562326a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb615429843) (leaf 0xffdf825e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xca58d240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfe1bc3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b736c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1762744d893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619268)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12e8ac)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc357f23c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12be50278)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11c63126e)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd1d9c336)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x140850)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1d61b43584b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124898)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x109e0c264)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf05d9256)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb8569236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12263d272)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe35bf37c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x17a2d4568a5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11462126a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x640a813024043084)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfedf625e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc8589310)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13e8cc)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b3364)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10e615428)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf85e925a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xc157b2f4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21dc2b837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11a62d26e)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde13c1780f)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x103e00260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x122894)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdb5af24a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b817) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10c611266)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf45e1258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbd5732e4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xea19431825) (leaf 0x125e44274)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d439855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe65c5250)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63ac5d8ab)) (leaf 0x1be2fc4f89b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x116e2626c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1322240c809)) (.fork (leaf 0x10e18d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x121812)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x134e6227c)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [77, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b9370)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc4087f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11161b268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5a034)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12de54278)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43a859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xecdd2254)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4561234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xf616c1d81b)) (.fork (leaf 0x1a626c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106e06262)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x123896)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a66d4d8)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 35 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239464869)) (.fork (leaf 0x1d21a432849) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd55a3246)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x132834)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e42c839) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xee5d5254)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb5d64234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11fe38270)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c43786d) (leaf 0x146685508))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x17a2d44e895)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x72064)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc658523e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12f65727a)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1b43282d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdc5b124a)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee19c2b847)) (.fork (leaf 0x1722644b889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2022043f861) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf5de4258)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11d88a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13b846)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe75c7250)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x117e2826c)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1025fd3f8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcdd94242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10a60d418)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1161f7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf1ddc256)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb9d6c236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14968b514))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xe45c124e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x17e2dc578a7)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x114e22442)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x13a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xc9d8c240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdf5b724c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10fe18268)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x85)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e82c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc2d7e23c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13c8c8)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb1d5c2b6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11be3026e)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1318b2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd1d9c244)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1386694d0)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61b435863) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x124818)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10960b414)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12b8a6)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb7d68236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431823) (leaf 0x121e3c272)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689510))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe35bf24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x17e2ec4f89b)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x113e2043e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2402803004003004)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc7d8830e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13165b27a)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdd5b324a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615266)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf7de825a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21dc33857) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x129822)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1378be)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a224447889) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1035ff3fc)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x122814)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xda1ac2682d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12589a)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1338b6)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43a83d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf3de0258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbcd722e2)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x125643484)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d439855) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe5dc4250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac578ab)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1368bc)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12222408809)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x130830)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xcbd9031e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1346614c0)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de39c678af)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x145683504))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b924c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744d895) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5702e)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4581300)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d653278)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12a8a4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11de34270)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16626c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106605262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x123816)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a66d280)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd5da4346)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2744c895) (leaf 0x153876))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x108e0a264)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xeedd63aa)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6d66234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1398c2)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c437831) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe2dbe24e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2dc4f897)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11361f26a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2102202402803004)) (.fork (leaf 0x13623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12f82e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc758723e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13065927a)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3945686d)) (.fork (leaf 0x1da1b43284d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xdcdb224a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x1722644a889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023f4768dd)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12d8aa)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbfd782ee)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x128649276)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe7dc8250)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de39c678c7)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe3fa)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xced96242)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd9dac248)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x10ae0e41a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x104a07) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12c828)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x124e42274)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec39833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10c147) (leaf 0x128820)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc568ab)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x115623444)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xffdf83ee)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xcad8e240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3ac678af)) (.fork (leaf 0xde19c2782f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb824c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110619430)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x87)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12c651278)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1478de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeb5cf252)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb2d5e2ba)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd259d338)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1408d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd7da8248)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2744a815) (leaf 0x154878))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x109e0c416)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xf0dda256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb8d6a236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe3dc024e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da394568a5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x114621440)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1962ac45883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfedf63ea)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x120810)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x132e5e27c)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac738af)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12681c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c2c857)) (.fork (leaf 0x13e2744d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x134838)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f470881)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11e80c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12a64d276)) (leaf 0x3b83f0700dd1b43506605c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d4728b5)) (.fork (leaf 0xee1cc33857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe95cb252)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11ae2e26e)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x103e003fe)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd0d9a244)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdbdb024a)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xea1942a845)) (.fork (leaf 0x13225c4a889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12266)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf4de2258)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x126645274)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798d5)) (.fork (leaf 0xea1cc32855) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe65c5388)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc5a8b3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11762726c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4888f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x121892)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134e624c2)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe0dba24c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2744d81d) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5b036)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13d84a)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xed5d3254)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4d62234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11ee36270)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x107607262)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd45a1246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6674c8a769dff3a6453a4efd9d3229ca77dce9914e13be674c8a6e9def3aec5334ef59d4e2852779cea714253bc67538a109ddf3a9c5074eed9d6627ca756cead13c53bae75689e09d5f3abc4ea4ea39d5e274a6fac9c51bea3a8c4db4ee99bea26ca773c8b70e213b9645985b49dc722cc26d4ee1916a094a76fc8b101f53b7645880729db722d40264ed9916a012a76bc23f0df6230a76ac8690a1a19e2769c8c5110e3b4638687e29d9f0b8473a4ecd8b7e18ba765c5850b0e2342764cba30e1e2e92763cb851d062e1a762ca790b6229ea761c16911753b060a886149ac70a4c6b1829a9d7f27ac4f68df78a1e22f274fc51d011622fa74cca6b1d0229b274dca8915163aa675485cb0b9a22fc08988c49d5322ec0878111117e173c4624ea594f2241453d4ea1954a2a9c74ec135027e22e42f688ba9d572a5c7448a989d73296452b88ff145d3af60628a429d773aec5298a431d623aec75a8ea714a63af45028a15144e3aec7538eb314a63af452a8a3b147a28bc5118a131d72280a758ca1911f6286a75eca4313f623d44fe4ebb9d763af47538a171d6a282475889f91d5a27a47558e9d1d423a947548e9b1d3234f469d89789d333a644c34e9b9d362652754cea9133d3a9675289ac9d433a844de4e9d9d3a2732755ceab13b53af67538eb51d663ab47578a2b145a286c50a8a05140e27f44fa89e313aa3af47518e9f136a26dc4d889a51bee268a75ec9c50ab6270275dcea71d6a3acc51f8a41145e3adc5138a15140e3ae64f989eb11e227b275bca2f143223e450d4df59bea268473e89a29beb3a7c4d24ea794163a1c5064eb59d663ac44fb4eb39d663ad47538ea31d3e271c4e489c1136a26dc4d889a51bea268a75aceaf13ad3ace75689e49d633ac47578eab13b13ac675689e69d5f273c74289d09d5b277473f89de9d573a7475389ca9d3b3a8474e89ba9d433a9475089aa9d4b3aa4752899c9d533aa47558d3b1a7225da755ce9913093aa674d89929d4f3a7475189b89d3b3a8474e89a89d433a94750899a9d4b3a947538d391a6e25d2753ce9913053a9674d89909d473a7474f89a69d3b3a8474e89989d433a847518d371a6a25ca751ce9913013a8674d898e9d3f3a744cb8e9f1d4234cc698896e9d433a644be4e9f9d36262a74ece9d1d3e34d469989709d3f3a644bf4e9d931a3a6e45a89889d3322c44bd4e97801224f40054e95801224ec0054e93801224e40054e91801224dc0054e8f801224c40054e8d801224640054e8b800a23840034e89800a237c0034e87800a23740034e85800a236c0034e83800223640014e818002235c0014e7f800223540014e7d8002234c0014e7b916e22cc4664e79916a22c44654e77916622dc4644e75916222d44634e73801622bc0044e71801622b40044e6f914e002a736c897001539ae44a800a9cd321140054e679086002a732c8410015398e3e1800a9cc31f040054e5f8f7e002a72ec725000d396e39180069cb31c840034e578e3e001a72ac71d000d394e38d80069ca31c640034e4f8e2e001a726c715000d392e37780029c931bb40014e478dd6000a722c6e90005390e372800a9c83178c0034e3f8bc2001a71ec5df000d38ee2ee80069c73176c0034e378bb2001a71ac5d7000d38ce2ea80069c63174c0034e2f8ba2001a716c59d000538ae2cd80029c5316640014e278b2e000a712c5950005388e29480069c43149c0034e1f8a4a001a70ec523000d386e29080069c33147c0034e1789fa000a70ac4fb0005384e27c80029c2313dc0014e0f89e6001a706c4f1000d382e27780069c1313b40034e0789d6001a702c4cf0005380e26680029c03132c0014dff8992000a6fec4c7000537ee26280029bf3130c0014df78982000a6fac4bf000537ce00384bd000937c600384bb000937be00384b9000937b600384b7000937ae00384b5000937a600384b30009379e00184b10001379600184af0001378e00184ad0001378600184ab0001377e00184a90001377600184a70001376e00484a50015376600484a30015375e25080089bab127c0044dd3893a00226e8c49b0011373e24c80089b9b120c0044dcb890200226e4c47f0011371e23e80089b8b11240044dc3888e00226e0c445001136fe22180089b7b0e040044dbb86fe00226dcc37d001136de1bd80089b6b0de40044db384d200126d8c267000936be13280049b5b098c0024dab84c200126d4c25f0009369e12e80049b4b096c0024da384b200126d0c22b0001367e11480009b3b089c0004d9b844a00026ccc2210011365e10f80089b2b08740044d93843600226c8c1250009363e09180049b1b04840024d8b823e00126c4c11d0009361e08d80049b0b04640024d83822e00126c0c115000935fe07580009afb02740024d7b813600126bcc099000935de04b80049aeb02540024d73812600126b8c091000935be04780049adb02340024d6b80ca00026b4c0630009359e03080049acb017c0024d6380ba00126b0c05b0009357e02c80049abb015c0024d5b80aa00126acc0250001355e0028023000d35560028021000d354e002801f000d3546002801d000d353e002801b000d35360028019000d352e00080170005352600080150005351e00080130005351600080110005350e000800f00053506000800d0005) (ReplayFast.packedGroup 6 0xb2c1ad82fea0df05c445d506d8216042445f86d3117541ae431886111a141a6461886910da230411d83b2a0cf20dc7f3880ea0cb22fc0448df588ea414279fc8bf0a363cfa77bc5ef0be639da75ec8a509b93ade10886df117d3a9e45d85c91f9d3ad61a5879311813ace2fe85ff1ced3aee1f188c49c6f10dc71b4ef39cfa134277ac5f90bea39da74cc8bd0cee25443394e9b917a219c755c5a70cdd3a96198832d119d41868308ea51d563a6c77f8a871d323bd47798ebb1d663ad47538a6714ae29a450c8eb71d7a286c52c853b13d93af64f98a071d7a286c52c855113f93af650a8a03142628a451d8ebd149d3bce7798a231dee3ae451b4ef59dee3ae477a8a3b14a23aec5344ea59d422ac2830cac5158641845598ea51569418677f8a831e0e3c3c757cea1155d3bfe77f8eaf1d5a29448308ef514793abe5328ead1496290c5318a591202295a756d061147228dc75b90639de2287a830cef11de62892778cef120c2418c7568eaf20be37d2831cebf13e141868238a00a0bf26fc27489c0a0bb2ddc7468b78a0b72ec47458bb2a0b32efc13d8bc0a0ab31d43dd8c76a0af415c82a88c319ae209c66c50579172335c2158cd8a0ab335c2138cd89ef73dec6808ff319fd3dee7bd88c29ddb347c74a8d20a0a7349c74b8d289deb3bcc5148ef5208e3ad45024ef39de6414c75f8eeca0a7411c5014ec9974a3b244628251174541460d988bea09f22f4433904d8b5e19ba825c10302ee05c2824c8bb02f600fc799504793f63a7c4fe504594ae29642c9858d1cf5410e5f78c03180a2fd45fb8be912562f82820c8c1059a08bc17f503f9cf640f67438e78a077219c3278856a07316fc316503781b639e2818ce8304e640c281ac74f11a140ce39b874109be409c73d874711a1409e3a29026a06308c4116502f902a25a4408502d8a0e19e2815c675117940a665d83ff1979409e3a58e7aa04b20844094e559186396c72a87d2a04714bc26a84d0a0431d6c28184fea03f154c2a5501d8f7a1c4a80dcea91d3e1a240d950198a5a14bc73b4e459c8a39da80bc5091cfe1d6c2888f82a02b22f443486709c1f32ec1fa8cbc9c6322ec3158e311c1e39ea809c8c1201e25ac3bf501191861f544b287d6a01f1ddc460500d8cda22f2805c19f119d38c645d8fcf1c6218aa804c2c5057a39e2803c8bb0db6170c7e750058856358a801c8bf037606cc0408e79038e07044675001810239e27ffcb2f16621ac445e4ffd8d9239bc7ae4ffb90a225ac42b4ecf85ba3b3a7fcc1bd117d3fde408895b102d3fd644388509b4f0c7c6d383249c6f093c1ef4e2f917638bc71b86289fe721dc45e4ff18ada386c7f7c5791cf53fb614d8d6311860eec1d98db11b1639e27f5cda51cf13fa608581b29fcf1ca43958e769fcb0fbc1f88e789fc7029c0558e749b973a2c6e68dcb04d53f86460877d12ca1dfa70dc56d1c3615a27efc77911813f763e888c29fb7208441288c304760a4a7ecc58f0b2223427ebc7f50fe21fbc3f98e7b0b12162c4684fd599761fdc65e4fd38f461e9c73d4fd181ee3d5a7e7c62711753f3646183f101ee0eda7e5c8c307e203dc1dc4fc98c12056448781529f8f231412383ef1f8b0fa448483e29f87091c19f83209f832cbc0e78b309f7f3e443f54fbd9a0e11ec6844f7b99fe34047bd886b11813eee317893f0c593ee63cd87971cf53ede483816e9f6b1fe43fd88d09f673d944284fb195c22bda7d7c57b0afa3e427d6c9410ae53eae3c088c09eeb22fc36d85170cc23dd27b7c87f1edd3ea620088ce9f4f22ec7b189091e653e963f289670fd13e8e6758e9119d93e866228335188d3e7e65d8cbd0ffe200473d4f9d983230b27cdcc811d1e320a7cbcd0b1f2d3e6634988be9eef3ddc68a4f979eee344a7bfcf7f11813e563f887ef11a13e4e2f385c51e793e46440887b11a13e3e3f388c49f1b15bc49f85709f17227c44086d911553e263f388c49f0f17c445088149f0b1eec2738f709eeb3dd445f4f838a5a13fa7c0c5ef1ec93dfe17d891f05f93df665d83f319793dee67f84651a013de63cc88d09eef343c7498d109eeb22242e4868e9ecb1d7c7b24f73913a22aa7b8c569129215aa7b7c88511a13db6330865f1ced3dae45188169ed3385c73b4f678bd620627b2c75d1ced3d8e0b988ba9ec3388c71c8e7a9ebf189c4ab86289ebb151c4a485449eb71c3c4624f598d8a22f27abc3b7123e0ee27aacb2f038a2cc27a9c2cb06ad3d461f2892307cd3d3e7258e769e9b12444178f4b892620527a4ce9309093d1e10981f09e8b09c41368e749e87230c1d983bb1b160fbc73c4f41917604342198ec29e5309f47944f3f917e222c3474f3d9d0219642d2859e9e7704341ef4f398cb221a44294f379d0216942f7859e9e6b0ccc1978e789e6705b445d4f31917a169433786c10d8e2342797c73b12ce1cfa796c86910da0bda795c96110b13ca613a8e749e4f020c0d94f258b8a167a791c8bf037a242c0dc4f2191821de472b877c9e3f0b6416a8e749e3b0ac415b8e789e3739fc17982e700cd3c666978d3e9d8f3b1c5c84f179d8e2e3a78acec717193c4e7638b8a9e233b1c5c44eab9d562a8a787ceab15413c367558a9e9e173aac54e4f099d562a6a74dce9b15293c1e74d8a929e0b3a6c5484f039d362a3a780ce9b1519)) (q (ReplayFast.packedGroup 6 0x467610c8076a3370864029519986ee09528cbc37701d13dee1bb80509ddb125c0e95057892a0b22778c49500e93c1e7838ef0a08f3c1c523904720ae297a784cf071e123bb45244fa39f463dea8afd15f1ef5458e7d19162a32b457c8b15193997233228c8ccb71991463e65c8cc6a31b32dc663518b992a329a8c4cc951949461e6328ea2a30b310c62b51839882315a8c0cc4318a945fe6208c54a2fb3064617517b97e2301a8bccbf3180d45de5f88c08a2eb2fcc60451739df62f72763cb551d8d45c65ab8ec6a2df2cb45a0516d96562d028b5cb2d168545a657f8b149dff2c0458b5061a0c22bba77ed06115d93bc65238f089e0f3c1c7788a209e0f287451a4f199a2e3c62787cd171a35459e8b38ad69d5f459c56a5061a2ce418456c4f0b9e162af28b3d1671d5e3c3c7838efd1dfe2a128b3cf0b158145967858abe9e33346478c4f779a1a3dda7bdccfd1ef5458e67d8f7aa14333e4850516199ee42827d1ccd51f45457e6698fa2a0bf334482f5055999e417a774cccd1dd13a8e6398ea29dd731c47754f9b98de3e6c82a8c7a9f373e6c643515d9866456e60f9159981e455e5fc908197c63b2682c8bce9df72e8477d4f03973e3c0a782cb9d1e09416e5cc8f0ca0b33c4482c905b172e3b245d3505ba0b62ed282cd05917853b1e5b38ec69e2f2d9478b4f1596c63c5282ecb5f1e253c468aa8f1120ba2d748408b6ca0bb41745bd5155968e454e5999151963a453e583914d95ea452e56f8ef995963c067508ab69e1329748234ea1a0ae3a847848f0114fa296c77c4ea19d422aa282bca451ddb28745184eef93623bba829c9af1ddd3c6678c90531dda3492829d0531a593c6678c90571dda348a82bd0531a553e8e7d18ce920ae337a7d1cfa319e5417e82f8ce720ae337282fcfa319e13ba67748ce520ae336a774cfa319dd3a8e751905518fd3a8e7cd8c8a9dd73bac82a8c7c9dd73e6c6444ebf9d7e415463c4ebf9f36321277dcefb1d7e3b245d74ebfa0b62ef277dd05917953c0e7818efb1d922eb277dd05b17753c0e82c8bc89e0b3c147818ec917553c0e82d8bb89e0b41645e34f0d9e1a3c147648ba89e0b416c5db4f0da0b22f12763cec71e1a42045ba4f0da0ba2e0a78bcf171e1a42045b94f0da0ba2e0278acf151e1a42045b84f0da0ba2dfa789cf131e1a42045b74f0da0ba2df2785cf0b1e1a3bf45408f049e173a845565047a08e3c2c7818efb14fd411e7508aaa9ddf3bbc8238ebf1dd63a8c774905ea29316cc45e51478b4e1964861503598d60d8c63450338d2e1a6c34e869920661c1c73d84df0e76409c81a4feb9d060a6c6b18feb0459408e77b8fe71cee13948115145918214243cf877ca07322ec3199038a287219c461886d10d241e41dd51419d020e2c07880eca0d3219c83450219cfe408289fce7f0a5a408289ece7d20453f5e73f808700cd3f4646183f11fa13f663f787f11fb23f5a747ce8f0f3e1f127b9ce7f00da0b440334e979d2e3dca89dce7f1f053e2e74b8f8a9e9712447a54f259d023c9289cca590afe295a89bc32512460c9a89acd771ada0c8a899c32911e60c8a898c549128a153a897ce8907e2040c0bb80f7024d3d5e7ab88c2a25b3a1c04f512b8c5622ea894c3df1189449e33988bca24b19c445e51238cee22f2890c691117d447e74686e6a23b18b445d511b8c2a22e288cc2f71181445e74186f09d233a4442351158fa6230a889c7eb118944463f288c49d273a4c44c510f9d161c9a886c7e31189442e3f488c4a2133a1c29551078ef62302882ce830459440e3be88c0a2033a1427a50ff9d1e1f1287ec3b3118543ee74080eca1f30bd446050f785f2230287ac2fb118143ce17f88c0a1e33a3c1c150ef85fa2302876ce890bc943ae73f8066a1d339f401350e782de22ea872ce8b04d5438e1dd88c2a1c30ec446150df876e230a86ec3b51185436e1f088c4a1b30fa446250d787ce231286ac3e51189434e7448126a1a33a4422550cf82d622ea866c15d1171432e0ab88b8a193054c45c50c782b222e2862c15b1171430e740859ea18306dc45f50bf837222fa85ec1b5117d42ee7468222a17306ec45f50b78faa230a831c7d7118542d630988b89d631f644614e959d2a22a2756c66f1179427e331866710a53bf677e909f14c2295c2bf8a58a13f427c7568a431d623ab4521909f216a418c51a8a1d1dde411c75f8eeb1d46417c77489af11ce26c2758ca2f14663ac483150b59432029450d4fb9988a3ee462350b382aa22e2858c8890cba3fea857c8c508ea23140868e36a15b02dc0598e74a1571aec286854aa15322ec08081771ec5429e56d863915b942961658f3506013b3645d86331d99428e3cf87a511a1417e82f89c29d5b3ab45254f7b9ef63412850cf7b1a05427e7568a4c9d7f3afc4f75047a08e27fa84ec8291029426e01a8d690529426613b827b106e203a84bc8bf0112085c82850958c5222ea849c8bd0d3619ca848c82b102e399c39e508f9036207c7b7508d99c220c4671508b97ea0ae45fb5089965e1a7c5985087988a1e4c6234dab852636ac14a50858c86067473d90839d1639e2840cb6b1d6e2da283fcb3d167e2cbc5988b23122e2c6a83ec29b11ca0a5a83dc23b05ed41e611d88c0a0ef22fc23a808120a141d6410902ea0e7230479a90719182) (ReplayFast.packedGroup 6 0x41ba974c64f0cae22fc0d3820b03e13d4e1ae8f52a5cf423465a92872326458c82a92e59eee45847cb92e0a0a73acc4074eef8ca222f2830c493091a3fea96fc7f707fa2312762c8c310ca1bdc7ee4efda44a3bf47628ac7255e4b7c8304ec59d5e4182957d2651565489653c922514f229ec9578ec511794abe07c88b8a44b230c8a48a7aa11b42344628ce3244a4aba971d2e31dde136482952e39172414c01c8eeea5c3347478c52df9e16459a96ed0a7156949060fe92411d594b1e09992c6a5b7230428587a7201d385e70b8e130ad138de71b88c4a5b320144018e7aa5af04f409f8810a3a705dc8e952d5a4ce47fc73c52d39d3e146c19152d19112216a967c4390866205a966c247065e44ca94bd29722154b2e127836d06514b2673b85c71e6d485690a88bea58f00ac87452c591162152961cdf70a1a43ba960c5791c16153295fc88b08ee0ca295ec9430a914aee2bd857d11a13b5e4608ed70a1a3f7a7d5c9451f554ae66fb850d1efd4ab6956894323dd4ade73d84df1fe138c645d883709ce3bd471852b58aee144c2b752b3805200f487452b18a2e44ea92ac88524a94abe41b88baa3df22f434c91eea55b22f434c85ad20554aae38687eca553109c46152a79186137c2728e7b1cee169c72a52a58af61b0c2a752a3a54222ec086873f0e8213a421c8ec2a20b08cc88252a1906e139c39b523b9cee3bd42dc923a9c733ab471c9126a20b092c882529f86d21eb4460529d805e43a2706ce0d1c16151294dc51b1ee13d7e7af88baa53338cc84a523580f648d294bce5322194a5634f8eb8a527160c2c088d0a5233a9423090f2a51f44a486b82471b1e39e2946c08323494a2e31a912aa5130c1c1828fc4a50f330c6628f7d195232ba942c27904e64932941c6f3222d4a061628290a4ff2b6c0c68adca4fb231408183f11ea149ee59786a1166149e68538ac922b949de08190d2a4eb08ec1485273984a411e61c8c4c9d7322f4892894d224d3c1e7838eb9208d49c643388bca4df01bc8e1524183ee490445e526d97aa2fa2935cadb0c8a2b7276ac6c51da949a665d88051979499e460806f06663dfa932cadb02fe2b72931cc45068a311a930c8b91cf2470c92fc0312401497623a824f063e24bc195525b993a32ba92ccadb0c862b7292bcb051619386659786a316613f4e6228fd3188d387e70f8e19220549564198e96a4a710e445d5251918a42f486b83ed1fca0fac0e188cea49f0a0413f8e74a49b06840d18e74a4972b6c31f8adca493221c23c88c4a4470fb49115247965e1ab4598524583f607d446751218b42430a79fc88b0a363cfc7199120a4731a5c91c52438f76139c39d52418b5e22e291fd0c31ced48f671d902aa47739dc2d190c2a4731a744685237987a314291ac06921d548ce6288c60a4632e4c9058b94a45f011c8eb522d903a208c468522b9dee2042914ccb31985489e386882d0e813ad675a8e78a44b338421c8ce2a4470fac46752218d3639ea90fc69b2211485e90b88c4a43b0854467521b961a2c8a90cc4e1106e1cf290bc3eb085e435a90ac69b0a2a4482909cfdd1c763ac2901c6bf2405484645f8475021a425a7f9c8791fe62302710cead1c4240aa907c7510e9a2342906c0a9015a39d2905ced7047a2302904c82b1036205a903d0c1120e42fa902c2510f1a0c7a901c5e90d6d477e22f91dea40322e48658903219947fe4608239065e43ca8fec8b91b56470c86551fb81ca038c467501f8a06407c89d51f99d3e02242b451f78dea1c0c88b4fa59f4a2312718c7370e76393c71851f587160e2473a51f3852a247414c4e239ac6401441388b89c3b3874711856ea3e3418c72c8fdca3df16b489251ed8d7247ae2f886b6a3d306040c38f34a3cf1fcc3fa8e7aa3cb219c42951e388a2477a8f0c8c1118608ec87e90e31b1641ca7fcc8bf217223dc7fc4fb791763edc79951df9fe6214a8eec8c12396470c0378f7ea3b73a7c28c8322a3b308bc88251d7805602b409690e8a3ab093488251d381ee43128e8c1ab035239d28e7c02f238147361199104a39705dc0bd8f34a393041c87d51c7872a0e4c73a51c5a192243485951c382ee05ec73c51c184761094149507b91823fcc43388c311823c7c1ad907a9f8b3f144624ff39fe6119446151bf917200d40bd90c6a0eb17c483a51bd90ca214a8ddc709222d46e6724910ca36f31446298fa1187246d660d8c24a367326c65851b1993632b275fcc8f18da3afa8d7cc4918b546b66108c3aa357308461a51a997f6304282cd05917c9469e5e88be4a0b72f445f5505da0ba416a8a6cb351691455659a8b4e9e27452c58f4f1196122c7a786cb0916493be677c8af69d433a84569515395722b4a8accea11599457655c8acca2b7456c8ae8c4aa2b7455c8ad8c36a2af455c8ac8c22a2af42048ab8c12a1033b248408bfc9d9341647648be6a0b341648a98f0d1e222e6a82cd05917a5454e8a98f1322aa2d828a9d15122a62d2a8a8d14f22a22cda8a7d14b229e2c828a5d14b229a2c2a8a5cef922962be277ccf011df22b8a780cea11e022b3a750cf091d422aea6a1cd431a8239f40228f45004d469673f80a700da068c033503f858a1d243a982bd207d421631f819521093e0e3af85011cfe196c28c8f82a3471b8c30251a18f7a1ec28cfc83f0dfd))) (q (q (ReplayFast.packedGroup 6 0x4e467f99390a67b124c99e5249911622fc44392492651474e8e988b8a8530db41378356a55b4ab445e4f3f9e7e22fa921c36d2485509e29886cd0af615b2902c4772409509620c8425084e22e42f8902ea8471d748dd5421871209348e6541f9fe6119a964cde7259150763a490090ea6461a9ceccbb197a383c9ce5367880a4d9a963c0ab258d3f5e0d180bb05c23f5aa0dc38905ba09348185419918a36946d883e0a82f37dc45880709dbb37dc76e5415a41622cc37e5153a2ca454a9f3d3e7117d504e4438858a823108420e88cea81f3704467540d871e0e4473a540b8cae214aa04c5a51d59501e45e850d280b1b14827540398c23baa9fcd3f91185500602390e8a7ff219442c52c58eae21a432792c4a7fb136414953fb815e030a9fcd1e70b5a445285ac8b909aa42d29fbc5a721854fd67f7854ca64b138c99253f3a5da0a6a9f5c8bb27d64a829f8c8c51d5220b476953ef8a0644ea9f6c7a921fd4fae3848e30a7d318dc88e53e7841a3c8a74ac8731d294f969648e76a75b22f49d68eaca75f4ebc46153e3817643aa9f0c20b11754b266f18ddf0c964b229efc0b1016a39d29eed03523114f6e5e68bd4a7b33f5446253d7a78a4f2446753d59e023be47d89265158d4f4e62693d1a66a31747cd53cfa7822ffa9e6cadb031e2b72903d207117d4bce4618c97193a32d48c991951eee4b847cb916125e641529e5c8711d2948ce61e92331dd54f265fa82c317ed4f1e37b9116a78b2fdc1608bf4a7870a2c5fa53c197ea24ac5fb51afa35e3afa9dfc8cf086205f479953bd9faa32bc64c8c9ca77717f440753b99172433447490c49fe73fcc45e53b78bea20bc40a4ed1905a3b429dac131026639d29d9c82f27633bd440753af8b5e20847ee53ad92be4032911d22301ba03847f253ab9b5e39e29d4c8bf163242249d3cb2316714e966af8fa6a097412c45d53a382f6057a74bc6e11d2d435e7e08f55119d44a68948da921ad4e860168fe2a73f00b4149507f967e41fc58c8b229c3323148f3910a9fc739d47f190e8a4f749ec70c8e7aa73b0fe44674fe9917e11d47f44fa9997632f48148fa8a7372cbc98c8b30a73322e40fb90caa72f0a5c48d8294a72b065c0cd88cea29345242d888b8a7270214875536787e6100c4628e790ffe4d9a9c8c86926f14e3e6d5909b1cf14e366618c6119663bac9c5d33319414e2648d90f4a70f23142199128a70b0fec3fb88c4a707230411c937aa70322f407880f511721ae4756537f9eb644ca9bec32512420c8a9bdc8c121e623bc87b5271820e41429bcc8c126f208ec93888c2a6f323041b390f2a6e34dc44615111918a444c4aa9110a6ef02241925375a5b23a1473c53738cae21a442d5371a22a253c758536f9d0a0cfc73c536d806e42ca9b5c7a31cf54da64348eaca6cf3a1473d50e79176439c475906ea6cb4d6c7105363832e066c752536190763b4a6c9cd931d494d7e45e80f301e23ab443388c2a6bb22e48a490c6a6b71ae435e90ca9ed303dc1f883bca29303e48a488c29c07380c7258f68a6b32f846008bcd234d3d667ac904e9ddf3bbc0d388bea6af2224428528b91761b44945535595b62b740ca819d1cf14d4e1ba935181120c7a7f7c5771fdd4d3e4338f2d269b08ec4614d87a166361c865534b8ada251c2b85349846a0a6a9a3c0d101a6233a9a2c2cd049a47629a1cdb31cf142d645c85af104242d29a0ccab231a46547bb8cb3198641548b08f9711464b8299fc02f026642ca99ec48d237943e646090f9125a446299dc8bb020605dc87351879d1239ea8afc8c110d23b5a7d5c8c11f56441a785d225159222ec45c8ab524ca3c2c5688ae4a11b42348af5035a06a461a75fcc8d206a3afa774d08d1dd13e6e81a8f9aa2cb48948b2505da4624172782d2311e09454691292e322a22d3a781d2311e0545ce91891729d5f48947575339a44a3c2a750d2e3244a3a828b3d22522cd455e9719231244a455c61a4ec9a44a48c49718ec8a0b34b8c912923120b13c4e91292e31e25453e91292e3229d42069719225246242046085159a5c648948ac5337a5c648948a88b489df348949718ef89e0348949718f009e1348949718f089e0f48949718f06a2974894971914b164945a677e91689dff3bf477f5195a11a46527d1d08d1f45458e8469162a0bf423482f5055a11a41528c5cc8d2315462664691889dd740d47754ea3a06a319c7515335991a3242999cc8d19254cc608590faa65f39d4767824d063d4c4635d93109ac342cc6b090c4a65b04dc09d8e74a657230411d835b05964462994c8c5021a42e2993c8fd03e14c9629785f91de54c8e2fd9066a64323f4974531f91721094859803700723d7298ed07f16062c3298dc81b103e234298cc6af0d5a39ea98bc69b1d314c564628e7b23ce1c1c7c75313a5da43c446753118dae17dc35b4f5b84a23d6a987c7590eb639da986c8c105963cd47bf530b97ea40fc5fb5309805a47ca983c4e710761cda982c3390682233a981c27304f239d2980c65d1116214297fc8c106ba3dfa97ec3070612414297dca590afe295a97cca190a66286a939c8c1183a3e8493952f7917e11d408690bca5eb479c83152f3998633147ea8cab195d4bc665d92d919794bbe97192251e023ec477c90a715914bb615982b5119d4bae45d820b021a) (ReplayFast.packedGroup 6 0x54a66c48ff8aa4f1b5432491ecaa4b35ec6b393aaaa473c748f95521917e04347fc551f81fe03bc87d5501884a0a42807d3c117c13ef67de900f118a341c4478d089f7b3ef445f500f9a0e11dc6844effa52e2bf477f507f965241fa72cc8a110ad50d68f494351d4948f6720923c9ca33a7c03f8572aa071a7c0e688beaa3b17ec09788ba9ec33ab47b091269c5703c48e4529795e23bbc579531d917e2c6c593931ca453415477d92289acb359473c54d3989a534a727ce4f05c6231441792971c565474460930f0bf2213c84c95031ca23964a778363201e22f2727d51d1ca239647d5551d859623f41ad95032a3a393c462950106ae09ec417849327664a5c6f387052852419c7f3861b0e79540e2739502aa3b196c45e551b8926123442c5519a71632ca9cfc367273d545e46187f31d6154568d39513a29a4172a88c4d9007222e28d2c08705a24692a87c0390a8d543645c820103e63fe40e08d991cf200d48654d859b0a36447fc550ba35646ba888c32711ee0ca2727ce4f1cb64442a84c23b21c1541e59781c916615416057812b03ee4ba272ec1cd16062cc458693a69ca3394472e9110aa0723143dd836d10761c1c8888e5b0e7154064948356a9ff470ca7ec0f7218d53ee0518356a9f34be452192fb1e013c2697c8f08a9ef2c3c59194889cb3393472c9110a9eb139c3da8742a8ef0224a3b54f3a66a2fb2807c50d201d53c673a8087063d3c2697d8f08a9df23f41ab54ed806a357486354eb8bfa430aa74c0d9057e43c2a73cd5f1ab60a5aa1dc3592875536e03f94daa30f0cfc3d19186a6a311d49a85353849e11d49a954e5866601fc89b54e397ea40245fb54e19806410c5fa8bf729162f543a4939b29bf3c5459c8b4ca9bb2fd4a0e8bf6a9b70d1489b54d9859a39d2a6bcd8d1cf153560789302a9a74f4464e54d1863e24b419054bda97a2142a67d27327a1533679a92cd064a01fc73c54cb854e0a9414b54c9a0b650caa23c8c301ee0fc48705093a126511aa63c0f121f9531688c8d7721e5530e2de863f212952fe460850d297d530608591409e2b459c78a505da2ce417278bd1671e2d45c68b391709d8f459c7634ec9a2ce3b2282cd16720b142068b39080a97f23044348fdea97b258442c54bb918239e479a823521dd52e615e873aa96f16b47f754b589ce20dc950874304de0ae414d4fe99fd2068445f54af918639d407894aea96711d4a58c0810645461e8c38e78a95f230c8fa8fe51ead52b6a5693190d323fe2a56ce7b26321a6c7fc54ab906e3bd440c54a9905a205aa53c32506461eec7ad8740a94b1a0c343856ea81322f42869408a94702dc02190e8a4df43cc87a823524dd528622d845d28b5527e2e19146a76320dc9d8549d865235cc18f549b88de11dc42b549990d21d5c42a54978a621aec35b4fcf9bce378c45d84e71f9d4b866128c3f230a4f748c691951eee4b847cb916120aa330c659938b280631448db9495a10e30c292bcb3d20fe422492b5493a70a4b7c73c53e9917613849f45491a63222f2a47cadb0c8e2b72a46d2471179522e5fa875317ed522659d8b031e214dd696f9374a90f13843a98738a90b32fc6608fd5193246c29b3ccbb197a20049b35149a29222f2a41c8bd0a0a196c756548189c218dc895547f9d1639ea9bad38526e951f645f820d1b0742fc6c190509b17362c871547b8a3215a2a3cd42b1d5951de1069050a70f231408693869d83452436086351d8151d632c865b1ced4b4632792d0a8e7494c2038814a8e30b8c428546f9fe6117c42b546d884e10ac4618821117151ae45d820b027a3d02a34c08906e20c7a747c58b1d1d459e5ad942b16b1462e8c5916728ce2b428b3d16715d1519e56d8add159224545635465981a0b8c605536799764d9c65e5253a4a6518e41688c4a8c322f44338eac9c5b22f432b88690a1a452435d8eac9c2b38547168e76a8bf3fcc2268856a8bb14dc29c8e76a8b705f40bc88cea8b3205c4ac880ea8af22f4434864f1d7138de4628e37086e093ca2ac93321b5514e1ad823b1ac5502645e88690d8a1964a0454518c1a183c756544f998630f46598c5128064e2aa26cab522a622e45728ae724ca2b1c8ae544b99521f84655544986c6440aa23ce391cf53f3e45d8ef51f9d3a9e45d84e71d4d47ae45086d50a6247aaa22c8a11d661b54a21c5310d6d51066268c4f210e30c48d54f67906e3d9a7bcc7951ef150fe6fb854ea87b23142e4882f221944f66f0913ca8770d7c4675439a61e4f1a753c8bb0db63a9aa1bc5090aee153294dc7b5253550d60c1818b1e6944f677b913ca8672ffc8459358a2d72194782522b904248aa8b7d16f22d62cbc5988b271636245c58c54319186219c7ee542f9a8a352c767824906da0c7a782c85312c62162928d251117d4cce4618f9511a221bc88a5035a06a4cca751cea32665462675191889e2b3c547824eaf9d5e2ba28c5d16715d54cce999918a9df74ccc6514f9b9f36312462f4f039e0648c477d8bdea85b3c0c5ed53359e062f627cdcf9b26693bae6318eea9d8313647605253907a494aa15c6cb11794a3e94788c4a7f337ac9fc53299bce3f9c9059116a5eb4bd446153118a624c4283dc86920f53c8e45f847501023c8c6be8322a20b09fc16a91049da33b444624e97906a3a5a9bccff326f1)) (q (ReplayFast.packedGroup 6 0x2ad445c88bb15924994af65359917207dca9553c1aaae4f049ac562797d257e2b12c5c31f9d579e1b895e6ac473114623962186760d0c467561f85963a9489b552b917200dca95561d85963a9419455679cb6559ab0dc0df2445586662893dd28064e2c9a05617840a07c299fc8b9084a4cfab0acb511e2d524e65d94931979584e099813129e158461a29186ac1f00dcacd560d9d662052b05d49d1db335a49d554e795ca554a7e4c1951f9156fea368814a79f4f3cadf50e99976383c9ce83c51d4a0dac19452f9a4a602f413c92f9005e43a414b94e71db237047bd84410879475698191d4ac1304c4a6054f19d9e53c2b03c2b12691581610681f0ac07325c6188c3d230a4f744618c25236e30e4a018c971f7a4e2c65d8cbd24d24bcc1fe9601a6de4f4aaffc07f068a0c82af5c0bd2bd557f613d959aabf756bcafccbff2aad57de434865b10a557d601b9398abe722247b68ffaabe309eca36959aabdf0a94153907cabdb45747d855eb84e24be2af4cc45188e55cc1a1833b2729579e042831eabcb204c4ae8816abc7443c65e5393a15a4e4aaf0c8b917ea4c2c142828702ee431aaefcfb1161d57766d3831f2bb73d6c77055d994864bec8a555d78f9a1f2c7ef55d59f623c42ae9c2cb1e6a4002ae8cfaf2261573e6228c4724c6461aab0c5132ac1573677491a9a1423e5aa8ad5152351572e8a6905d2b93469ca6e91a8ab7f2ad445c95bf17fd5536432954cab8f3264ad755c597ae2fa28c3c7a7230d570e16594eeab7f2fd45fb9359057a1d24ab295beab8330e46e1cbff2aae30926dfcdbf1b8643126cad0171cf5387e2bb8e1f0ae556feadf905c9baf4ee46eb8dc31b2a50eaadfd5b32299559656d8add26aa3a1cab2533fa67e22e2ad7cc31185656baadecc3927a54006194832504864002addcb4d1e2956e67d88b0f16454d0e194949d268556de01a82b7052d56d6044947cab6728bc52192fb1e2556c601a8db8ab5f30f48c291b727ba500c8c6938b196656b666195aba0aa458aad4cfaf2576217c42c55a7a60a01ec19353f384de4fcaad2c29b11d20a62887c403080a39e296cccbb25b232f2a40d481117551066138c392882443c62655a383fe432aad0c5c727ed3bcea2e8e7709ca3bca971d127224a50ac97154eb8b4616eca75559f835238aa968c86925a151eeace91aa9c3722ec70d84e70f6a51ea9b9c8a1110e4dcaaced1a72351566e1b08292a81721a4a0555999fce551a826c8bd10ea4132acbcb2f2a062cc2acace8b1fdd564e43d8858ab2301fc06b83392259563ea3b88bea0cb0f1c832558d97ea483c5fb52838e0a4a0a8f5c65d23d5562e2e190c2aa73438c86f8ff32a71562638387490e71561e35488d0ab0b22e431985a9223538c67f79130a75b16bc9d652b7958e4adc45d50078f7622ec77a84e70db63e1480385131fce38c2ac1c8bd0a1a3a6a755c50d10ea3aaaac0ce4925413b4676888c4aaff17d42e193f6aafb00bc94e8163218d50f6386943caaf74c2c5ff55798f760dc495a52b7a2b24ada8ddc6f72375417e82f9162aaef540c73c55758f721ecc7ca5573a4c639e4ab8cc45067e311a95bcfb125ba4a5a95ad2b5256d4dbe6228c4724c64dbc7e952b18a064ac297ac8c31bd637bc2d692f4aadf230c37c9516aadb1bdcab5c70b222d55a637b8fdeaacf394c91855658c7e190c73d54238dee508aab1c47b08e22162ab0cdf11bde3fbc2b989412569557e385873c9c373f9c70d555d965e2ce294ccfef0a953b464468ed09c7b3a1c73d4e2f9c5e403471e9298a7d744c4a88953c9c3722ec27387b51c364faaa9ed53d0a95556e36495598d8623428adc64f11122152912cf5d117650ac99055418052550282cd05923514b8e8a490c4a4631cf44a087409d7f21d495651678c9a4ac29eac7491cf54be601790e905460a5aa32d1af28ca443e7d08c1a9f6b3ed488752e18d361a6491c87471cf552164628ca9195e52128b0d1611f2d503e0f993269b730a4c14b8db9281d3ef67de92e0a52f4a5c97c93d4a8cb519497c929722ce3afc91892e3244a456c62d52f39f7a4bca9a0cfbd26814b9e7de92e6a5df4a5c97c92eea35351948d45151a5f24a5c8a8517da8ca45f27ced4651f393a8697c8ea0a2af519497c929722ce455a82cd2f9252e4162789d2f9252e3c4a8a7d2f9252e453a8acd2f922b14cde97c9297266d3be697c92971df13c0697c8f009e0f4be47834fb1a52e3ec28a5d29725f2452a8b4d29722d13bf694b8efd15fe2c5a7bbcfbd1eed3e5e7de8f96aaaf519460a5555a52e2bf2aa9d29715f55546a328c16aa9f544430890b2aa9b1f347ef550faa1e0a6aaa5cfe7278d55267f78fad9f5a15baaa3c7b509ca1cdaaa2d0330e0e25043d9873d0e8e48e2aa1c70d2225550601d90e8a433383490c550fa53e543a9f9d43b27e5488634c92209a8700bc6a1553f8a1a1aec2988fef0a9e42aca88953da53e0a4aa1ec88d287954ee01794a2aa73452475652e58f6a4a8271dc8c50b7e42047c78e3b201942067198e411f1d3b2694b946525f23b248d4900f2101458e7de916325c94b66a498e8725b154de8a49114aa6b51b4865536da8da20849b688b8aa67524c86d538788ea4e1aa98c5a7286145568aa8f14aa5b22e401b952caa5f219ca05552d917203c4a95c4252165) (q (ReplayFast.packedGroup 6 0xd84afe95ef2c1e54046e08273117207dc9298dd30926546c1a98355087e203c23d84412a3a4664a9695dd244b021c9815113918a1c1cab39112aa9b55341aa8353124e09bc24688bd09263ce4afb8fe710d2214c77792d1117e546c23d95a91172494c9128089041a51f4a3490bf064a369c7ad8d7d286e48c2912d2250f561ea45e68ab52672462c77f955516062c448b78b451d8e45cc9688a2f1e125134aa9931d16a23c5c99a954d04de2f845f69175117a2c6c5868b2329c255448be835506a6249c1399253118a124c2468f392bee3f9c4078f6b117e21a4a8d847b110221ec42984891ba6143467a88b918b256a46188ccb2caa52245a68f1517aa2fa4b1f87ab0f52494c407850d118a1dd4b2192531b8257ec21f8e8d088258748cc8f5b1b4a3b82b21cbf52a022ffca8895572c864a94297956b1c2958fe60d8c29187a4614b1f8be1179a28bc784944d2aa62c34591965529122d3478a8bd517d21eac3d492531fce203c28688c51b8257ec21f963d0af611046fc91991cee57743858e9f0102445c918941d0ee2571ab1fcbf52a022ffca8895572c8630948db92a51872500c2978e151d461c2cab6911719321dc49c58c472c7d4896aa6835506a6249c13788b924a62314249848d117a3ce4afb8fe7101e547443488531dde4b4445f951b08f61434ad492250e1648c49238089041a51f485f83251b4e35f4a1b5247a4a6231424688bd09263ce4afb8fe71ed65534137880f10d2214c45c951d0a1a489438592311cce55b464c9283179a2ad499c918b1dfe55545818b1122de2d14763917325a228bc784944d2aa64c745a88f17266a2f845f6917516362c3459194e12aa245f41aa8353124e09cc244951b11fa374c67a8c592b5232a46658a43248e2d3478a8bd517d24b044a4914524a6231440788b92a3a4894385923105821d34821514597ea54045ff95112aae3ff47ae95af28561b0c65d8cbd25d23e44400914524a6231440788b92a3a48943859231117e11ec45d843b2c6a11043d99199232e410caee8ddb05820cb4040950121e200d40735145a28a409aae3c6a72211590e65488c519964c6cb2195c6a86f402473c80352a014b062868a2f1952231445c92c1273658dcaab95af197632f47cf8405100250dc81f80392a01553645c9253118a124c24688bd1e7257dc7f3880f2a3a3dac434951b110221ec42984891ba62f345a292d1156a4ce48c5955516062c445178f09289a554c98e8b511e2e4cd458d8b0d1646143467a8c592b52109477f916f1d8e45cc45f954d06e20d341b682932b4a2f84a888dc117da3ff48ba94e12a9e55443d4917d2c79553645c9253118a124c24688bd1e7257dc7f3880f2a3a3dac43488531dde4b4445f951b08f6220443d84891ba62f345a28ab52672462caaa8b03162228bc784944d2aa64c745a88f17266a2c6c5868b230a1a33d462c95a9084a3bfc8b78ec722e65534165834f18360a4cad29511005e37041528ffd1d9e2f845f6917529c23e74aa8954f0f5258f4a3b81071176139c9d896350e16157c84893eb2ca1553645c9253118a124c24688bd1e7257dc7f3880f2a3a3dac43488531dde4b4445f951b08f6122447e8dd30a1a33d462c95a9084a2d1458194ef06b20d8c1ad94491e4255349128c991d061c2c73088b9084a0aaca6595eb065253c4a15834301e2375c0f84e61a46239848218089041a51f485f83251b4e4c9c6be83431cf207ccad8563d97c214347fe880f145e3c24a269553161a2c8c5e68ca9118a332c521965529122d3478a8bd517d257ec74692a50a5e3854385956d2462326416090d71f5258f2afdcca9118a332c907931b2c862fdc64c95faaa9f203c9128f5d0e161b0c9079230a087494c462880f11725474912870b24623a0c5e68ab52672462caaa8b11145e3c24a269553263a2d4478b933516362c345918eff22de3b1c8b988bf1952332c5219247169a3c545ea904317de55448ba917d2a9e4c84a1581f31c1a5962aa7ca4324a648c473388b9118a203ca8e847b145e10946548ccb117610ec273844125f24664aee80871cea03c4aa7942b03e64864b2c554f91721094aa7931f1ffa1b0c7c856599f524e6cb1ed63d2b5d595e5978b312aef0724abb55a9892656a2b2aca2f156a22e452192fb252d594e46287f30e0e444aad4c8c3118a22f443488b924a6123442988592bee3ce44408fe7295255b4904880f2762207ca3a951d117637e470093212a0a50acad49130aca33ebc7c887a90a99489632d9475276237e4912559f8252567aa7dc37129f5593e1b89376a99709bc15294cb2b4a54441b18f5cac9b00bc14b564ba9164e6a822cdf31bda37c498a563196362ce4a4496312735491e58d8ab511722ce4a449247208a4a5ab24cb2f16624e6c0e681c9210556b665992e72326327464c8fd52b59591e5978b31039a072478e55f1902a57c440755a382f2568ab22cefb1965590e65d8cbd0ffa399446852d1918a22f49688869091e456ab20cbf50e9a2fda8a6d5d5229958fea6992e6ac7b58dcaab55a18c965682b1dd0df126a4382b1cd24b261558de55a88b9299241748a68f1125f64a5a9eacbf517ee522c9ea56359dea58ce3859306ac6349647d854c9979a5322b17cf5b29a158b64009600ac5757fc73c53eb8a1a15ec36193eaac53) (ReplayFast.packedGroup 6 0x2ce48aa4f979f2e53da78ace0b0a9d45468a88f14ab331c34acc519d8b8a451aac3cb2f16623ffcac34fb19f623c32a0bcf112aca3ec2a6dd3d129b537365819336a2133fbc88450c19fce4302850d0552141430638692e4aad707940f59050a08f411c77555c7a18a238c8634f0b9e16554a92ec36d24b95136a269552a3ef3004aab54db993a3bec97352d1a5a21234aee88bca9ab53548df52f984163a6485e81cf038a233aaa5d54b1d65584e3e795e4a7c30e1caee4dd3917207dc098952ca9932f54b1352c183464cba7cbd5ef1671371e6e78dc7119d4b4696888b9091a3e5c96088c3084a22f4286886911fa124ca6488bb1ba6583c1aa835327c2547484c4dd391724b447cb88fd1ba64b04461941b084a22f428688692c264a140ed81e7249a00bc94e8293052e432c6c384e902ce0d341ad9449069e4be404494db23ed584e45c92d1091a3e5c24988fd2582230ca0d84752c262424095820b02ce5304ae39051010e55aab09c8b925a2123496088c3117a124c79c941b2c264ed473f9322ac2722e49688f97091a4b0446184930912506c23a94c12b8e584c1aa835304f24c0ca7880871fae0f2c1ec83c5226e430487182ef1afa3734a0b919d283d584e968848d1f2e22e496084931186584cae38b1b298223f42448dd3084a11d477f8089041a51dc83293e703e20f3487190df03e637249e34eff956a4ce48c58eff2aaa2c0c588916f168a3b1c5e69173145e3c24a269553161a41fc5a88f17266a2f845f69175117a2c8ca70955122fa2b1c24688b925a23e5c2498f3911fa374c96088c32836109462c850d08ea21a467a92531996595427394f725f22d3473a8ecf1e2a39fc0438bd51fce2fa49928363069a0d6c790831f2c960f6caab8cab2c7d4c9614983572a221eec99292431c8a52d29f0c8b9084a583c9428361006e54040fb95fb2732361c043923523ed532647e941b1172109409594c9250a076c926802f27c24a72a64c20b117204ac48488fd0912374ca0d842508ea53040f8942b03e653248289521010e4c0c73a802f2afa36e48a49246a7c3058c8655247839e4032a64c8bd0c9e21543409126a3ef3b6489b519da33a11a29e3c14f1b71571e45e88691e093b9e7ad8ee6a5834b045f095c7091a22e49688f9718b211d467a8b45160622f4929933d09263bbc32d86591fce203c40b951d28da4f1c8fb941b0f9a5304a64835304f24c0ca7880871eb60f6488b9051248e4f82a64c8bd091a22e49688f9724a6124c99e86590cb63f9c40b8b03168a33d462c95c725822f8423a880f28da4f1c8fb87cd29922ad499c918b1dfe5554588916f1d8e2f348b98a2f1e125134aa9931d16a23c5c99a8bed22ea2c6c5868b2329c255448be951d1dde5304a0d8f7d0a1a594447e84891ba621a46188ccb2b4a0a4c6e0802f1d9e0d5c3dd837106d6290cb2a90d725f653dc5a68f1517aa58dcaab8c2b187a46148db94031d464d0477d93d12882490c89ac8bb159249947645243852600bc9218f5b2969490ea788e751d9e0d3492180871fae358cad28753064644d48c382ef1f5553261b1835b297d4f1e45c951d267a196432d8fe703ee541401b83612c1e4e6445d8d8705220d541a99247278e3d6cb05d60b065147de64b88b90a1a5944655925309264cf432c865b1fce205ca36880f2a3a3bbc2448dd316362ad499c918b1dfe5554588916f1d8e2f348b98ccb145e3c24a269553161a4c745918b511e2e4cd45f6917529c255448be91f724ca4844521965525f653dc5a68f1517aa2fa4a64933d1dde11d4484820b20a23a7c90888b90a1a594465592530926196432d8fe7102e51b4407951d0912374c66592470c42187c9e38f711eb61cc4ad49602a9932b2499b905d2992555cad790e92c0547de55a933923163bfcaaa8b1122de3b1c8b98a2f1e125134aa9931d16a23c5c99a8bed22ea2c6c5868b2329c255448be925309264cf432c865b1fce205ca3688b9101e547477784891ba611d466588bb158e491c8ae93c723ee58c47ad8b4d1e2a2f545f496032aae2ffcb2593c527920224a3e90d7286543a61e28cbaac07325c23a8c2b2b5e580c65d8cbd18360f1c1fd82cb21d2543419994b2ac972ffcb2593cea0870b2c8a2c35b06ad59469298493267a196432d8fe7102e207c904880f10d2546cab6924728ea22ec7008df92a0a4a94b2852c191724b4445e8437054e0a9445d95a506c60d6ca5f86f7248f4cf4249865b0cb257ae7f393b0ac270db41278475084a506cb0994c12bd653c2ae3c8bd0c9e4662b1ec8b903ee04ac7e39260aad739d4770d303253944ce1239132abf722e421281f72c1e54b498156439fde40642a64f97917a22fc3279198ac3345fc61e9618a29b091c73c50078a2e401aa56ceb72959589645d86db2c493e1636d8f84a5a744cc19492d30f763dc272ecfb11d1639749aa543397fe50cc985905d24964532850cfa31dd23ddc8508f0f1f2e3c62b1fc8c319323df4ad750dd86d6233a871c8c321c6240c86e4d43816a350a9cad3951cf150de8a490c89c5704a471555dd9142502a8ccc493091a21a442955efa1122c6aaa6d14d20b940f665d8cbd1f3e1014201903ca19b480486691491fb956a6aab8bf717fd4b4696888bd11421234a0552d1917a21a496888bf117256a4212954d006e))))) (q (q (q (ReplayFast.packedGroup 6 0x82406a90baa15b0dcc8564fb79f6e41bc020966cad8735f46b981be9fd720b4a2c4db997aa36e48c24d9d846636747f54d5da0de357476156c1921a433ab5fc33321e951364108037117149e693c944c9db3531476c90f2ad7b230c2d7886723e150168778df7280a22f2b5dc86710a95ae64608367006652eab5bc5af10ce418ab5ac9630d0240aa8c2cc3f230a4f748c691951eee458482a8cc319664e2ca0196b39f423142954c82725515ac6898854f0a9237dc94f9118ad5f51f473c55ed958e22ec45c8ab3214e57b2ac2c6c52b095ab67ad870d06454d266d29348ad5723041b28463047643cab54cf4120de357494756a7918639e411b8f42ad4b452cadd56a39bee4a5445e56a1989e4f42b4fcd8d1ff15a7645f8089240d4da69b488bcaa1f41f4a8750e79176470c73c810321cd5a6e0868217037d5a668e1906ea68f16bca1856939aea5a4a9cac343272948f68e5926ea14305dc080906ea98f531c4614feda98a3fb2a42cca9193e32bca428cc521413886710923d1cf547ee8fd9347269535de6bb8d6d064935ee6bd8d6f06493d1673a8f4528034cb4a00566b917604acb35538991824e2487b5693918235f49c49692a4f3459445d8ac915a249e292bcb0d263a2ca492b56979d52172482856959aa6353403f8f3506494eb645e86c527595a4e6be8d7521ed5a4611d8300ad1f3b3c9a84ef39fce3bca7cbc36d049e52728a5cf0922ca2b44a738b0f22963e5c45e55a3ab4622e29c3c8c5049a0e3c9c3568d9986458e82a9162ad1720844084f3f917e1b5479f5689997632f493483fd26dd368e65487dd195545568a79154a66f2c6c99b55c7ab8e22e28b1c8a122c549fe1918f5b105a3e3a9aacadb15ba4d5445c90a7117649fc6d15097917e040484b53578cba4d5ab43c889265222fc0448da69acb48046c38d64a6ff0b94174937f2d0b0c943dd87369b0336046c690bca9fb22e479a91cb29f95a0e38687b50e6d5a0646291f51f8959fe244848b119d59f616b9470acf722242898694acf322f443391249d2741ac74951939956464c462567790ca214ab3ac8bf021a37d2901c6d72405362e6c590fca493214c42c8eef249159ce0429050aa9f021caa7566991862084b3456719f3a45fab37c24505620abab36c1011cf159aea2d906eacd3230c2d587f520214876101921caccf45248e456658dee4eba826c50d2099598e32b886910a559863858de4acbf15c44a5856aa8871afca214da3830a39e26d6cdad1b453c9e10b8f26acbb230cb2dc8211fb94c7e1fc83f5119d368e6d190daa15b42b41ab5219a7a25704626520da41a0d5ab2cc1c125d956c673c8f1d00820aba749ce9311a1522e0a0948a9baf04040df5279a4f2532e95794e69cc31354898554f917e11c40869050a4f72c349d3d3a72b7549e68a994e724f2554a890c5bb2241522e09c8e749c4f21d42d3850d0d7619ba702ce051c4e4c3a8bbcbe122f645dc5fa8bf729162fb43a4933524f6376e59c8f16ac533c447849628a32f51b4af251d5a3aa39d2b1ac69b2059555e99a9556a79f1d6ca2256039e12580a95ac6d52569543632e88891cb150ce6a78d4d1aa24982874cc032aa156be60d91aaa8cb544c84488bca2af455ca324f13917a3c4c8449512ac07454ca7355f5abea22e2a3cd20126ba51e2970c74525c156a66f48fd2a30f0d84a14555daaba31429a0cfe71c921cdab26c2712c994ea6add8b0d275158de4449060aca31c249725247aaca3b226dccbe91b853c6604291369eef3ddc78c557d8d3e4b8a8a8c4e90e7158feb1f88bca4bf22e4ab995e924bd4dde16f9376abdf145c2b45155a2aa57bc8a854b58d763a62a34cf5b0e1a51a29bbc37126ed4e5619f93949dd731347754e45a85a2fb2921cc4f1dd558fe28686bb1c714dde2399376aa8723144439542ac974d7475653259b0e40faaaed05d187958c6b18955cacab4ea4add54e18c7618f44684eab917a194c35d8eaa9b7b36f446753c79e0e4572aabcbed20bb300caaa517d8c92525a781d5f923ee522c8d3939b2a254a6e27386db25354e561a2833b272956ae64f8caf198a41547d18f771e3246a47748cbf19823df464b91b0a91330fc6284e5d95b6066456e5631963622fcb188e5d291136d61ac83571b6a56929baccbb26ea32f28c9cefb25e632cc7be8cc3232656aa876c5ad21d949be460836724dd50e66f08de7287147ae35f91eaa9d7194ca755171a2e23c0a763cec71e0545ce8b891729e1f3b1c8b94f779eee3c3aaa8d55122f93856aa88c2aaaab55446144eaf9d5e55528c5d18b2aa93c5e5a98f16aaa72b9caa9532988ee2314447847b117d4b8e75c92e2a94f4df4a53523ba8ea48ea8ddc755237553b6a7688b8a70f4e1c462513d9bba44f29fccdef27f137966f293289d2b1b2474a559f871a567aabfc64b2afd459e28091669d1f1ea47475473a8da51ca882c38922093d467a888c4a8430b34a104edb89d23b6a772d1491dc93b7e8a48edea88351049394edd9ada35ac76e4e019c0238526a1c1331a8537366e6905cac7758ec461553b84f254eaabdd57b2aad419646285c71da14a0601a9280a7971eac9e55477825a04a473a5337a66e4172a9dc12d2a75578eaf18cba9d2b1eac74a4eff85725692a0fd0511ae242e2a1ed43d1189543ea878296a9ef) (ReplayFast.packedGroup 6 0x15f43d98570a56f4adc7885529aa5222fabc3c8bf010235c485f5785aeb622ea6c6cd8d11715d8e9949762af070724b8a4fbf918a3e547df578184f651b42068ff6aa6354c4461577f884a17c445c517996362c8a8bad17522f2403c5f6577da8da361a8aecf0922b95dee28d87b50ae958c6b1895baa3f32b44a73545da8ba57bc73b50b7a16e230a98fc8c11d4a4deaadad5b5117d49d62f89075205e230ca369274a51f3574947906ea8c7091ca314f49919e3d243fb931f11894b4e194832325a61eec8fc88beaef3221c3ab885aaeef080410788cea98f531c98156a9a0b65aa2bbac8c30b5a390435586a52636418a791d07707a63c8a781cb2716795aa6b548f029ae335c46be8324aee74124873510b918a20bc885577191425dc271ed48f1c795b3e16596ceaee33accb9c576fa9ba57e2a58c8c11e6a52c4a5d54b5917a195ca5a576d9abe3d8ab7ec3cf2df95dae7c888d110ba216abb4d5891fdd52de98d94b6aecf20847c357658ada15c474f9508aec72224ac7576191725bc4adf90b2aebf1fd42df8f88aebb4ca42398856aeb704040bb9036aeb33a2c6ab8d5111820b2c1ad8235297641cc45e8df71fe61aec71c8ead1fde4524b7891c4aeaf22fc0409051117a4ca423996c8aeab45248e25753845e4752862c04102f605d26c6c03502f6432a6c4cd891b1a4312ba8c10d09d25d1c7a0880ea6e354dc9b88eb128da4712ba7d74f1175389671291149c0f381c3a0574f886e3b0aba6c8bd0cae40aaba5c7b5244d5d26a36944d05255d1e27492530c4a3b0a85bceb112a242daba2cb0322a95d0e2fe95a0ae83414485c8d7123855cfe45d90371ae6470ab9ec2352b4952de46188752ade52dc808573ba8b64ee2b9ccfe72dfd574e1b695d2a8bf4ca4a2f5737a9ae3fe2b9ac0f721c1510e2f89442a737494ca2c573191721094b985083aa0e420c9cd5731ae6222e29c4c8c11e6a4e22b99c5f7105e203ab98d1d323963cd401a9200ae5f22ec0bd92011ab63e9ab96d46d08322052b95cff308be3ecaa94c1012a515ca61b38037238154f6b78953cae4f544430590b2ac3722ec0bd961aae4b08ec83851ff91820b2c8ff5595ab2a39e29d1c035274543667ad90d8a1f3482c11d8eb0a327500c9e88ea32325421656e8adb165e2cc4acb86af21095afe460806f2d7d4e6673c91c300624e62aa7d54f117d48f691e90caa69b23047f98867269a43e2b91d20b0476230c8f39114ad53403cafc548b97d25be6afc96f917ed3716acb8dc4ad1b32cc8c7968ca70f22ec462810d08664e1c040948b2d514cbe23a932eae4345242d2952aaa1f1434a87571f810e59d2a03d4070eb21d6ca3a86591cfa408a6e2d089273622fc74295071cf15006055802d280140de45d906f11da3d8a6b3cd671b6240dc6e24d6f9ade35e485e4e3da4d638f49aa571d8bd65c6e4178814ae3317ac74e85f11176082c0f84dbd8bd63d326e2cdc51b793ad645c812b2be93ee67dc8e851d695c5e1b89042ae2b22f4434850d224d37466cb8dc91ba2233a9f6c79d27d95c4e123832f06455c46a6b81031cf15c3e460835d26195c36461823907de54e2b85c2cf10a559de3ac9676ae13219c7d956cb9fa25b2ab83cdf71d315abe99488892d0e5a54b57570582ee03dc0af57039fe6113c42b51f1918616bc41091f0aa8723144169542ae035b6c98556ff905a203a6f0cde11bba414e4169052adfb0f5c7615347a68e230ab7dc8872826258442856f9abf23c0c3a48bf4a23716a4322911aadef4f447d08c4ca3771ca48dd56cb918639e47f296caadeb11d4a784f8b90723e2a80fc75b203d3e2e3dc8f8aade73d6c3869110ade354442a756ef917203dc0bb95c6addb4c3ca0552979eca3fd295bcf09256d4bbe977929711715bae12796d8add351249058292adcf22e40178d86a5f34be445f4eaf9d5e2b6c8c59339156a2acc4898adcadcb22f445f869f03a15b8e45d88b9025e1802b70c8c508ee2242a42c8c106b61eba6cec8c105a61d82771d5111dc5389e3298e269b4336846ce514b91864d747ee887511794f3e32e93ce9f6f3edc45d5155a2aa22f28eacecf23a9511632e94449de73acc7794ef99df2452aa00cd4528015a9677c96a4a623195c98855999bba5662b5bd6b711855a1e4439686ab0b561445c50a1a14222ea901c5312405465e20d9196ab5756aca42517d8daa45f2adfc41b2b7d4dce3ab9372adbf494c21f5331872a06a49984fb390ae25b4429522f850248ba75aceb5188958761ad91cea1bb4374b0e4de79bc2379c4438fb2adbb35446a69354adb7355c6a99354adb311d419052959bee21a43279294a04b17ac81256d7917604ac97555099d6e1b5482856cd810e5b3487550699fe621a483488c112665422b6ac0c121653cee929882d118a11d479d56d3a4a6433ab68c8c508ea3f1ab67cf3522215b361768324abdb00d4af651c5a38a22e286ac8bd0b5e51d43629460abdb0adc8f952b7a56e57b2a6bd06f1aba535a938c8bf041649c2988c8a12621417e65f8cf520bd436646290d9121643526b6cd751ada42f26b9cd7d1ae642f2b65c23921c53ad662392631d695b2632b886710ad5b1e45e88672559586e0208f32a09322ec1099048a447488cb0d80db1fc95b16460835d00da4462aa3c72b2a8d56664169598acdb)) (q (ReplayFast.packedGroup 6 0x43cc9bd90f71bee4a7c35d8546b0333cd4165832ab02f231473a91c721f605947a85815918a0e1c7e3579195b62b7472e979126a9604ebe38b0524ad604645f8f1d2fee4bb2c07c8bd0cae5192c06d5132f8637327efd29f06b63f7ac05cbd720b560269aa95deb00f1eec39c54d985a25362c02d2fb1e2159be21b804906e659ba89cca4322725fcaa20cc312881600e87497f92aa15ffe46283f12ffd6006784978d15695ffe08290daaffb08ec13c939eaf172b1cbc557fba0ba5554bfcd00f17d15fde040846d039642fabfac2b1046e0a5abf9d5df25ba454a7a2d0772e6d54ce3ee9532ad4f3c144298eef2421554eaa988c505962304b538f451172124424988bd2812196c41697f19fce51627a2c2df2aa62314b538eef05ba0b8424980b905c622f432794bd117e5d8c0838f44afdf08dcad256a785be0b2c46082e30926214c43488bca8cf54447ae5553aaa60b2c46082e3233222f2aa9ceef2422193c45e4f099e12539caa9946722b93ef660d88c119563ef27e5cfcb2d4d5b06b6088baafd72c0cbf588bcafdb3ec4bf5d4df2b76422458d95d4afd34d6cb25547991721094a3c5463a8c6436abd0d7a12385572e6e295caafcf50acbaa57e5818614c42bf8facafc74c6435486b10e8a23427b6c8891ed93ee69e88fb918995f8652192fb22b15f7ea7392af1e0d56b677d95ad25e55f761b6826f20855f6e9269718a0d741ac7c88856afb357549578f10aba705ec0bb95d2afaf230416592d4a267470c89997d5a3860cdc19e945aafa7230443a9106afa35d4c98e50839606595c93d5101840e070c03e90bea04f3cd4a598e78a45b4574aea56c3ad865c42970d2e124413ffea1a906f1e66040c01f8f34af935f24462535fa6be4cc2bd2cbcd20ba55549858be92db6541c5ea95df274d3c1e78394e72aa6519c9e3578baf9a2b44aa9978d156a4f1ab01c8b91566429cb0157a7a2a6577c55a90a72f4e2aca8b4d1692f155f3e786975322de5f1cbe7548d9e1a5d4c8b7931d2f9d5d666aa9758ad5f221cb574ea1af9a3a82aaacc052aa938566028e14aaa33014aa8517598063852a16d42d22e93686a168beea66b4cd48ba4f1796763c5aaddcb3b2b753abe7578b10ae8b3abc5894efd9d5e3bf28c5d18b16215d4e8c58b129e1b462c77e52efa5de3c32788d2ef1e21454e9778b0e9e133c248a951659e124592783cf0722a55d46ba888baa4ff49fc4624d499a925d4a9ccc12b27313be677c9744a70f021c9c35711ae2222ea6cfcd9f1b414f3e3ac93cea9834ed4a60572fae5e22e2834d0691185455677c9154af3b179cbce53e7917e02249f35481a90222eab93d1492e4d5d7ebaf88c4a69b21a49a6540184e25002b4ed3292d394cde0949336a7270b849c952b18eb64ac2acccddf2b3152466f59490a4f34c3c8cc5203979a480a826cad12f86539abe5c8a12a5d5e2e8b7978aaf9f5854763578baf163b1a901c8bd24063c3c5a291732f9e2ad499c918b16062c4492b93111e15480ebe78ab52672462c77e916f16062c42be7d7cf231645947838a431d5e2b1c0509339156607dc01b8ac906c2528c45e8b0322d2124c90184932f95480e5a28f471e1e20dc2f595bf24063bbc45e86c5250a4934149822f0462230482688c2a40722fc58c908922d95f3e77e8b03162245bc7879173168a495cbe788a116895f3e8f588bf16362c9c45e8b3d0cae5f3c45e86570922480c83a88c30be2195c93c97c329ce565ca83836115922b4499c8ab3288600dc0fb812b084a1b642ac8567291a09ecbd2548d96622cbc35786a92b2e52347ff902f28b21824308922d24a6409c824910121055f3e90188baaf4b4e3c8e097a502bd44f6395913ca4f3290c9018f0724f1528e016813b04f2528abe6cf0722c95f2e32b9202a0eb228483a513d89ca44f2be4c10d1c6d5f1e45f8b1921123c0abe2c06f01855f0eacb96dd291e420ab82c4252e095f067b29300a6af22849ab57bf992e1f3c64c55e9abd206440c99622af7b50646d68290aa9f1164aa791c6af7748d473c560b9b4a582abdcd07723855ede6fc9738a66f04248a05465917a14349b4514fa29e5192aa1cbe117d24f029b0c5c526c1443e7f2910f2a8541e646182e30eae41e47f65465a8ca4cdabdac23b273d5ece4608367269e4464905823b275d427640e909caf575eac9e85383a7062302bd8c27b2e2d4e0e1979382af5f5e1c73c57ad80d601e416c81a327c55eae61892729e9f38447a75365917a4d749b24e079c0e1cdabd4ccbb197a200c9c28adb15ba5b7471e92d91172190cbd3d26511754f069e095f89da33aa408481071da222fa8d3c8bd28125bb28fbd5f923ee403c8d357a59c5a23027a2ce75005e3d12958c66125613a463f78e90af4737dc75c57a186920d1ca2d53e98f7653ba9c9cd491a8e4e4aa60d24d298239d27b6cf6d10a14af695e854ca90352044a993e8af3f354c6a688c106b64c32bcec5c31e794a5694a81be9b8f44648778dbb1b8d5e6e13d8356a92337cca485799988a1e846235797a4a610cc4075795aa7639d2b60d6c11d855e4e1eb9050af23067c982568da7165a32bc7cd7d1aea43bab28cfe72ca159ce994888b2ce53d1e0958f46af1b22ec56390a723f15e2e92b9614aeb722ec095975a9c6b4ca422988509c7f38fc71a911caf13) (ReplayFast.packedGroup 6 0x19546ee8e7f1bc60d6c46297410d7613a410597631dca19546ee8de3118a123494b57638596123445086b723da5bb4310813f117242a424881eb0912078424588fd105a5d8c45c813f059622fc105823b2efe57ecb988d8d20e23fcca2f84611d5a45249dc975928b639e41b59786aec7230cbe596c910ce384c994887b11025d8c7d684df0aee15f42bd91e72636579483190f925ea09ec8a493151fde36d4ad293b91d523a2c6b4817d20055d8eb8b9763020e4c0a94bc8a1252d3b96772835b118a12349ab950d114242c41718ff310ce230c11d90f3105a14c4462950d10ce230c44488a126ae1924ba086bb09d247b435b88b90c423acc09f91b91d525cc48e581d71ec541964629065252d40b6910902c9dcb14c445f88c52e821aec274848d0cae228410591ed0d6e22e46ff86210bfa3acc09f984b215207ac24881e1105a3f9c38595e5232e363477296c92412207c433932910f62204c0a894109be4aec2b7901b1f1241147104ee59e6a0784165835b0d76230c11d92b920e63fcc7568e3922923b94b938d9926b216dc2a391a11cbe39bca42581585960dc404496ae9c431f1c7104dd7865e3cd4abb8dd6b08f61148448ddab083290c9e38b032ba96116aef98449c532c8c9f657418d6660aaa3bc8bf1cea51dc08397411ec53b4e46296fb1da638a47b2543f8bfa4a5a816d02d1cf551ceafc8e14a237446c45c575185b25302c16c2773059555e3979556afe33cf4bf851d984e64762840cca9231a458c6618cb32716500c6288c3d1c2a57e498585ad21014eaea2993ab2b493c5e9859514b08b2c6c59198451e2d36e60178294a7db537cbe197eab0872c6cc2188be9e672f347994f4197aa4612bfdcb1b117e2f34a7997a52ff649acbf58bd4aba720b4bf84f33ae02522c93595d4ae032f345f4948b2bf25c04aea568dabbe5a32ba3d5df1f614e063b590aaab5b416c8fb5081a10219e2c15d82b2b5a22e409586b53056252c2aa86d5091a4e0460e862315923bf42b38a432f9a2b44bef974522de5f445e6917316365f2c46095ad1172499455a93c72bbe2c8c45f84df09d2316467a88a12e125d1c2728f3302f659246ed93351f3a219cbae95d317c253cc416885710f63f5436686d92b7e3d042488f4b27da32a4665881f192e2c0cac695d520ba53dc6dc4f33905a3adc4a58f331ec6103c75486b51172228435d880f2b7e4fdc0f08f4f20da432abb3c8b920da592aba3c8c50d6a3d0627486231d6e3e9c24686d5117e3d04c15810d2e8e5d9c45c817b21523b0c4a5938111820d6cbe582e311425d44a3981eb03c209ec83b91c329764e3c05f9758a703228471384e52dd941b601b96f0a1273a2c8494e8f9fe641ca6ccc8b9084a07840f693592de242cabe4c8c508ea5f22c15c4e50c461b5445f85610aaa252c46188a11d6e13a4c1594251b323a3c46188a1284a20b489f8e2d20da1aec9c0506da0da17f4759930f2dda1c2c6f28455089e43f2747c8c11d1e230411d835b1142509441686bb0be212440f6982d306a42a4a1f803506b64702a1fd60f287e4c32747c6b527d9366646188a109d2188c2aa85650ace290c272982b284a20b426f8ac91dfa5f3456897df2e8a45bc5e686d52fa245cc36686d91932316445c8ab30be236649e381ef091a12447a58ca919ea332cb7f982d213a208c397873520d62fdc5f0917b1d1e230460e98411f4208ec82194531f3a611c81e94f320ba46049ee918d22c6330c659938b2806314461e8c312e560c2c83853ed84760d6c16588a10d7612440f081ed305a5cc4b07829325725bc2747d84b1d1e4fb4a758e7ab0571b544a588c31d6e23146cc982b117e231408688b92d82494c23a88a120da17f409796ed1f4e115cc0a97b8b057230446188b9084a22fc23a810d283607ac0f081ed2ad64cdc83b972f010e60aca57506d9c5a143445086bb03c207b49ac97609b331b5445f8475021a506c75b86bb03d6122c0f684892ad654847d38ec3010e3664217938111820b2c1ad823b286a4ae48798ff308c241b4467827906d653ba9c0c50d10d219bc2d29278a1631234858506da3ea39d4836938121f551eea3d91aea71305ec46091cb21e64e2411a9839238556b624890749d573aac7568fe72c2546166d097fab0872c0c90d9842ad6733d460e88c1184a30fcb5991852806326475195ad2e125eaac25d30f2cc561263ad9662b08f2c6c59188bf1bb63c5cbe1984596065752c21d7eb2f86537ac20cb03161960fe7f29288ad6302fcb58583d905a4eeaaabc73517ee2f84aab583b917e0204a818d6f225960e645f84731ad960de460823b08be43cac1ac6111f0d60ce8548f34adab00dcb6a574da2465d346fb934eb0630f6c1ee96c0b05f22ec09591cb1f4d43de35d90f725863fcc893582d84f620b4407582ba6065872c14d25328b24b42bf3c8bd10ea3a6475c97e72249464e62c9192aa3b547420a880eb04f102ca36902eb04b3c44a898bcd2b3a5c047644e1f9e42387c73d5823958e22ecbc591592fe560862468ffaa2f322f4581864f161a45e2c0fd59d2a0e565ca7155cb988a311c9318daf0f4e1e8cae555159b8a54527dccfb919395a3659197ea9f7b32ac8ba8fbd187a3e848c08c5127ba500cb46581d988a311c931959d0f4e5372c0dc23b05393c9e79388bea1ef))) (q (q (ReplayFast.packedGroup 6 0x22e409598372d555866a1697b91f3a5862c26c8c1047622e4212837105965cc46c691d3309a41c2a21c6bb117e4f3c32b9198b0570b7c1718f04a19b376ca795535aa6a4332aa5c5fd2a95364e5eb8be927815c160fb80372e094cde99b81ef1b265f744605337a66e20b426f89411142195cc1594970d7614c409f9443117217f46fe8ddd262213a496a820b021a11d48548fa730625bf4761817b0792424c32b94970d7614c409f820b1f4e05ec854847506c21234b7688c1059660bca9594b1272252cc1918df71cf23a7c71c9548a127364c84988c104f6249c165982f232e52c4a5991431bee39e470e970ca5ab228432b982b292e04fca2188b91bba4c4427488bf2162123446094852a1a0d6c4618ff304764b5483896ab03ae60baaa4ce8b2a9154ae165837129994cde99b952b212654ac6c9865730562284a4b813f2886589c5e68ddd1142195cc159443292e04fc0f7952b1b264cdc8dc8c9726222b2478597451172499455a8a2f22ba577c83f8efd22de2c64591984722e222fc84488c11f42307465584df09d230c48bb8f9d22fe07942468fa702f63164b8b92d927ba56cc8c694f722c65ee491b5627a372230a849c8a10cae60aca218d93292e04fc84988a10cae60aca2188b909d24c44a4b86bb0a6204fc6ee820b1f4e05ec0868ec31b262304c1790a908ea25040f7929d0596137c4338e1d2f5a52ccb13824d079649549268e750286472292ac8a10cae60aca4b813f09d207bca2188b9253a17f492a8fe7091a1404b6486812969495632b982b1282495443388a10a62082ca4b86bb027e13a49888ddd021a3b0ca2188b92d82364c460982f1f4e11d416584df102e51b440f975923860204bd694b3294e09341e592e1249a599c73a5093a372230a70ec8c106b60b2ca5d8e791bee3a2c9668e391c39589ebab94b3049a4932b33d66720554bc697894f72c4d46e6460835b11420784b5553379bba228429893370416195cc159497027e13a4988810d288622e47d396c12a56364c460982f08ea09ec40b946d03c2230416588b92eb2470c1a9808106494cde5e688a10cae377427493113056510ca4b813f09be54ac6c988bf266e230c433949b192e2b2478597451172499455a8a2f22ba577c83f8efd22de2c64591984722e2422446082cb1f4230746558c3122ee3e748bf81e506a612347d38c5902f605dc9ee92d9299a4634ad991b922c54cde49388c1059622e435d865704765aac0eb81dd1f4e60bc99b817b02ee4ae47bf907126063fcc03590931cf15aae460823b1172109416585310d76195cbac97311b1a474c95c96ab1efe41c473c8ff308c2517c7568d7722920dbc1b5973a9b271aec32b982b1142525c2fe8dfd261e4e32a95d52b1b2623041658657305614c44509443117207dc35d894103de525c09f8ddd262213a4a9688c310ce3ef4105810d091a3e9cc178ec32d9249bc21a90432e2e373c0f5836b28b63724a90868d0d0215bc2a091269f7b13a49888ddd1142195cc159443292e04fc45c81f71b2654aca9688c3192e480c4608c1d03de137c9328ac91e165d1455a8ccb117e2c64be3908903ca12347d38cf502f605dc62c971725b2290c9e395df16065b1c59195d52616611ca7b8bcd2c4f2f84618917729e63e745ea96271f7954b645c8037118254b4a10933b00da3f8aa95cd9311820b2c32b982b1142510c45c81f703de525c09f8ddd262213a401b827304f254ac4618867293653541059285234a60bc1a992bf0652091ca3b54d5914213a49888ddd0cae60aca219497027e22e40fb8d932a56230c4338037118207bc45f92bfa9360d7416581f703ca0d4c2468fa7305e215c0bd8177257e0c94a6682471d3e470c03797e4aa572304a96933b00da4c0a6c9c6573056228435d94970bfa37f4987938d891a5772b4fc8bf02025a7c7b1523d918222e401b923ca3733144a7b91b8a2c7332c67a916318b24e3299dd43311820d7416588b9261a3dfc0bb80f72dde4cec8978fa71b7e108c21a8d92a4c322e421296ef24c254ac1ce8fc6a5ab22e421296ef118208ecb94835d05964b54b6294d4b0a3231412383ef21b5613e1b583249dab4c3c7fd85a51e6e19ec76a5795a8365e52c26d45f299952465989491165d35566ab8d5529c537ce6f48deb27a937c66f88df327a95eae6a68d4f29c560e61d1839f2d8943ee32b87590eb64c3c75993f6af732f347a057418cae5d02a42c8892d91532ea658f08a8ff51fc9aa5441a8824f42a85c8c1183a3e84a854e6fa63642dac1bc8c1059e0d9c01b8425306e50cca7e4e5f9b56470a8d0c8a1205d3886aea92fb22b14d169a28e74b02b4c2c6a98bf529ba0a14285869b2fcd3a46414881b1d2146e67a08c3ca62b00dc1b3823b2e522494a8055e58c42189440a577f9dca2c8a6fecdff1bfa1adab60c4e924a61894b6056a9aa265aa270ece1d1cf54a5e0e08e78a933221ca4c583d914260f46f096ecaec7070c85d4de38afa15ec8354e1d8a0e387474c51ed9f625faa9abd1f718495f7e56897deae832284b844ddd9bba2304ba0848d0cae2284434984910a61d647599496ad1b2c6cb464ee5a2a64abcaef4ddd9bba3b9429a865506b62314ba086bb091a4d5ca8688a10eb60b8c7f988670d6e47b4461813f047643cc0f097309bbb22fc77285350a02) (ReplayFast.packedGroup 6 0x43bcabb86811dba4bdaa94d30f25a14b4e3dd88c508ea04348e892d31eb60c5c39b95092cea1ca4a2e52d3a3a214c44628475021a4b4c19186d5010e54a46c29816ae27230c43386bb06b60b2c32b8e8b2e2608d474f92c32cbe15e47b0551fa22244dc126824707960f140438e791cea03bca8f81ad21a554e66fb9126aabb3074aae53a5918a228432b93372ac2423c2fe85f70bfe22e409793ef2f7a494c1ad93a502f605dc8e1938f048e08d413d96cf05221eec804873aa74b4e9455a93391e1a17dc785975322de22e49328ac927de28bc8ae95df20fe5a644618657211e04bc4338bcd22e6325c35d8fa119562f8461891cb26ca4d749ba94dd1606603c8bd8fb1183a3e74c23917f29e6417461e8c51231246342469162a74b2ad499c8f0d0bee3c2cba9916f1172499456493ef145e4574aef907f2d32230c32b908f025e219c5e69173192e1aec1ad82cb1f4232ac5f08c3126ca4d74bf4937529ba2c0cc078df722f63ec460e90f51f3a611c8bf94f320ba30f46289189231a113c8b157bd8a62082c16588b9118a11d4086928f20de5ef48e1802f028e5c4cbac8087238e5bb2b4cc6572ac21aec10588b9025e17dc84788c508ea0434b4c96d11f4e4e946adc8c5085e10d411d835b059622e46ad802f1fca5c1c95c9681048e0f2c73c9539225e072474c5681918a11d419180872d015c1e11d88b9065a5cc479a912f03923744b8a94472e0e4caa9d2d561118a22e42fb812f0cae082c847823b06b60b2c14893a51fbb4ae47ee56d18596231423a91c302c65b44b89838b010e3b848fa4fdda18e51e47168ff321e54e9645c94fd23964e929f7c6570a62558435d820b211e0d6c16588b9118a11d40869337006e4fbc6a68d5301020ccca59806f2a5644dc7ad87bb06de0dac7ee841f269644b406181cd1ba25c54b5f4fdd9142195c2fe85ff1fba0ccc03792672d224c3c8ef4fdd917214c409795f506664e440378d53117200dc35d85ff0bfa195c450817d27c2482cabc873f0e6e201c87c8fdd2426396c8a492b5238a60ec97b97151ba25a4a9f7d5611142082c2fb88b9025e17f484788c5266e4fbc212946d083e10a4461954b259e09ecbd88fe71ea61eec2468fdea69715fc9a58d6eaaf309ec4b4880b272e1ce4909903ea7c30c0487794a12dd93f7ebe586b51c2d52e62bb85112cbd552e4628475021a41bc6ae904b02f2470c12390db2a965b3a9f7c8b9006e5584105812f0bee423c1ad88c508ea043499b97bd24a64fbc6a88d57048e08d4b6795fd05221eeca5c53ef9172470cafa57bd86b641bcbde91c2ad336144b4c5167abf249caaa5c3f706de43729c6d79703de5ec2b36c1f32cd9423e460908f227a4e34a04930e9de74934908532f88ea0434ab55727aaee3ae2847c8c12ac2231423a810d266e195c45088b9211e230cc1086bb297e468440d881f2e4e1d643ad85310256525c99786cd0db2560c74f978911a239b4b8a5727891a5f2aac1d46d2a120774c0795832e4e3bca997c0890d6e1a14ab554bf9182143435d88a10cae21a44619821117255844628475021a4cdc2fe85f70bfe04bc98796ed05be4d7ca5f808906e254ec902932f1cfe552aa5fc20b297e082c32b88c522ce4fbc74f81a52ce952fe759954b1fce3a0c37b8f5b241252fc7ef87ab0f524f840438081260639d40178e5f28da4b3cabc8eb0a7c348143dd94271ede0694b3a4e5f9172397cb2555799aba54ca847c8b9084a2ad4ab093111592230484795790112290c51792fb1172499435d86570256082c04093e1279e3be474f913f091a33d499c8f0b2ea64574aef907f1e1a45bcaec984722e2316428688691836231423a810d186253b4ab898512c32494c75554ed8cae1aec10588b91c5a143443491c327723e9cb2581dd2e2a356cabb9520a7c3230445c8e2d0d765584462865727c25b448e18fa7084a53b473c9783225d55e632b853111421aec10588b90256230471693110a1a21a44628475021a55e43ac875b279e3accb3a92f703ba58fcb8a972f2aee3a2cc288fef24a65d82abcc8a1118a195c35d820b11826084a0595790d025c52abcc1a52ce9423e45c812b118238b49ac544386c25e6aab0d561288607bcbee5561917e230435d93cf27195c2e16d970aa88722fc8f59443117e222432b88a1091a5214a86947111863fcc45c812b117e228485888c104760d6c87981e12e6161363839090a88722fc8f59442ac3323144618f7d1932332cb0c544383c212344508657117e1b54a4b85ff0bfa14c4a2188c106b6231499b984d247a230c43397cb207655843dd942728ba15b47258e471c9215f439f908f1d62484c72d9578aac307bc45f86d528862304450865705961234298835b247a230c43394ef18b22314a4d8c97156a4ce49888f0b2ea65f1c8448b191e1a45b445c92651592613452193c72bbe2c8c6ed91712ac233d460e9337199649841998d77226e43bc74f8e5105120a0cbf2857917ea2f34ad992f0a4c331647d08cab17c230c4a6e937522f63e748bf93dd231a458c6288c3d20ba2f34a79523d91820b2c32b88b902561094b559267247a517c930584d9182228432b82cb117204ac98880b904260dc4c2697b129ca230c433949b259a122c2449773238610bc9678fa728da00fc06680c9299a587c6c490bab06f)) (q (ReplayFast.packedGroup 6 0x20b44618729114251b4b0688672b7e0b2c1b0827b0cae1234429944d8d6a38969f48e16a3d75ef4847882d2ac24cdc32b88a123d6230c433975d2e16389484797bd23d6230c45c865710ce2284a26848d30795136a54944d28da20b49dd848d10a6571c0bb95f4ab8f0d7446188a10cae219cb8586bb1172571c6a8832f046a52ec961946122925b52ae3c8c310ce22e432b91c31cf2571c9b297e91d0a14048f3938d2ee147ae450908f295251b4bde88b92dde47ac1ae82cb24ce5d547f991ff27315d5632b82cb06ba499ca3696ef0d7622e40fb939928660cbcb8792b9017e5d5475657bda11e20b4ab0933711422304bde872926b623047169358a6b74d6ca36960d091a6122bded08f11821234c1e55099aae040485e9577224d47ae847848d3079601e05197b0a29709ec45086571186219cb8588b9006e5d7441695fd272e482c9fc914b1aa60204199903f300d452e45c803706ce09ec0fb91fc9c4b02041999684a71b391ca9b5685ad5a5a129adc72b06c21ca413d88a10cae230c43388c1304222e401b975d2bfa0a5490593f926b605dc9c7903f01024e342fe8e2527ed4d6e45086571186219cc1095c726b64d748a595372906202c3ed923e9c4b1f6c712538d8e56230441688a11fce612c987850505be441c1a29807ad5a601c192562f84f65ca2797cf2f0e7a1eecb17508fa11e55844628475021a195c450938d0d7217c483a88c3041647aca4b941b2a125ef41998d6d30765c54bcf57bda11e4e34450907511865094450956120ea230c8f59311266e2314086847504165ef4929835b03de08ec99796d102c617c416581ef0d725164ab581eb04f65ec474f969f27fa514c9f4965f22365652997d561118a0434450820b06b64c448f59075118641bc7d392530be20b2c0f788c5205e516413d932f1fb6514c8218d591fca0c2418b9680aa1307a499680872a115ef610588c508ea0434c2881eb2e6d4e368479561118a11d40868657114222e4165835b271a07bcbde538da71a020419994b3049a1aeca4b917d041654246b6983b03ba4934ba6802f22924714a3691a0a71b22e4ab088c508ea4cdc9c6817b02ee470ca95971303de5b429c6d5611142082c45c812b22fa4c444628475021a4cdc9759253086a10bcadf938d1172231497592532b7e10bc21a8fa70d760d6c165810d0cae08ec6ad90cb03e607e47528fdca71b4e34bcb971303de09ec82181e103d612241b58d8d20055b468e1890d118a11d408696d130a1432e45c90cb20de494cadf571388ea35446ab8247065e5c4c3dd96ceaf7b195cab088a10d76082c45c812f0bfe17dc2fe908f06b60b2c4628475021a4cdcbde8d4d1aa60204199952b226e1eec1b7836b2a961094a36841f0852230c43393a50a62082c9a5817927c2516c87c81cb225a0bc47a453a5a0de4b3c3948fe70a024e9497c554ba66e423cbde83332ac20b2c46294b31eb6020489b87bb0bee22e423a8d4d1aa654ac08686570d76082c126812f0bfe17f4aa588c310ce48f499b9561211e17f42fb85ff117204bcbde833305962314a598f5b010244dc3dd954b11862f847858ac9156a4fbc517915d24ca4ce4ba995df20fe11d46a68d532a565764c238a4325f6043432b88a104162c0c8aa8e451e1a45bc8b8942d06d60dbc126835b1f42332c618817d27c255e40178145278643a45e6917f17aa2fa4afc8e15187a3144b76810d26624744a508e75037e3c6cb4956ed99ea5bb49399192aaf3230c433833301023a1c6a985310d76082c45c812f08ea043490595790e6e4a8c40390f9242650c472d91491fde39ec95a91c51c1635b497b8dd1226243d291ed06f24a61cdc7f38e7f0a025184bf49149005e48f47ef53a58daa517291ed3311ce94f8635d820b25864f8474c8d6d0cfe1b547b8554b918a043432b86bb0416354c1658333010244dc3dd94b31eb60d6c11d92b92a9608ec16588c50666020489b836b06de2284105835b117211d408693e11aea06fc0ee81a52dda48f2aa5d06f24a60f2c1e287370e72450c13d8e39207e0a6abdec5f711725584450820b025e17f4847835b0596231499b97bd084a51b420f84291186552c967827b2f623f9c1ab87bb091a3f7abded3ef0a6222e409785ff0bee17f484795610cae2284bde93a52d32470c0a382352a525d62b4cd699118622e49d28035292600bca8885f727de23144508657266e558484785fd0bfe04bc43397bd24a6325c298820b06b60b2c23a810d1f4e3bc445c802f006a2ad499c8f0d0bee3c2cba9916f24ca2b249f78a2f22ba577c83f8bcd22e6219c32b956111421aec10592fb0bfe17f48478fa1195630c4aae837114865764c23933522c60c2479a82cb118a11d46c88459238e375ca9c90ea9b230c2418282cb118a11d408691d9251247446c881bea2c75bb460e8c591f3a45fc9ee918d22c6314461e8f4116064552aaec8b9211e17dc4508ab526723c34785975322de499456493ef145e4574aef907f22e617fc2fe835b05963e846558be1186231641ab828717ea45ec5818fb1308e53cc874917f27ba463424696ed2aba458a778d51f0f760dc476d804f1de25c4c73c90f70f76219c32b95611142082c2ff85fd211e4cdc11792d310a63f7c9a08eb2a1ef43dc1b882cb118a4b4c126839323b143deb76885721ee) (q (ReplayFast.packedGroup 6 0x82c35d9767269215dc2bc91e71d36449ca2e957725ee42f4754927e9e2b3a6cbb85743ae865172a5cd46d11d24bd4b06903f29720a6490590f92a2e479c7f78f14b06702241b897b1064a032cc1954b79142195c46188672e1614c41058f8b2eba1aec858850d304221eca5b93812156214c3d487750f564ddca138f951cdd4dde04493772a123cd26cad08f2a06230c9dd88a122620d6c394827b10ce20b47428d950a0e1404bb8960d0b4e5c8c7114d95aa06325c9dd8c5922623e84618908f105a230c39495611b2a30745f08ab526723c34bde8a2f1e125d4c8b78bcd117249949888ac922ba577c83f91732f5645ec7ce917f27ba3f5445086570d76219c0bd80351a9a02e4bd84d4dabb2611ca79905d187a3144a01938b231e290c6a6835b04164bec13d8ccb1cbe51b4b068e7f1df22f545f495f924e64f449798c9d19ea32d466190551f463ddc8d48ee9197e32bc654810d1f4e357401e935f079e4d12a2ec6d527d25172898d5611142423ca8188c3277614c41058f8b0e561ca413d88672f7a1aec41693370cae2304286982110f63654b31913111422304b3190b110ce195cbae808906e254241928da71cf25e1c6b98ea921f6115c4295131a96e44c485587a9253e1eaca13931b1f224bd4b06956f202e39ec7058e091d21509e9f49426a96f230c2bb85790afa15ec8f394b6acc70b7c17196629b2b143446188671172195c4508e8502f600d4bf4946d25ea5834ab78d94a777423ca8188c31142219c32b95612eba1aec45c882d266e5ccca5493bb2412465c40f8f8b041660f4460970b06b641b445c882d232e22849dd86571d0a05ec01a935d2fd24d94b9185012502557cbb8506da0da3a246ab810102ee42a485090530e6e1cf43dd87b32ed6040443386572eba022424694852ad55daebb583db27d209cc13c95db23363b6abb5d4d106523a7c19683352ed6378c433975d105a15e42bd8faf1fb23efc0d28e93086a10bc24392e120055dae3d985311f16230c43386bb0cae2284bb385730a021b34bb8976b2aea3e447238e930cd24cca8cdd19b04ad41b646085311172465c79a96851d3e02240408e7929763a2c11a8df71c723fbc83697672cbe0a443dd960ab07b1234c1e5503af7a1aec45c908f105a558499b865711421094a818de1306e09eca29961d04760d6c14d82930a62082cb5598372a0607bcbd856aba6225aac0a3959f261a0b2c6a98d57020242a48508edb1b82013c7bd9057088250741638dd9065a0daca8f96dea61b41cc7f9945f06b608ec1658f35261a4b0c71c96f11fde3a2cac48e790f7635daacfc5770a0e54f2c1bd503211e228416585311f16378445c84252f7a1aec99b823b06b660dcacf8ff310c62184796907120e637dca7e8e892de24aecc268feeab3f4cdc8479503114214c41ad98371bc25ef4b558ab526723c345178f092ea645bc45c92652e662b248ae95df20fe2f348b9956104160b2c97d959f19ea20b4a548c1d1f42109435d8be10cae332c618975d2a1a3964c228c59266a3e748bf91130112020452195e31df22f54bdc8be9187a3144a018ea329b63a240bb80f72142431ca88905321223cbc28394dd2bf25acc6548435085e5c1c95c4f2faece3ff47d754db84760b2c6188f3529c64b0cafc8ead24e65efca6d511385965a1479a810103ba4142829c5310d76195c45087070e163fbc82985012ecd60de11d88a1117210944169453237e4a04139827901e21cf473a870b1cfe414aacfd08f1bc2540c45c84252f7a1aecab093370a6211ccacf845f306e219c42488b9105a08ec1ad932b20e237dc889823b006a514c1489303058a021c7975113a9fa3cd4b788e89288e444c7f75837a11e22847c595610a62082ca81845f2952378445c84252f7a1aec416865704760d6c9959071306e37dc8e597e92ece449c71c8ead2a2200d40a78fef2c263ff479a91e121c2551422c8d849bc3540c84788a111721094bde86bb0cae21a42869821110221ec6f0827b06b608ec29891c12a7a4faca8795110af215f47ae87750f561dcc9078f610e0e3ed26f0d08f1142195c43495032e165584bae88b91c5a143485884250d7620b4b9993bb1bc260f4987853108be082c1ad823b237e60a485090a521fa1aec4169613301d43f6b1d90fd010235d422c90beaa07423c45088b9084a2ad499c8f0d2f7a28bc784975322de1aec9328be12ac2195c6658c311182306c85888690a1a38b498e975d2a061ca43958c59179a46fc8b9931125f614c4564915d308a4cd4a798f9d091a33d4b31984930960b8c75994eb2a7e40bca4b92e7041638b48df86bb0cae04048e981dd1b4a5c52973d5731cf24c2c8bf808120ba30f462894031d464b9c45086571d66525c35d90fb1d52560a973cc9927164b9c64e93d1189a30e461295f917d22f5477c8a430ab236626d2d5771ff154fe298827b084a1aec32b8e8b046e54fca8794eb1b4a36bc7f391db2041540e84788a10cae230443495612eba22e4716850d2162109435d882d2e664eec6f0983d261e14c416f820b2a0623044169613301d540eb1d80812e2a540c0d290beac7722e4acf91bf2c76470c73c90c725c6040485490a11ab255dc85c92d104624742b1dc2372c7636cc6d88da92a1e489419157bda66e558484788b92f7a47acb17914b300e) (ReplayFast.packedGroup 6 0x45829dfd3bf11754df69be9684aa674ca4a994d4989265c0a903d207117d50fe4ae943e9a97352c6a45399a73222e29c3c8f7270d5c160959704ae4b5c944605843b08622f2b37c26f2cdd41a64339068a3b30b548ec57f7afee22fa880d101117d4bbe8a992eea6c34d844624d419a8250028a9cf0922a5609e246982711424cdc32b8de71fea1d7c4438e591d6651c40f7849127225bfc1859442b04f12344509337304e1d5ca055827b04e5094018817b2ef6230c460835d1e7e2314086823b04164c440958f631abe5402a12d82711825dec461823b084a4cdc32b88a1118a23041ae88c32e56511cbeb5827891a228499b98270eae502ac13c8c511821244c13835d1e7e228445c820b021a5dec461823b00664c44a1292752bfa35a46af96d328b1609e32b88a111722314bbd88c3266e609c4608f3f091a22e4462810d2ef6230c99b95272ad6354c037970eaad723144618fe508ea3aec18e956ab04f23042f8982704765ff446091f52e560b64b62528d85b24a3279fcf3f266d549e96288c1118608ec1ae888b1142195ca93853928e24c04b9594252f825b14740930320f25ed48fa576381b65d8aa7ac83729e93a8675094e69caf3e748c0581b884a606a78bc3fb10064b7c78b577ba66e1234ba05215a4a641baa22c6a9223d609603780dd018549ae93598249e7f1ed42988f830cae1aec45f8f3f1116146c36a9445242a5dec3ae87090e5239ec3c78e57222d38ae0d0838b1c5559ce1c491f5249a59ca8a2c26f22895fd645c84252fea53fabbdc4df0af25deab9ec35b2e7944d656491351b9a2cbc59894912b3a1abc9ea4f239e465cdaa9ecfef2a794126824952aa66f124499b51cd918208cc8e6830521e553fea7f8e78a6eb4e7406d9374a2b33bf48b78b031d5d4f465ea948b299d5326a6493d0abcf579c73a54cba2ca2b44a6591591dca38a2a64d4c924e5459e9e897ab22cd51fea83930aa19b433482e5659acb23c72a47d26b291e51fa7c3c24f2de946de61891b6a40f02046b89206a06f5f5481b5561abf2533a8dbd1b722ea30f2bfccc31230645fc61e8fa118363d028bad1752ff23852a8acb1b17c230c4b4695d517aa522c5f48e15187a46daae5cbcd17c2311462395712b961e8c5fa9514a6db07dc9b650ab86c253ea83ac27320e95d3e01f8fa6a97f3cdc7a75663a8da47f283ac037084a08c4acd5337a66e41d41b682cb04de0d6ca775075a0ea20b499b865711422304c10836d2cc652fc298974f21562304ba790750a621aec4508657304220b4ab085f1213a3e1cc1a88232ba1558632b9561266e41d4460853111421aec105931102565e14ba7850d2cc60db4434975d216238b432b9075307a1cac71392789c5b230c2128e2d237e54fc32b95611142082c460966310d25d7485893370bfa17fcc25930f2c7554feb7f953f03d65eba855c8b90be242747c3882329de3ebc1b190aaac77230c1b688c110d258ec22b9786ae9f4cdc4509663015e461aa5fc26f266d41d699b95610cae228446297c9086e093c08684751186436c83a8867117252fcb8593110256082cba7961b21420ab49a154bfa66e5584be488c320ea22e4462810d086e11d412790db0cae228446094bf211e4b2c988812b22fa36cc105973ea11f0b7c17191bca66f558499b86571142423c41695030d7217c483a909d28b23e1c461827b1046082ca139503211e228432b8869105a516439586b9091a612c2d2850d0cdd509e460823b05960d6c7ed95110a6207bcbd89427091a07ac7c5906b1bc65e2480d8ff32d623cb280dc82d2eba214c80d8e132fe1540e45c812b1172423c4169561266e195c45095031186219cbae93bb04f61ca43958f8b262214c410591312e160d6c6ca98332f7a1404bb88eb32c1a169c91f881f10364fa4754848d03d6378cbb257bdaa06325c9dd8c5922623e8461893372ac2423cbde827b118614c4450835b1b2a52dc60e8ab5145e3c2445c926526725d4c9888ac922ba577c83f88670cae5d74105970b30665764c238bcd17c2290c97d87290e565d0c77c97b9187a3144a01938b17aa2fa4786916f22e64cd47ce917f27ba3f5435d882d1996542474f80870102397c8c78c97186200bcb78857729ba57e493993d125e6327467a8cb5198641547d18f7723523ba465f8caf19524d7caa793449cbf397ca3695bf2c1a513489d550991424cdc847950311864eec13d87290e56558432b886722625c2c298835b11725d74988820b1b2a60ccba197bd0d7620b4a848f35064a5ab43dd87392972540c4618657211e1aec9dd87291e2a365445086572ac21aeca8188c310ce5d7484793bb0a62082c99b827b0e521cac898970b06b622e498898332e86542479a8323269239e4b56882d064a1eec39c836b06de5d9c5f08bcd15925ef45178ab524ca290c97d8ef917aa2fa464b8c591f4230c4a5b8c1d26723c34784975322de4574aef907f22e65764c2393351f3a45fc9ee94f3284e3e2c7ea8ccb1cfe54bc79a94a12712410471c8107207e36e473a552f99ea54bcb6490811c2621ec3ee92f72f124c6c87c978eaecf558445c88a12a06230c43386572eba4eec84793110a62082c898970b1b2a60cc1ad872b0e5209ecbde86bb105a4cdc79a83252d5a1eec39c94b91142219c32b975d2e163cd4191853106b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a4c209308abe73274af95151a41e4542c20d20f0e7147ee46091a504160dac3dd82cb091a596ca3a945904f60d84057888925923db481d885728de380c9c891cd26323fb41989435102a1074a0892452e3206840d793a1217613a48fd5031983a12349019827168a2c0c5599339231622e4249849124fa20b4a2c88c1300e290c78392572c2a3cfc7ce8b0d05963e841b091d50912122c394872b28ea332c62c8bcd17c222fc58c90312caa22249f28c312f722f54bfc903b10ae3dd491b8c9927222b24a019189279a6104a459287984a30e49e98c9d1bce4a1c82a91611f4549f6c13849109261234bc288b9118a506c93e94bf041611d4086848b09124724c1f82e30eae1d6c3ac928f28123f9a947c8c508ea51649d89253251e35740408d73309e4942a5fc48d24fa124c90b88bea393082c434864f1e0a215c340868b28ae3cdc6fb930f1fae39f49268e75264e4724a1591492d6960fe43488c510a657dc79c8eef2a4241dc894521790d23c143278ed5117149f64628f7d1956609c2488ccb18b2124c5e68be106c2123490180af2f0a2acc99c88b9168a230460e91d51f42596c581918b24fa082c23a810d0916122490b983f251e516413d98070e521cac7a98a4328ea0dac7838fb310a6215c86b9257161a30c4b0a8f3f1f3a45fca5f8b1b1646537cbdc8bd5246e2fa4a018ea3231a46547bb916120aa330ca8c964519324f4c61c8c252162435293ecab326722c0c8c588c11f420d848ea8c1d118a3df465598270922332c62c8493179a2f84246920311722d1445f97c70c9e585479f8f9d24fa609c244848b183a12349018b4515664ce4581918b2f8e585479f8f9d11820b2c45c965b1f420d848ea88c51efa32ac2488ccb18b2124c05797851fe64e44b628331065a4f34a1a8e2d159247e458696552f724604a278c31061e0c2c1888fc51ea65e6c1f5930328b248747689214a4fb3ecca4d8c311f8e45fc9aa927d28b2601c5218f07161a5954bdc8bd5246e2fa4a018ea3231a46547bb916120aa330ca8c964519324f4c61c8c2521624eb2a5fc6810d1652fc75c528fa4a620dc947583f918a11d40869217304e02bc1b084890916082c46082cb23aa506c7f99391263e07d499381a1250a493490692b3307d49f68c597c72c2a53cc4628f7d1956494c41b927d1592538c8fc905d161a48dcb2a940317aa3a8c5f4918d2bf246546128f77187248a48b04e2d8bd640bc84c9318a3ab23041659266a89f462cbe3961511823e8460e8ff310ce47fc64c935527ba47e48c6944eaba35eb473c5273a0ba49ca980cb1b179a2c0cc2193009d2f220c74b554da6aa55329d0d3a11ce9536632792c511163ecca3888c100da4d3a818c887297a1d743af8ef7117e4b242489738abe7379c943918ea2533f9ca2c9253106e44a4a6b50239cea00b47ed902eaf0b22e409e813f2f0a230c4108493205d4a5609d891128364a549965785826e04ec76780af06c21234bc28869122204fc09e88b92046124cb7f982d0e521cac0f383572be651d493c88bf2eba3cdc7549051010e0c5c818932ca04722e4488813b2f0a2314a0d932d252a124cbc2848d117e21a47828759027639fc28690229dab44f476a5295810e3f5c23a810d249a4a548285023917e193cc1088b928ae19ec79b9022a89f46545868f772caa513c8b05785af0a23041b3813b026e536493380af1172596c488813f027a57448ea882d1c5a469499693031d0647647a98315062e124c0f394592e5a1cac6cf947502025c0c4449050a3ab2304b2d95d108c602bc1b3813b026e5364933813d118a47548d2806d117e4bfc32798352886124c0f381df0916517ca2c8f7324a60c3493e8fc52d72488a716c8c1117e193c444849328dd42c6afc850729b9488e91193fab06b04ec09b88c129b201b497f88c506ce499c0579834af0b230c45c8821027e04f4249902eaba302bc4608367027604dca6c96c5265a4c0c8e68f52b06b0dbc18492891ee60fc491181d92d724feab2dd20b0476230c2d788672cb549d68bf9274a4e748dc72ccf7728063962b69d1952da5539e8b08f76a047408c45c53cd95b62b749e693550312539aaa6cdc52a9947161d2839b2389447e367911ea89f4154bdc944e9c534bbca6f4ee59c223ae29d0d303274153fe93194dc9d973b2c73d52afa55e3c22ad5cccb20a93c0e0e39658a09b2c6cbe8904d1e053de63678f78ab5f1b3c36e88d0aef321a4a3a9778ab974f4cb508fa12b9656ba9edd3db300551eea3d95aaa9cf0d1c1a488cea4534f4c914531990424aa47f64fb9995623146618cc5197632f49348caf07fa3ee2bf1d7e30e8e4c62980cbd530063ccc8bf917524eb4f7493a4fcb918610947e5556b9f4250968c0948923125092a93d18d28153ace8ca8eb2ada7463c7bb4fa39f463dda957d2af23f135a661c8df31b85500678392af1d413966a8c8e58a0f701b483d54d3a9a6500293ad23728493e8e7d18d5fa3224e2c7be8ca89ec73274a004f3f979a4cd2bbdd18318724f748b69425a31a500ca05d1952a323ace7bb8e599986463e82a91609f3731347cd51b1a362330277dcefb231d379e77d8cb4a7174e2c8c75401a71632d2b42cc3f18a5460e61e9182a2db30f46294f0d9e1a45b28b7cf0d22dd3bf677e916ea32b33d48ca516199ea) (ReplayFast.packedGroup 6 0x5164394872b28ea502493c520d91864ebca0386f7237a3ce4afb8fe724193c8e462893308ea494c41b90db30a23c8c777864f1e893c8e6ae8361015e21a423a8fb310a6215c1718f230d161a0479b9457261e37dcc214f239e464a141ab83170a1a5c9c85e58439cfa3f5c8fa520d8cb612449154ee59c8a4f6a946d28d1186219c45c85af2cba2084831921709263b9424888b9104212344629217021a082c249902f0bd63a742f985ef241a208481791e51c8e3bdc7088f58a41b3bbc32d947520ee3f9c72392cf297a3574b9b82472a653b9624688c310ce22e42d7965d10425e143278f052076391c3408ee5082240ba772cee51ded4a36462978507120e2c1c288c106ce485c086820b092622e423a91a523aa47d49969303005a408c7ed85eb0bde4a34777864f0cb63f9c967927ca51b609cbc288c5242e23049468a43156622e41b3838b0712124c1c291a52606408c2f58ac9278e47d40168fdb05963e8423a8c1d091a480c5a28f0726725d4c58192572c2a3cfc7ce8ccb1efa24ccb2d810d195631649069843304e5e14462921711824a345218ab311720d9c1c5838909260e148d29303204617ac56493c71f4230742469203168a3c1c99c97531606495cb0a8f3f1f3a2c34b2d8cab1f02523c61891ed22fe5ee491b838519963df42468c592806122c2448ea33072463464c940ab087610cbdc9181294630c491b94031d4646348ca8f7722c24154661951919320e7c1cd90712bfa0c149d6527db0a25cda9d6d2cf21b5528e7d9830b27214a3694694a323e9485e24688bf0926485c9d65809af724174b2a8d5530114eb6bc28411091a22e445f864f09264eb4460848d11725e144628493117e10447c08fa11862609c244848b015e332cb2d8c1d2406193c6558ab326722d147be8b03291e462cbe396151e7e3e748bf9839193249f29d6c8c30b5e219c41091e52cba40bc7238ef7117e193c8f28e1110ce4eb293ed33923165f1cb0a8fa118b24f748c691951eee458482a8cc32a32500c91b97b92caa2c3478391f914862b24b8b85eb213160e649983890716230416580af0c9e219c1cf83a5307249f4838932b23ea4c0ca1a96a3256649dc79a4f8186ce193cb848fb329b2222c46192a923ea52f48178e7d1f015ff63a895aea5530e2c95497fd20f647d293ec8c102764cb478f96c4af0b124c45c978524fa196c32c84912ba549f6bc2882d092622e493e88c3091a208443385af20c6597442988571c8e1f6c79b90310e563d3c86a5785a4fa230c45c978510ce16bcb2e8e4709262084248902f0be63bdc70890d4a2533bdc8175785892649f446188b92f0a12348f28eef297a4ca44338f05117e082c462810d283e42e432c865b092244a2bd1c6811ae560ee777864f2ce95f5e249849123325f5c4084d739ada35ccc1d57d78be617bc9874e59a30257e49ee8e58a91f23041ae91d52dba5b6ca4797d72e1e1a6c7f997a2a06312442499458aa8f3d943c495469cb3463461291952912396293ec8b924fa1234057903123f622fc8578491230e0b8c24995f71e72574a8fdc869230e124cc155031815e5f74460527d892622e4248927d105a5164394872b28ea40c4a049278a063609c05783611172124c248927d105a516413d848909161ca4246872b28ea332c62c8bcd17c2480cbc28ab326722d1446091d51f420b2cc038f531606290c3dd836b23163c1c92b96151e7e53cc81891fb1d1a32a47fa97db1d1a32a445c97850926609c248927d105a5164394872b015e0d8413d848b091223047a9903123f62f845e68b4516062acc99c918b300e290c78392572c2a53cc24692031e7e0dac165965b1f4247546658c591fe6219c9c891cd1c5a4c647f68c9906620c2c5648815083a49146188eb8afb73ecc42b8c3125fa32646f19301197632f481495e308024914a2992b32e5a0e9c8e697da9feb3a3465488b92f0a124cc13849124fa20b4a2c87290e5602bc1b0827b091612244608f53206247ec5f08bcd168a2c0c55993392316601c5218f0724ae5854a79848d24063cfc1b582cb2cb63e848ea9475199631647fa91df23ca30c4b9291cd1c5a4c647f68c9906622b2440a841d248a3ae26f1c881148622e441694590e521caca3a8ab3278e2b24b8e8f9310462074ae98e031c26378c7c652fd917220b4a2c87290e56208440a85ef1e9e435275cd3c72fb64c0495995e29d1b2c0c55988b90926609c248927d105a5164460980714863c1c58697850e521cac057827b091612247a9903123f62c6c59191a5183a12349018b452672462c92b96151e7e3e743dd965b1f4251d46658c59179a2f847be941b1d1a3ae4086941b04160dac46082cb06c247540578ff310ce4e448ff8fed06624bf41849411249a4bdc95992969d733ecc42b8c31110221ec3ef87e122fe3cdcae98e031e9e384c75c97fb28b21ca4395947504f60d8405788212482413c40a97192fb61b0436381a1261245449d057fb99324f74bfd882d28b21ca439594752e3a139c7c68823103a1ce47218e6320d55fee56493c730865fec5ea92371e66500c612938b187246549e995f31eed3a36086941b105a5164394872b23f6082c1b587bb11820b2c246965b28ea09ec1b094bd23be214c8f2888110f61f7cb928e2d1fda218c198943525fa50447d3924d1d1a)) (q (ReplayFast.packedGroup 6 0x306cace876d2a2654d4aea817b2faf4f1ca958a42a4bf609ca4c9705091a480c01b88c51efa22fcb8792c5186221a420b8ccb1956124c13d8be10c9e07dc0958b4506a21224245835506a6143462c925f117e5c3c286827b0c9e21a4a4c94512fad497e55a943326b2374c92f933922922c0c9819015231639fc34d86992f8e4f54b0a917b240247141d0839d10a632643ac93b11e162c34b2a8e4527b645fc9ee918d232a3ddc8b0905519865464a0192372f72306c03690a4a40352640fb8037025648040be84252b464d64a199705118a1234b1e932908d6248c81d945b2b4e3f947e593992faa0eac872563dac7a4c1403d8324a1cb0aec872570f98b20d4c2458489117e1234249970f118640ec9948dc70c9e47941719709192e230420b8ccb19562314a4c812b29b2230c433827b0c9e5a2c9d786071c8e48ac708904ea9b353648ee8cbb197a383c1e083c3077e4b7c1fc83fb21ba52749cc91c304065e04837570f918a371ca4c81f702565c14460823b084a0e2c1aa930300da5b14b87839d2745371e460848d2406526445f864f0926371c46197091f4240ec99491e505c630c464b8c1d082e332c65588c517c2609c5a2848909160d4c62c94c71186219c13d93af2d16391c3038ef70a02413aa63cab526722f34a6c975323ba5f1c65d8cbd24d2585496f8f3f29e64c2c7ce905d22fe48dc9ee94032a3246448ca8f7722c241546628caf193a4f4c61c8c252bf22fa45ea965516062c32a6ccab502563c2c7839781148657d4a729132a3bb2ad499c848d240630744609827168a5d4cbe396151e7e3e7493a97b92caa2c0c586527598623e8493a4fc791163d94a5e4dc7918252640fb812b006e109411d8dc72932609cb82841719562314249827b091a22fc5a2835518b22c0c7e391dc9b8f374c90095a302fa23041b3848b06aa4c0c0368dc727f5477664c88c104760d9c9018f7d183a332c13d8be1117e516441b8ac91d5e5f1cb0a8f3f1f3a477411d842506ce193ca6c972b298d47766188fa121de45fca7193dd231a46547bb916120aa330ca8c9403246e41745e694f29f8f526421288c106ce00dc246864f03ee04ac81d968b2652181c7e391dd209e057c6fb83ad2f6543be460806f066643baa4cc4932932483494688b9015e12346a0918709223b3c1718e812bee574aa4cd82729325e14c038c1b241a4a342468b4509260d8490180af29462c6c4168be110d22acc99c88b918b2124466594590e521cac5e6977928ea30c4429982124f20b8ca03888110f617bc8908f3d06ae53ec64c909d0fb6512c3dd8a431bc632f478397d12c2a3cfca798f9d2f4a460c9ee918d232a3ddc8b0905519865464a019237188e5e643b38f30a933483494688bf0926528abc2d28d2f0a104c45c827b105a124ca2c5807a51a5e1445c8493300e196c32c84112ba5601ec13848d251a4834c03849329463e844348ab3267222e45a2949910a65c2cc108c59242e124461894070eb61d64057835d17c2332c64c8ef71ea653ecae98bcd0f76290c6f18f3d24063c1c3ed944b2fa232f4b0a8f3f29e64c02a51c64f11126082c03d785082609ec94688b9105a124ca2c579387a25e4a906c8c1242e609c24688c1241a09ec2498fa1251a2acc99c88b9168a2f84c0387290e560d8462c849114862f34a3a80af0596332c783920320864fa4a518c3125ee1234bc298271182483413d84930e521caca3a82cb015e410ca518c3106c212246ea8ab32672601c5218f072ea64fa445c965b240612446658bcd18b22f847d08c1d251a2d148ea8b0324ae585479f94f31f3a45fc7ba91a525fa32649ee8f331eda478c9a68de3260232a41e7838b071247d49969023273e17ac20e839925d64c7c8f4937aa69b48345e68be1304e2d1455988c1300e290c78393392ea62c0c92b961529e6123445c928d183a3e8413d84930e521cac62c849119965e14a3a82cb015e410ca518c3124063cfc7ce917f1eea469497e8c9927ba3db41b091d51e66082c42b9703269a4e449c1830925522f3478393392ea62c0c92b961529e6332c7d08ca9286a4c028f1d20d179a2f84c138b4515662304c038a431e0e4ce4ba98b0324ae5854a79848d11724a3460e8fa104f6124c394872b18b21244665978528ea0b2c0579043294630c49018f3f1f3a45fc7ba91a525fa32649ee8f6d06c24754799820b10a6478c9a6939127060c24a1a9301255232a297bc8c3192e16bc43388211faa479483188571b4622246f197d12c2a3cfca799300a5530f3c1c491f525524bdc99692b32e3a5c42a1ad3c715925c7405f8fda9edb5e14460920d04f60d848ea8f33304e46945a28ab3300e290c78393392ea62c0c92b9615091a124c394872b28ea0b2c0579043294630c42448dd527d212446658bcd18b23e8460e928d117222247b693e510ae21844319391286a4a1c82e955717ea2fdcb2097fd1c2d4a1e91b9403271646547bb916120aa330ca8c8ca9079e0e24954932d2e3a4baa799ccbb2bc60e5ca2952fda5fa47927bacf0726725d4c92b9615161a2f345f088bf1632595444493e520765ee45ea8f75193248dc56493dd28064f1c7999286a42f02bcbee520d89264a3445c882d09225162946c48d251a21a424988b9241a485c105848d11724a3446292952f0a0e1408684931e46) (ReplayFast.packedGroup 6 0x53cc8f693db17aa4acc09588c3280e47f4215875b0eda54c47f38feb2e794ace60d97b92566528c7ea94a925ea2c6c7029701202230946d1977aa5671d6c46196770256501c8fe842b205e3bd4433885726523ecc6188ccb1606325c10588c5195604349598fe71c0a54c4808901524161a04720829916365c04612977b292605ecbb652b3918a0434105812b102e4b3c95990a12cd639e41fb9462a63b5d1498e5043a0862304c13970f041652640fb812b015e4c9c1ae922f0342068c78f924f06da0d5a821d043118201bc24697051186219c24998272e1e082ca4c81f7025602bca82932706ba3ecc8f2885705c64ca4040833321de0c8c192920b1b361eec1b88353275e493401591d7018654d42748161269635bc29f853d0d023a62959cd8d1aba10ac9675043983a230424697051186219c64b8493304e5c3c105949903ee04ac5a28c59015e5414248932706ba2c0c244848b1f66479442b8ccb006e480c94297172086290c3dd836b2f9a462c959882d1faa222458d8feb0e521cac7088ab523fa3c1c215841f2b7e2c3492b90d716465854a6f8f3f2f723e7493a8ca91b461f7c85b906321f245242d38299277205dc8e190091d161ce4a0a95e50e02468cb7152b39606290cbe6918b250a219c42b9329199647947d98c1d118204ac93288c519565cf439489691c222ad48fe8f072b7e495cb0a8f3f1f3a4acc77a86210c3e385a959d7cd23163c1c92b9615161a04349428c1d1182082c56493c723da5ee493a8cbb29264acc6ae924d077e352a7f5cfeb2cc652a2708cfdb205e3bdc3038e11209d5cf6462810d02565cf40958fdb1ece596c96793a125d55cf68fe842b1fee4b3c97591c328325cf29d0c14d05254756bdc8f9d24e95c16c13970f041652640fb812b264e068c0d0950509261094b8291d510d25d7483a93a10a1a493473e92792f4650240b08eb4a3ab23041ae91d4ae0b5264b828493084a609cb87820b03ee04ac99384912a0a5bbc8cc875b006e4a141b091fd2812574ab77d4992e0a124c212882d304e5c3c10581f702564c9c0d18491118258bca2c96ef273208e4afd5705ae1e23140869827041652640fb812b264e068ca8280af08ea41d401b928506c25c1421294c12e524acc6d58e7d118239e428697a3a0c249e4b9097a3202935b66b693faaec705e4bb153fb9ade4feab87d70f117e4de405791faa31f32bc7bb8cc5231d4de6b8780af2fba2302b87c8bf2e1e4de4b2e505fa716417a9bcd3790926528a9bcd499006e20b424688890c9e23041b3849310ae40eca388ff326f24d3c46182e9084a5c14b17981b1db23ad42489458adf31d6477a565db04e526409581f72cba5be44619433118a3df464c8493091a22fc76a92c518622ad499c8cab2e1e2f845a292032e0a10949ac957322922c0c8c597c72c2a3cfc5e6972929e6306c7ce917f006e1234434864f03ee04ac62c849106c24f74665850d23fa46348928e87232a1a649ea9272adf3123476a88bf092645ac3ad864f2cee1244b7c95eb15915be6b7c8c1b091a480cc138b452cba2ad499c970f117e3b54962849322d60b8c8558a431e0e5d4cbe396151e7e3e742488ccb2932143462c8cab17c204ac93293c72bbe595472297b9179a2f548f7842526b20ebcb0751ef992e30c48c193dd179a21a45f088bf0c9e422458c8b0323de5754b809513184a46dc61c977b2806572c65d8cbd2a324b7c8c8936f261651eaaf5d57f2bd55be624688bf1daa5c3c249916b05c60d74a7d80af1ea61eec3b6876f2076221443f875b0c9e59dc434949903ee00dcb7c872b2c5e3f9c9b885a72a623994405881f247e4aec33d94a50a7e19e2b7cc8bf091a3b54c13849322d60b8cb878489258a02bc7a9836b118a122ca4c88692cba04ac0fb876d006e54d40bc939d168a2ad499c835d29f6290c78397cf2ea65f1cb0a8f3f0922332c62c875b0c9e526cb3b8cab17c22c6493293b115924f1caef96551c8a4f6c5e691c117aa325c5f492751c2a2c0cb7c574f82f65d3ab7ccac9156a2f8409592652bf25be4bd595d5278e290c825952b2efa4b3a825c12b0426412c8244ed5983a609c5a2965d156a4ce424688bf0c9e3b54461970f1182219c249970906ba479417194fb14863c1cbe797532f8e585479f8f9d015e12247a9836b1baa12446658c9718b232ac462949903ee04ac01b8d7f304e2d1455a93392ea65f1cb0a8c1d2f7259545818b0c9aff49d465d8cbd273a4b7c1fc820302f24c9c9dc95351afe482c76f90ef2b4a03f46b38eed2dca42ea76ac8c12e1e5ca4a4c565d891a22fc249965d10d2193c76a8852acbb124c24688bf0c9e5264b2e949911825c3cb94565d9186219c8f285af2cba391c410864f092240bc3038ef71c22413aba7c2132e9d5c3e24684932e1e20b445f864f1112215ca3894a3118240ec461835d04f609dc9a7945900da374e6e99302ae1f609c5a2970f091a22fc249925f118645aca03841704f61d6c327967727623c2c56488c5192e332c655949903ee04ac01b850d179a2f84ba297c72c2a53cc45f916b280e2ad499c97cf1e7e316496288690c9e526c61890891632499458191ef161a6054b2a90e92ff22f549ee8be92bf246dca019519232246547bb916120aa330c6628cbb197a32bc96f8c9d26de4f4c61c8c25184e))) (q (q (ReplayFast.packedGroup 6 0x50148f8832f066638f4b528f4117aa5b4c62c8e1917c22fa42488ccb24ea4f648b39492a33f28bc8b288bb15924abcba9916f168a2f347878a432fc24becbd3907f2c2a4cd460e8f9d1956231493294151efa1244665919f118a22eca0a84250922596c1ad8821280a0ccc81785ef1d8e4b3c13d8fe728a65874ae18e7f1fca47d49444ec79c321244763519f99322c0c7d897eb1e82316493a54158d8a230c43391e523e24ebc7239415233e1d8c6ce8501209d5fb68ea8b032fd95016433970b280959aeb3597eaa95f2d14517916511762b2495797531172499455a915d2bbe41fcb0a8a43229e4becb528c591c8a2f5c6c991b4a7db47549f696549ecf2d14517916511762b249579753118a2c0c92b961524ca2ad48ae8b0d1f625fac72288c3084a04ac7be8c9919560b2c248941b19963d9ca9d83712e9e5394a5780851e320cbcb9890e703f207cc21a842f2c3d3d9e8a78bd71b2631648da5663968a28bc8b288bb15924abcba98ab522ba577c83f96151862290c8a796a517ae364c72291b723973094ade93d8a1ff4aec3d990fea0b322fc58c908920b13b1e462823b168a28bc8b288bb15924abcba9916f24ca219ca4d904b2fc2577c83f96151d8e3cfc665835b1f4247941718be1186232aca03940518b230748e58f9d2dae45fc45f8b192caa4224bdc96d327b2533c6c9951316065f0270cc8fd2fb95d7e2df883b1bde37acbaf8e19265251a28d1c5c1111a1fd441692aaa62f141c98b522d91762b2491655e5aa0e537a745ca2f1e122c3452194f923d942de2d28f64a29f22e445d926515924bec5218ab5168a28bc581914e9c23144c90f51b5986246d274cd6871b895326b2a94c89adf3d547e093be9eb314047ac4ec99b8a3b22b0dc8c519563df4ab55139945e3c24a7c9138a43b4874b0d56d398623e8491b5363a6c65b3a8c7ca2f14864bec78857c1959222ec97d9014a45b4994916550b9862542a8bec8a122fa17f42ff97c09d67533c9ecd40326963a8c9ec8c971bcf32746f38eb32e1e3f548ca8cab231d5a6e04484752d353ee66aa8df11c795db6bb6948927ba500ca8c91911f725b4a9a5d4031d46475eb2284931d65509682e8f411aaa37c4ab2968ca10f4594784975322a641fcb0a8f4120ba4accb52524f9182307482e924ea1432c6c5178f09148653e48a990a0a6d7459478497531606495a96dd68d24d9404e80992db26d55c166558c992e0a421ca124d9b9176012410995530256122c244963720c223149948fa71f2e44ca927c8c519563df493a537d9cf23cd4040937ca81f14042a7519d8bea467278cc2d11e315dde707939d2eee503a72cd26d20ba3962750cea12bbe2d14bf596a52cd62acaa31c8c5049e10dc86d566ba4ca59aa90fc5070aee487a95ec57d257938a6a8990851b9947b68f690a7210a2ad4714566b96063ec2ba7c12b2e9d411e6188fa1208d58ae7ad962aa1432c8cb1856f7a35a5bdaa44cfa129115db67d091809c8339dc7f39282a02b28bc52197e12fb1404646097250616570a94ec12b04de011c05e929cab870d6cae153f388024fcab80d59d2881425e58d959d1d92425ca71543f8bfe50fa6a3cc392f56370a8a2c373228938167028d472185527e45d8837293d38161b68f87a8363e1aa09c7572825606e15b981aa36b45d493a91b52ef55cf664e91b31bce417a7f5c373049e5a3a9a9c2e30eae4d4aac9c85f2b2535b65638d6d11753b265178ec8b03700d4c0d4ec994863b22bf0ca2f2fc1505e6aa9416aa6302ec05e90c2a5bb575496e9804a56735546f89564aaf72f84b0a94f32f724174a6f9491261535b645c8ab3214e48b28abcd931849520645d88370bd65202a7fcc3117c246bca7f9156afcf182440950c3a8365302a4fd2b12c4a419ac02ca2f3009417e661905e9d934bec7645763abaa4b747884f07993e379a917cd4f1aa6524a7dcccc31faa3ee2759cefb1d65541641085eb1029401e45d8837200e3e12a4ccbcd1d915c3e9c591911faa32aa9eccf7d27b15c1664c88c3118a32ac7be9704b04f4f4cb5092632b9246aa7afc8bb0b9220ec27386db1ebd5c16ab588c0b0034594c0051fda9ba5fdc9eb51d5983a230479f91d4a087410c8fe848d2e0a230c4338493304e5c3c105949903ee04aca829327245e3ecc42b924d26520204a1750438922332c8fe9043091a5c1446188670926609cb87820b293207dc0958c59015e5414993919910ae59dc171875b280e4ca455a8bcd006e0d84942850d29f60d5c521836b1e0e5d8c9e38ac9276220dc77a8fe7293e56fc2d390c32fce3aa46b9576397c2609c5a2970f29322c0cb8288c3091a410ca829199280e2ad499c918b24ae5854a7992031e7e2c340fb91fd06c200dc249886710ae4ca47d9848b0912082cbb18d53192e49948f68bd527b65fe49ee8d6d17c22fa45819515236e5b1cabd4d6da806549ca518fd5271646547bb916120aa330ca8c8ca9021a35b2a93c8c519564e74a9351fda0865264057950523320b8c8c3970f2932609c0958b032e0a230c24690432a0a4664a038ab52672462c249886710ae4ca47d98c310eb60b8c2488ccb2cee122c244820b03ee4c9c0578c59192e49945a28be1179a00dc9018361250a14348fe835729f610ac1b58a43205e3c1c77a9257161a2b24b0a93c71e7e) (ReplayFast.packedGroup 6 0x3bbc32788bf118a11d445d820b021a41449e08ccb11823e846188a2f22ca2b24957975322de2d145e68f0f263a585499a8c1d1f3a45fc58d921114865f8497d97a7164632ac58190152b762f547a096d318b249d49ec8cbb197a533c40183fb1b8a5aa296bc8bb117e082c4628475021a507c96792d724f94f0645d820b08224e1a7b3ca2f22ca22ec56492af2ea645bc5a28bcd1e1e3d9c45c9265156a4574aef907f2c2a4cd49e088c52e9e04acb3788690a1a32acb53949b18b20b8c1b8953b092212242458ccb16063ec4bf58bd51b42600cbfc912f168a28bc8b288bb15924abcba98f671172499455a915d2bbe41fcb0a88c5278259bc434949b2a762c0c7d897eb179a2f546d0916f1e1e4cd4c0197f90922332c62c974f025614346188cab1ff6325c212941b1de6366c75f8be117d255f4ab9952b2616306c82e95f923953fee5a28a2f22ca22ec56492af2ea63d9c45c9265156a4574aef907f2c2a23149e0966f10d2526cb5382e306e212242458b031f625fac5e68bd51b4245bc787933530065fe42488ccb18b23fecba7812b0a1a084c9ee913311762314b5382e30922332ca9d80b906e23164a4d974f025632ac825952b1c325a54ae197b1259e05dc5f0949304e651b440f92e317d246d47798e6d0d2e57e4442958ca267306c7a08d71117630c465588c5292644cc8da918d1f4e465402480cd1eee2f846d3916117d239e482a95f91d12330c6f99232a25f230c64c8f7d084a506c9ee91b51de6366cabe8be12a562fa460d95f91e8235c4a7151cba46e472aabec1772afa44ba6b8cc31118a498c03f8d711aee564491b913728060d04a93945b2cd948cea8c8fd324653d9eb37913d2d113bce77988beafdb32ac46288c319323df4bf6556191823e846188c1d266a3e748bf8be1195623145ea8f4123aa2fa4b698cbb197a49a49ec83fd26165582b37d66f17c2307446088bb27822314517916515924abcba9916f168a2f34787835b05960dc405c849129ca5ec46658f6711824f042488ccb118a22ec05c97b106e20b2ca72835b2cde2f8460e8213145e459456492af2ea645bc5a28bcd1e1e32acb2d9405118632647be8b03161a495cb0a933529e63e7462c971723aa493c244848b2caa4f24a718475021a022494281bf0382587a7b3c8b9156a4994095974f22ba577c83f9615266a3e747b388672926526ca95904b086a10bc967946d1ffe325cbdf823b23a650ac0f981f91d5a3a949614fff959228bc8ae88bb22ca4abcaef8b031f625facba9916f1e1e41fcb0a8cab18b24752a02c8c11176084c4109405259e4b5c244848b1ffd59be46093c106ea22ec02488c5086e093c10982cb04de59bca7282af0912122cad88103219e363c0c0946308d64bb29e0ca2f22ca22ec56492af2ea645bc5a28bcd1e1e290cbf092fb2f4e41fcb0a93352782306c7ce88c1186232ac46294071efa124466594af2782230489e9688a95f22e455a914f24ca5a945ea97f91b42416c8fb91b7184a30e4a5791b70922332cbe488bf06da09bc4628437049e3df44348cab293660ac62c8f971c6e4d2c08193d32ae256c2a57cbe1295e316464c934b2cc66074a20568990d2214ca04930ea80f28bc8b288bb15924abcba9916f168a2f347878a432fc24becbd3907f2c2a4cd49e08c1b1f3a23044348cab118a230c64b91e5211e501ca4d8c5911722ad48a792652d4a2f54bfc8da120b647dcb4488bb0256316465588c5086e09bc1b692cb1f2e53bc6db835f0922332c8da8cbb197a383ca4983f924395a265f08491199646d4b449662a7833e84517916511762b24957975322de2d145e68f0f14865f8497d97a720fe585499a8c31195623149e0850d10d23fec4298c591c321db43ad87590ed22f84a79849119964ebc7be9109227a502473b510991722ad48a792652d4a2f549ed8d9322fe3d9c8db934b288256746aa8df31be23714581949916362c64b6392210d1a44249ea53af979a2d14517916511762b24957975314865f8497d97a720fe5854a79886922de3c3c99a8c31195623144618c97275e22e455a914f24ca5a945ea93db1b2645fca5791b7197632f493493d907fa4c2cb8053c19f4230c4517916511762b24957975322de2d145e68f0f14865f8497d97a720fe585499a8c1d1f3a45fc65588c527823e846188a2f22ca22ec56492af2ea645bc5a28bcd1e1e290cbf092fb2f4e41fcb0a9335183a3e748bf8cab118a467c55991671efa1244665963519322c0c97793eca78322e455a914f24ca5a947a08bd52da6416c9e08c25208e3a8cb878f7d0922332c8eb8c59299d5c3e5e68b45145e459445d8ac9255e5d4c52197e125f65e9c83f9615183a2ad445c92652d4a3d04b698fa1186245bc78793351f3a45fc8a78bd520b64f0461290471d4630e41658cab118a230c64b88672a32526cb8784911996379c8ca8f9b1eee46ac8b09055198632ec65e926907fa4e14985959d17c2093c21b826f06da3e5cad853ed98b24fb2b1acccb2cb61b141ad8c1d25f6290c5a28c31145e219ca0285af065e0ccc62c8e1926aa2f84b528f4117aa5b4c5f4934b299e522cafc95b329ba58d458d51679566596c1ad8fa1186228bc8b288bb15924abcba9916f168a2f347878a432fc24becbd3907f2c2a4cd460e8f9d22fe32ac4618c9710ce)) (q (ReplayFast.packedGroup 6 0x45bc78794e5041a593c942936b2d8e4c5c198832d264e58548bd9777285653cc7ce96b520ba5efc93a54e59182401c2488f6727a20dc4462864f10ce5c2ca728be11996316441b950529362f34ae19781145e2ad478490990bf64594ba997c72c2a53cc7d08c31183a45bc7878f3f1f3a45fca648d4f29260d6c05c979b1fee207c904903b10fe221436d92bb240a3a2413c8273117223041ad900706e212446658c1d1956231404280c71cea03bc07f9141145e459455a8f092ea65f1cb0a980920ba4574af08ac6a28349d464b823b23ea45041f88f6903b63aec7a884611b0e4ee41868dbf050e0644878967ea40b481495087b30ac648e47b78f990d86185c88f518b918a462c46090071ece4f4424893a9117217ac41b80b92f62203a9d4c3711e1b11d4460808929a23d6c4618425047620dc1ad82cb01725ec4273873d2b8609e494290c32d9a511c9409072a3174224517916511822314581918b2f8e2c64786961522e2230c7be8c991ece124441b8ccb200e32ac05c97b128b22ad462c8f0927524752a64cc1d118230c465594e320ba5b4c58193d9161a532298bd3d52b1a1b0c98b53d19c3223027e8c8c3084a3f42803d0071ece4c4445e50078922332c62c8493118a401c4618f7d117a32645a28a2f22ca4f44c00975314864becc11907f2c2a45bc56397e11ece32ac80a97ed214e47b445c57eda00e22f4517916527a26004ba98a4325f6608c83f916f168a58548b88ac72fc25fb28f6cb0323d9401e2499006ac932c6c59188bf2d1a537c45e96dd24b25922803ca4325f628bc9e89823200e2c6c591916530025d4c83f916f168a58548b88ac72fc223047d08c1d1ece30c465584911996533c70c88c0a99f2f8445e8f3f106e3e74a828c59179a45fc45c8ab529e658c4a128bd52da62fa49ec94cf1b2657e49598dcca04b200c6e29498a00f22f4249903b10fe221446088670c9e5c2c8f28f670db628bc8b293d130025d4c52192fb304641fc8b78b452c2a45c45638fa1183a30c46558c591c322f8479f84e7106e3e748bf900704f609dc8129209102e332c5e688b9156a207ca7990872da64f64a678f130d1a1a043458f71212a1ecc46886c30c822b6cb5295612f7e40aa789d2fb148628bc58c965517aa364c5f48f132bf258e6b6d9638a00f38641ad95c327d2401c7259580a7a3124c9e8566ba4ca2d14b35524fa49a5c7a9e8d2fb145e290ca008b4522ca12449e8924f27a222f42488ccb145e459497d8a4328025d4c5a28f672bde22e455a92651e0244e45818fb120fe45a4c238c592fd9493e45f8b1b2fa25234b0a8c1d11865f2479f8f9d17c223147be88bd1932332c5a28cab179a53cc62c91d5249e2c0c6aa8df1161a37149d355efa7a222f44618c990922332c517916525f6290ca009753168a30744608f6718b238645f08b0324ae45a45e696151e7e53cc7ce924f17ee20dc27385eb0db65164bce87290e5a419c80c95eea7a3124466592fb145e290ca008b4511823e8460e8c31195645949e88491199623047b392d718b238645e688bd11823e846188c1d168a28bc8b292fb14865004ba98f6711722ad489c907f2c2a45bc8b88f3f1f3a45fc5f08f010256499465588c510ce193c58192ad25de5facbdc8bd52ac25b4c5f48c9727b21094a6795f926164f049ea53d196365f44a46961527a23d9c41b9504a7a322e455a92651e025a34a168f9d22fe316470c8be12f7222f458196d3300a4f645e693d0a783141cabe52d7906e541280ad17123a93d9e7b388bb266e22f27b3cf671179580661891b7184a46d49ec8c3924d25802772cbe11dc93d9e2498f66a8d722ec5648ea0a16b17cc85a4f67968a28bc8b288bb15924abcba9916f195623145e68f0f1ece3bbc32788bf16364c74908961514865f8499a92fb2f4e2c8ca358ccb202a28bc8b288bb15924abcba9916f168a2f347878f670c9e4c74b0a933525ae306c7ce8eef117e231423a820b021a41449e08ccb1d66484497d8a431636196c32c8c3119563f9c62c922b229e22e455a926502563be45818bd52ff2368482d91f7236e30949ec8c3928824f4c89a8c452ae25cfc5f05015918632647be97c917c253cc62c8b03202a56ec5ea93db270f522c8da546b917e231423a88bb041604348288087283e10cc09e946b270e5cdc1c8940d283236b47948d5908120a5a96bcf671dde196432d864f1d6622fc46284751176082c0869051278231647d08ccb24224bec517916515924abcba9916f168a2f34787931d2c2a4cd45218b1b186232ac7f38e1917c253cc91588b9156a453c9328ef91b262c0c5ea93db236e44d48bf944127b148ae2d7922b10424b5c7624eb39ece193c58d88c51dde22ec9088a43145e459456492af2fc24becbd38b232ea645bc5a28bcd1e1e4c74b0a9335117e32ac4608c1d1f3a3acc66596a9118632647be97c918b249d48ea957b2db65faa759c8bf118a11d445d820b021a4144043941f086604f4a3593872e6e0e44a0694191e5235642049396ad5323047d08c31145e459445d8ac9255e5d4c8b78b45179a3c3c7b3864f263a585499a8c1d1f3a45fc4628eef24224bec45f8475041604348288a431636196c32c8cab2782332cb548c972f923f9c62c92d7104222e455a92651df237345ea8f412a865b4c75956a99ece) (q (ReplayFast.packedGroup 6 0x330ca8c94032b5a373456397c916065452958c493256154c689e9409261d4ac67b388bd262223148b988c3256222fca988b4508ea2c6c7be88bd1932124466590071ece30c46558a2f22ca369c9608089041a2b1cc008b031fd24c74a468b0d2c2a2c8cc028be12ef622f47b3900f0922401c2f58f3910d24d4abbdcf3f156a4574b188ee518b24e4c60d97b923065dec9ee8c25231a364c8ca8f7722c241546619519280648dc6228c4724c655c43d1954ca7270b2cb8b964f26064a141779392b00b350c7f54da79ece12448b988bd168a4ac458d88c511863df464c8ccb195628bc8b28a4325f6500462c97d1291a58546d38ab5214250b4581980522723d9c6d38ab5145e290c9588b1b118a12448b988bd160660145a2916525f65004be89615291a4284a168c59118622fc7be8c99199632ac84597c91c322b1c60d8e291f3a2f5c6d091b52bf22f3482d513997c23b947228bcd270d369e7b38491200e22f48078f3910d217ac9a9c8530cb6419a807d00709223d9c62c82e3118a45cc46192b1117e2d1423a8b1b1efa22f464c8ccb195628bc8b2900f06e24b0404493532c9e2b1cc008b031b4e12242458be1263a5234bc896151e7e44e455a915d2d1a57547728e45179a4e1a807cf670922401c62c8b4525622c6c45f88c522e6230c7be88bd1932332c6558a2f22ca290c97d94012fa25234b0a9139156a4284a168b03231e2f345ea8da1300646d49c38be1201e5f24afc8ac71c52416a9c3cbd5270d44e63ac875b1dea502483352b1917a3d9c9888493168a28bc8b292b1156a3c24ba98b0324ae58548b48f67092244e405c9173117a193c46288c32836401c434850d1932332c782982b293631643ad875927623bd4244848b0e563f9cbd88bcd24763a04ac58c1b266a45247ce95e717c253cca4f83710c9e109461888c5025655f48df97952ae64c2c042917f20ba369c9ee8d711cf1579e1278d432bcd4ac67b38491117a401cbcec5eb10d23c14bce875b20cd44e62498a2f22ca290c97d94012ea645bc8038f67168a45cc45e8491118610944628f7d193232ac89c8491200e3d9c45e864f118a21a41b6824f09ce4ac436d8f053056526c3ac831f27623a7c3998f70a2732f84b448ab5227253e483f961522e23cfc62c84e7106e4ac436d864f10d214346658f050eb24ec477a872b1fce2f34a4f923b0b8653cc095966b0c624f6c5ea817f236a2fa497195f90d364f52b44c64f227a5a228b9c49122e622e44108f670bd6124c8175173892612447b39173200e2314b6c84911ece45cc80388c5049e350cb47916b0eb21d6c77a90672afe22f2b6cd6d922d61d6c3ac8ef520ce55fc45e56d9906e541445f947d08ea22f428696d91eb6091c126958f117e083405c88651dde4a140ed81e7249a4cf4b3b8e7d2a821d6c77a8e772b7e169c9fb96e7224a3aa46b98e78ab1f563c754918b2872451c83356d9917e022423a80b906e22194b4793512db239f409982792a820b8c8478eef28ea4f9cada86f71afa39e47e19106a3171d6cafb54398bea3bd47f39438a58322fc10680891fd211d41b892112a764b02b47c371117e02241068fe92d1d45ce7b39173262222f28b9c8bd09262d145178a4325f650042488ccb200e3d9c6188cab22ca45cc5f088372316541462c8bcd16365f44a4688b9156a58548508f3f29e63b945ea97f91d924bec7b390070922124c8b9918b106e541445c8b45156a42845e68a2f148650048b297d12c2a523479f8ee52ff22f545f094f3163622fc62c848b0912332c65592b325f63d9c8038491092645cc8c588372a0a22e45a28ab521422f345178a4328024594be89615291a3cfc77297f917aa2f84a7994f9163622fc62c8ccb1956231410592651606545478893d9291651048ba8f1724ea325ca0d8e2b2e3e587492752b3958e4acc8db93d928822c0c7888e292b3a4f149e48d551be2435c9234ec998363b248db8c2527b230e4a2093d3188a311c93195710f4e1e8c6e294dd2b3a4b74a894ec9968a4bec5218a2f29164b765818f10a5672fa4959948aa49f493c861571f917e082c942971f26053c5e65d8cbd24d23c5a8b9c49309223d9c8b988b90bd620848175401a80260028b9d08b09262d1497d8a430922332c8038f67186232ac5179165106e541462c8e19179a2ad460d8f09227253e4ba9907f22de58548b993351f3a462c45f8b1b21422f54bfc8da116064b7476488c508ea2f341b6826f049e422c2498cab086e5f24086820b0256431486d8c972c0257e482d95132c8e541cb2b93431b5a0d3cad24ec9958e38a482d95f9236e30949ec8c3928824f4c6228c4724c655c43d193551d915806b00922f2369462e958864f2afe3f9c8c55025997632f4bd483fb20494aceafc92b32b65462eb3b93b0a7a3093c1b696f4a00f124c45e8f672622401c1b888c51ece230480393d10922462ca3e88bf011208347f48475106e5344786824d11724f7c2f597b1101d51f645f8089041a3fa423a88372a0a0dc41ad80b911725344ae197b109ce3d6cbc0928526061cf4a3e8fd72a564dfc940518b968a462c3278b451ece4f44248883719962f848038c1d118232ac4628a2f22ca219c81d8c592a0a526cb858bcd110a21fc1b8835b0172570cbcd88b9156a42647fb8f090912122c2fd881f2ea6) (ReplayFast.packedGroup 6 0x193cb5d5547917a551c7b392c51dca5f2445c88bf0eae3ce44629521118621a47c1913d1fce3eccab18e771dde1c2497288bb04160434248905128b2494c462810d063a515479d57c9aa8e3d9c9628ee52a4222e4be48491220d5f2645f88c32f9222ea883c7571e7217ac7c19066add35ba4883561d84f25872710cb1b117e595c71095129dcb3b948de95471ece4b1445f87571e722314a908869297a3eccafb95631dde12447f38f2727621c249724f27917e08344618425118a22ecba7810d2a763c9ca0f967329823f941188fc51f9a090473c4ee5a37a551c7b387571e723e0c3da8fe71dca4a843848ef50922419a772cb452a8e3d9c9628a2f22ca4bec52194012fa258548de8be115925f8445d926528d63914a468f3f1dca2c6c45f8b032f82548446188c50922332c7c187571e7231647f38f7d10d23ecc7778bcd17aa522c8ba9705184e44d455a939b2f4d441645f91051a86083413780892836430c170925d1fd2512485651bda37a551c7b392c50eae3ce4a9088c3118a124421288bf10d252f47d99563110621f477796092c0e3e0c13788690a1a1d5c8338fe71dea3fdc38494f51bca0ae47338eff052e4a7ca2495110f223d747fe9558a37b551c7b392c52a42230c45f97c911755486aa38f672a421d5c8de90b5237651d285ac8b90d8a42d2a90cf672a8e1d5ca9088c51e7246f49ff8eef0cb6386c7b395470eae21a4a9091bd2492196c79c94d69c373f9c70d84912846484445d4e1b8cb646ec73b8fe710fa220c80c84e51c361ed43ab8869117e558c777820b021a04ac248932120a24824a158e9f0ae25e242bd92bb26364f2a70dc8bb1c3652ac97286d126361e2cbc4560786b609bc462960704765874ad28f1f29de0a8414f97fea9af3f9c2489422a49309bc46288bf2ac63bbc45d820b021a10dc095924909165d6ca0f96d72642535c6cb8f1d02fa05240a38dad048a372ca1d829ca847508c9d85751a8ea5c22882c0b9220a350cba89144aa8f2314aa388c111865cac45c90732f9e08ec90f80b906b63d9c248971704f609cc13c94c11cfe3bfab03c42506b609bc8829607303657448e794c0ae5741cc2f5921f118202e484c9716a0e722ec83988c52a8e230c90f8f672e5641cc4628f672a8e3964461572b91825cac7779210a0e722f47b3888b297a230490f9547117a193c45d88c3118a08ec7b3972b20e623041ad9547117a0b8c461823b0c9e3d9c7d98f2d1bee1d7c3ae88c509225f3c3628ef7205e51b48349149224619f479e913d1f8d41ce45c84252e9e511c83957cfaa8e22f47b388bf2f9e2314461958b892220dc327888b297a3ecc3ae875f1dea419cb96958b2cab452483457cf968a551c45e88c30922487c64c80b9183a28bc8b288bb15924abcba998132c2a5f3c5818b0d2caa50b47ce8ccb117e42243278f6711162c64460823b118a3df41ad8cab297a3ecca38972b18b21d743af8f2d298a37dc8a28be12f7255ac6128d932a2658a432786c51dee40bca369069179a45245ea912317d21a6cbb75547aa8e22f2894c8212251551e7b384912e12196432d95472ec6487c05c88c104de5c5abb1cfe727621c2497255479ece5c24327921f1dde231490888baaa43222c3278850af4f22ec105812b2dae052c9934effa7621c2497294f504de3bfa90fc8bd243e2c6c7b38f8325f6290c4608a2f2f4e124466595211c32551aa90c8c31932548445c8ab529f22c0cbb18c1d168a28bc52192fb28024594be89615291a4284a168f9d163622fc46088c518b238645f097b92c3630946c98e29158e38ac927971f2c395e9e5a28a2f14864beca009165243e5f44b0a948d117e3d9c60e88c1118a22ec564820b2fc25e9c2488e9d11722ad48a7966b17ae2c0ca168da130064614aa18e2b2e3e570c808831b30765caaaa1c8c116362b2466588c51ece4bec5218c1d168a32ac51788c3192e316470c9543184a5db4ab59025235954867c188c10bd6419c84c86592e564042aa3c8372e1219647f3954725ca1e34a5e524fa83622fc105924e9d3b22fc46288bb021a082c23a8f671f06230489e8e9d28363964b958eef0cb260eca90941f1fce021ca2c932d24a63574c2897109d3b22fc45d810d08ea230cb8488211dde1964c1d902f2d6e507c7b28fe7063a3a74a5e92cf1aba54ca72cc8bf1176082c460972506160c4c7f4971f2b85487e60e8a2f22ca290c97d94012ea63d9c94d8ac92fc25e9c83f916f168a58548b888c11c323cfc7ce8be118b22314327970911861244665823b1efa326428d888b05963e841ad8cab297a5cac3c191ff298a487c9aa94dd28d639145e68e589ecf3d9c45e931109265e7458d8f67145e4ac4b0188c522e6230c45e900711721244bf98b03161a2c8ca988b4522ca5d4c8b78bcd1e1e5f44b0a9335117e08340448fe908ea02e41b88f7d1932332c6558c592726306c7ce8d6d10d25a9a6b6cd6d2b762f546d091b5270e56b45f09513049e09bc7f596eb008a591c7aa8fc1019e0abc6dd842d2cfd5e767b38491117a4ac445c979d200d5fce9588493168a28bc8b28f672c065d4c8b788b909222f347878a4325f62acca7c97f320fe585499a900718b2429c462917311863df445e8c99199632acb4488bf163659245ea8da1300646d4bfc93dd231a46547bb916120aa))))) (q (q (q (ReplayFast.packedGroup 6 0xd643ad87591dea0db4845848909161434994884d26de30e46e1980b2e723c948df96dd2db63974800833d2f2146fe8a48a4304de22e42128b1b156a4bec5a28a2f2b9a37345989597158e199409591bf28ce5fd29b7cc310912122c24988b9084a609c623936f2bd2578c07b828f28f2077c864564386da21a428690610cb251d473e8dfb2c86393cb048f86a13f22fcbba9547118212344348493282622e4790836d04de23f4244848b084a20bc28691992a363bbc994909f06c650a4af682dd05c24ed4b2388b9188a4dbcaf4830301ee4ee40ea8d82ac8f591cbf7820d01124414ada96172d2e42fc0f8981123e656940a3920b046e3eac73c95ff068a5fdc6bc8f5b2626033c7c483ff0552434284fd547091a2304434951b2652466477784932bee3ce45a28a2f156a3c248b2948d2fa2585445f9775282622e47908bcd266a09bc61888fd0912122c2128c590a1a306c8af909f27a24414ada8ca926de59c48bc8f41246e500c75193f3105e575cab48ef51e954fce64c95191abe46547bb91612646460cb0b8cbb197a40a49f953d191725dd424584892a8e230424688690926504c79088bf0a1a457c881842504de427cafb8f392a362d145178ab51e124594a4697d12c2a2f3499a908b1862316497d8c1b21424f44460850d1fc255a480c53d1ab9a3d0464c980b1f3a4f746e18c392bc55fbe46084932a8e1234afb8f3910d2546c5a28a2f156a3c248b2948d2fa25854bba941311722f3499a908b1862316497d8c1b21423d047ce923728063a8cae6980b1b8630e4c138ecd1931591eaf696472fde595a8bccab51e122d148bc94dea13f2cc4b23909f28ce0a5aaf1c42504de56dc618916d304e500c622926326de57a41a195e301ee4e2c8ca8f7722c2460ca8c8ca92c12506c08283f127a2434cb2c964c9e43551c460848d10d2124c45c9775084a20bc28684e71e4228bc8b28ab51e125d4c8b797d1168a58548b88be12a8e230424688690926504c61888fd0912122c45c9775084a316445f8c1b0eb20b8c3ad8ef527625ce45e6919d0cb23c94a798c9920c25d748a490ed06e2593cb43979b2f22428c45c936f2bd256d40ed81e72771428e85188bf011208345fa930b051a56d46c081db2191428e8518b1b117e28bc55a8f0911722d14b46915d158e04ac8df9082a14759c482e926d214543b6aa388c1091a1d6c24987591dea5ce432c9061233a32645a28a2f156a3c248b297d12c2a2f845e694f32ea645bc8b88869282630c4bba8c5911724bec60d94f9214243b4a12926d1bda37c47ce8fd321453c868cc951b1e7257dc7908eef26525ce47f38ecd0f520d8c3d585f91dea32645e68e151c821c2c7f790ed0e7a379484895b50abe3e4481f86c31e7d3c8647e8493117e230424688692a8e143479091992a363ce4afb8eef2e723b3499185f919322f3470a90ed041a157c0f8942b25313cfeb788290a147370c9ee8c39304d43b65a28a2f156a3c248b297d12c2a2f84a79975322de45c4aa388c1091a21a4249941318621224245977518b222fc45c92fb183653e4850942524da3e749ee95a921da55c485150edb04e30e46e193c52792435cae65827a2da500c9e99826a1473714ae655a998364d5c61c916d280656a4c13cf631abe46547bb9161230656ac65e8da324b556a660d88c127a656a4c1355cd96362ad45a295ccb04f2f84c134d4b9a96458294ccf2125313a5644d881f1d295dd6460954711864674bba930f0eb617e42499738a57b17e42979547105e212c43d93b3102a4c6c6fd92bcaeeb551c4609775118646742498eccaadb3f9cab64e1f913a220442c4fe1aa8e46744608869105e14347f095691e42590c77a8e771fde138c2698dfb0a9639ec70f88130d921b0c370881b21455dd624688c1092657daa70c8c329c25dd48764d4ba30656ac7be8ca924b53b368338fe72ada3bd281cd039127e3b3270ace771fce58caae6d5131606463a8d8c081068a5baa6edce852ae559462fa96511de94216c2290851bb5551e2469546a4873e849e9925b18625ee48d596d3235e490c8d895cca2ff3e849e9925b18623074a8597b9235646c4b6992432b9b54648c895ab2b9943fe8c1951928065b4c8fbcbcd23ed39365e692b6a11b3e848c0577fa8025dfaae6d5cd211a3dda72ad5671caa445472692309caf3e8472b4e71ada6500a739ce731ce243fa957d165255e6002befd78b2f9a5f7aad5ccc52b55460e66195aaa36732748d94da197ae3682ae6cccb2b9946566659194a11b332c8465551aaa2460a7cecf9d230543a6874917ea0ff55448bf5181aaa246028a9d15320fd577eaef907ea3ef47dc70a52b7a3ee309aafcd5f9184d5d7ebaf88c4a09b413445f57d9afb24ada6a2cd451a9558260d096089d2f1edc74b4e35892638d2b81c4932e0545c68b88f3ea2d358548b48f3eae9f5d3c45d4f17af52575478b50c5821a10dc862561783e6585ac0cd14d303155a646088752ad145f645c95732bd200d4a3c500b8dee5f4a72ecadb15ba39748055547aa8e22f2935cbe124d5551eaa3931122fa551c7b388c10eae57728bed17d234e3d9caa397411186231445d917d2c3a493a8d3c8b92a8e2284248913d234e3a727dccfb91b9945f6aa3917d1ecd551e2499546b03f2f846e6981f293149ae9359498ad77) (ReplayFast.packedGroup 6 0x124c62c8c1b1182230c97481f3218a3f068a795132aa601247e0942906b24efa862cc971862368482e8f9d27ba4314ab9cc391b862f34c0550c591863f5464b8c3122da500c9c5964b232a32a47bb90c522c255cca699182a5d322ec095836d10d2082c97493272eba423c9268249285e0ca4a4e81b1206d57de4609547092620b4afb94590e561ca4a3a940924f157de6188c1b145e45947908ac9255e5d4c8b797d1168a58548b88ab522ba22ec45c92652d1a5ee47ce8be11c8a2c0c244848b091a124c62c88c125f657dcad496570eca2f34623926d2a2a500c75194991182595c1b192fb2b52551c45f95f705c61d6479088bb117220b443488fd092614348d5837125825e6c1ab8f6b101e4a143e787c91e8e50aca32900d109a51d470096531f4a37e47198e30a9333264a4c8d8d258207cc65495191abe46547bb9161230656ac7d4921924b5592e4618c971faa3a56a8c938b29cd595e97d95a91862306c51791651e422b24957975322de5f445a2961522e22ad48ae88bb11724994b4697b91f3a2f847228b030912122c246849318b2595c45c92fb2b5210944609547117e1234afb875b05c61d646188c1b145e45947908ac9255e5d4c8b797d1168a58548b88ab522ba22ec932968d2f723e745f08e45160621a42498c590a1a3f5474a8bcd24da5454a018ea323564b04654918d232a3ddc8b091832c8a592c45c8425025621a447e8489091630c462c850d2a8e50ac36192e923a641848be887b11024f4cac695c0ac973d74a88964b0cb25edca3a564b86e222e409584890916124c830964b2eba5a1c0be817923864c14b27565799324f74a4c92c1195236340f98bcd24da5454a0195191abe46547bb9161230656ac8148fa924b6588c90cd3c52431363697d949906e230c460d8a2f22ca3c8456492af2ea645bcbe88b452c2a45c455a915d117622e4932968d2f723e7462c93dd2b521094aa388bf091a57dc1718b1b160648b409588c110d223f4244848b0926143497491d31b1a41848be9687304e595c61c951322ad52666188c1b145e45947908ac9255e5d4c8b797d1168a58548b88ab522ba22ec45c92652d1a5ee47ce8c5927ba56a4581848d09262c6c4608a43229e455c61c916d2932500c7b18d5f232a352c7bb51ab9862306c51791651e422b24957975322de5f445a2961522e22ad48ae88bb11724994b4697b91f3a31645f08e45117e2c0caa38493091a2f34a8a94031d463f5497d95a9118257dc3ac812b10d212242458b1b0a1a290c8a7981f22ae46ac61c94991df646547bb9161230659147838ca9235e493caf48e7d005e51d4a3c55a99862306c51791651e422b24957975322de5f445a2961522e22ad48ae88bb11724994b4697b91f3a2f847228b032a8e12342498b1b18b223044618c971faa4f745e6951528064e2c8ca8f7722c2460ca8c8f6319524b04521914f2932455c61c55f7a5f63c8445d88bf117204acaa3882d1182123443488fd0926143470f919910b257dcac98f391dde4ba49948fe72e7250ac7b5946d179a5b8c3d487ab2b521434aa3956d263651d480c8df9254956a64618c992b520dc4044953b2d3a56d49388ecf2d0e481ca348e79238648c4742803526ba5f8c80655a99862306c51791651e422b24957975322de5f445a2961522e22ad48ae88bb11724994b4697b91f3a31645f08e45117e2c0ca8a94031d4649b4aa3848d09262c6c521914f303e455cad491ab187237ac6f794912d4253fc7cf973cadc7551c7ae8df928ea5b8c385860324623af47068ee2acd321a43629547118659a48f896651fde43542978e60a1ab143486a549998624f4cb508c45188e55c48d587a31b8a52628abcbe122ad5996b3288c29e43551c2468f211f26230489e930f092657dcae9501f8a1a551c80f8e150aba155c2a5501f8a5a196c80f4f219182551c790849329453c86aa388c109263c84bba875b0eb248ec6ef8fe72765539e8ca918329cd5dd645f97752a8e230424688690926504c45c917906da09bc79094911d1237ac47e8489091620bc28691992a363bbc994915f06c650a4af682dd05c2573c9da97ef2c2e08348829811264e5694a15920b046e38ecb158faaa2bf551c24688c110d2546c99491991dde22fcbba8493282622e48bc836d04de3c84a488e891bd623f4244848b084a14348af91032b6e573cb0897ef200208341a782dd05c20a6c9da9617302145e679084931182551c8bc87590eb63bd491d8ddf2e7145e62738a2f22ca2ad4784975322de5f445a2961522e22f8479094911d1237bc6f59547118212344348493282630c4244848b11725dd42128c59117e20bc60d91992a363ce4afb8ecd1dde45e499497391fce3264bdc8ef5179a3e74385926d27ba1cf46f2910124c6573c804803525020d4414b5101b04e30e46e1935729ba5734880820d23f93c86aa388c1091a21a4249941311fa22e4bba8425117e1434790826f06da427c3ac82e30eb64ecca14929f2c864ca49b7954711021d6c3ac850d233a4c3c80c92bd1bf64a929b7cc9926de08340448d432c9e5a1ca17924d2b6a5e1c73c8e852b6e482c809536faa8e230424688690926504c6188c1b168a28bc55a8f0922ca5234be89615117e5dd445c8f21179a4cd497d90a11e823e7462c93dd11fa427c1719429253e)) (q (ReplayFast.packedGroup 6 0x60062499800aa7b5624a9e5801a77a22ec2f59547105e40e4bb44fbb9f7622eabb4cf212a8e4e2c461823b0d8a17ac4178e1906b60b2c40a90991f265ce4273861127d2569429685012ed2153a9c5c82f2a093f564618c971faa4e2c7b194e6a77b3c849de98011c32551c29688bb21825944249848d1e9a51b49b086591f66595479258019e4222ec9de84931c32551c299852d30025ec42af9633276560065a28a2f22ca6004be896151e4238645f088bb11724bec55a90a11c8a290c9de852d28fa109411d84e70a5e22fc249848909161234563915922e2551c7d08c310a660d6c62c882f16362f34b0e926d20fe3a0c64c93dd238209ec1a9928504e642649d985f50bf61c2cb19923121221ee43d992812522109411d82cb2a8e582423a90c32dea5eb404396cd07aa362cc0c529199524a44286930f2b26390488b955b0eea38347ae903d2a224634a809195057a3ddcab291611b9a43fa8e0cb45145e4594c0097d12c2a3c8470c8be1117622e497d8ab5214239147d08c31158e45648b88bcd24da41fc62c8e8319324f749de852d28fa587452184250476139c2978493091a0b2caa3835b105e4fa48e095a528a63854a8885c50bea196479293b71f9e44748a48eb70dc21b447349183084a22fcaa3941b21864934bd680871fca5e4c7ab51839952460c32c84932a8e14348308f390ed61da47fe887b20d6483c7395183983a460c84394891872411c9e996449d073c8445c93bd0a5a51f4b0e8bcd084a08ec29792fb117e22ec24984890916123470c82cb2a8e14cc1ad882f233a5a6c70a8e771fce4c8c3dd93e91d061c2c94892851ed248c2a3ec8bb0926551c461947d2d3630729decf211172551c45d882f277a123424996fb0eba1d7c77a93b32b7e4a0c11d9547110e20bc7f393610b8a467432c8f25255635248a483f321c14a0e2499547117612349de96fb0ebe1d7477a88c3233a419a9ded3bd11724a0c60e947d084a3c8411d848d092623f4244848b1c320b2caa388bf06b622ec41792fb2b563c8470c88bb09ce4bec9de9283183a51f411d848d092623f45639159145e4594c0097d1168a58548b88fa1186259c45f082cb2a8e22fc1ad8c59156a22e4417827b2f621cac3948fe7239e4fa48e095a51c5242848c1923b28ea3bd48ce8f250346021c9f195891b4257148fb94891872411c7f78c991bee3a8cb7898270cd6215aad5d3b3101e5874741870b2c6617ec92692310f762f349488f69a50232a423a90c32c125eb404396cd29e260641ea8f68a77b123473f9283183a51f424988fd0912122c7909547117e22e445d882f25f6473c40785fb2c3a430c6548bcd25233c8411d8ac722b228bc8b298012fa22d14b0a8e1922e23e846188c1d2ce22f84165835b18b22ad48ae88b911762c6c45f954729e65094b6994031d4659149e98c3923065c5c9428b032c2e486cb18926d1b864f2494893d6a307307455a88b9117638a48509156a39f2b1c8ac8a2f22ca6004be88b452c2a3c8470c91711f4230c460e967117c20d6c62c8ab5117222ec45f954704f65ec48e78e292142430c6d095c523ee455c65496d31872411c8c8d3d31d465916b229191232a3ddc8b09183277a56aaa3ec48d09262b1c8ac8a2f22ca6004be88b452c2a3c8470c91711f4230c4b388be118b22ad48ae88b911762c6caa388c3192e3f549ee8bcd29e65094b6994032c964e2c654919528fa3ddc521916125f6460c8508f6324da4f4c61c91571b8658e46e64e29a5f6290c55a88b9158e22ec58d8a2f1c522c0c8c752839e423864165954706b622e445d850d091a124c8c5969b11864a0c3b5875927ea4eca941d5471176462c4348f212b263ce470f8fe720ce4ecc2fc92830e16445c3ba95470e1621a428688bb105e139cb1990910f66556c80f854b1c5e3fbab4dd19d2d363f9c3ac93b2a7eb08ec2739547105e09ec395872927d24704ad2923b2a2256249fa569ba33a3b3296dd2db1b855d3e45d821302565d3c086969b07b65b0a8c0d181292a5542790cf212a8e23044348757110e546a790cf211182551c24994a29e4323047909459aa8e12344348493105a44f4a2c872928ea54c44294f219e4222ec45f954711fa57dc845848d0912122c2498b45145e2b2495791652fa25854105948d163630c462c88c1183622e455a926502565d6c94e915d2d1a2c0ca16922d218a493c65492e9193258b4aa9804928520d646b795131b4241747ce9519179a602aa8cd3dd1b8630e4a8c562da5d2326479088bb117257dc94e90c5249e32a45a28a2f15924abc8b2948d2fa2585455a915d24ca5a34a1688bf04165d6caa3908b091a124c6188c59183623048a78da120ba3e749ee95191872370c5e6980aaa3330c48b694032a32357c8ca8f7722c2460cad58cbb197a58b492d52e99e4222ec45c95f7253a43149278ca9156a28bc58d88bf160648b45a28ac9255e4594a4697d12c2a4574932968d285a04ac8459547091a23f4244848b0926082c6188c591836230497481f32c463f047ea8da120ba3e7491b94031d4646348ca8f7722c2460cb22957327a5588e45d92632ae257a4b1184311f6d431655a8a2f11723c8458d88bb117e2c0c9168b4515924abc8b2948d2fa258548ae92652d1a50b4afb929d04165d6c095908b2a8e123447e84890916) (ReplayFast.packedGroup 6 0x5bec3ae82db0eae1c34416823b110e0d6c45f95991eca51d4ba88e811a924464a6290f328a609ec9429303305a48c46b58ed325025e4cb655453a8a64eac8879734a9df0d6ca7786c52a8e221c45f820b20220c6c18583191fe64ae4b3a8eef10aa42dc7565675acea4fc482854e7891a3c8470c88c324ca124cb8488672a8e221ca8d875d2b3251d26afd6d31ec74f74a018e94ac8b59147b18ca91abe3df4a7352659606499455988fd1e423864aa388bf105a457481897b125f65a6c56497e114862f3458d8b45145e5f64c06926b255e551c416915d20621ca439594750d8a124c8948501209d4abe64c9547117e1234249915d1e42386441690310e521caca3a8c59145e2d14b4d8ac917c2459495797d12c2a2f34a7988fd2f62290c97d93bd1636532c9369265156651ccb69940318623e848ac91710912122cbf0977f21d23a8cb258e4d18724f4ca2c917f1ec6542c65491b31efa417ab25c8c32c96208443396b71b46215a932cb45117e30c47908fa11c322f845e6969b159245645179165255e5f44b0a9171091253cc24588fd2a8e20b48ae90312f624bec58d8a43277a5f84bbf90e9299649b424687290e5651d413d965b09260d6c62c92652b4a2c0ca8a94031d4659a4b0e8425249e514c654964527a630e481e8f59225140f664c903d1d2959a6b349414a2bb23f4244848b092612347908e1917c22d1451791652d362b2495797d12c2a2f34a79915922e2551c45f8c591f4230c49de820b163622e455a926502564574b4695b9160649b487495d52a2a500c75192c12c3a493c654964527a630e47dc97172f624a14c168f472c2e50ac95b9513165e2cc4a4895072b2e1abc9858dc3183a607c2869547295220b479088672412207c3e794650cb25b8c3d4876b1c3e561ac0fd36719323a52960cc591e4238645a28bcd277a22e49328be1145e4594b4d8ac9255e5f44b0a94f3156a457445f8b032a2a500c6188fa122b245c4244848b163656e48748ea32d1a49b4249848d2a8e592c7ea8ca927a64b04c0f8c38a56f28bc957915d2d1a49b445f92b72b3a4f149e493d721ae11b4bfb90969f732f845178ac9255e2d1455a915d2d1a49b458d88bf303f290c8a792fb303e4adaa39cb1b28e63ee48fb526bb03e5f0c935503d997640f46d88df31c4257e2b4dd5471e4220b41ad848d2d363e4cb2d9031092636f413d87290e563f9cae1918b200a51d4280976928a23a24747569b979a5a6c64c8c59168a22fc6188f211f4238645f08a2f156a3c248b297532fa24ef445c8b0322d22c6c90d961529e6122c24490e927ba230cb0e924f195223f4249812b091a551c41682cb06b64becab393bd179a5a6c46188b91e4258749278ca9084a08ec64c88fd0912122c2498e1917c22d145179165156a3c24be8961529e65d4c45f8b0322d2499424682cb06b631647d08c312a8e09ecbd88d631b6a53e4745951524da500c83f90351d2a5914814903d27a6435c6f995cd1871559e40785f90bea1874ab3837101125c5c94296171f52124c5f0961529e6551caaa926d29be541cabd8c1d23164c3c7208e9929793ea6b6994031d2a40a47d48ea529d25bccb57910caacf4bec7908e1917c22d145179165156a3c24be8961529e65d4c9de88b9160645a4932848d2a8e20b462c8fa1186253e4745951524da500c83f90351d2a591465d8cbd27a62004ab38403080a371461c555589265554a398c1d2f5649e498796af1e5543a683f90e924da4f149e490d729bd57e6ace95f8ad3728bc55a8f0922ca5d4c7908e19168a5f449de88b9160645a47d08c312a8e1234249969b183a59c48ce88fd17c25854a799265105a0b2c1ad8c5916364bec98d8f6b101e482440f85f91f5a14b470a855f0f724fa43d994f9231e3a2c13c95872a2a544c936940326ae40d461c93d31faa3ebcb224fada77a551c7908e19105a124c1ad88bf0596123447e931b101e187c30e85f91ed6207c9048a2f156a3c248b29753168a5f4445c8b0322d23e84618969b183a59c48ce96151636486c62c8fad25825c5c654975f208a4a147f78f472c6650ac3dc87b32b0e537cbdc96d3280640d4b2587c91fee5a74885563389ce58cc9838e150aea51d4a348e131c693eb69de95471e423864416880f0c3a22e4095848d059622fc1ad820b1f5a1eec9f487b3250a09e41399327285641dc92787c91fee442c7c78ff926523d6c08394f0a0ef22fc7908e1905960d6c9de9547091a3eb49f492850f722f845a28a2f22ca2ad478497d12c2a53cc7d08c312ea622e4581916925f63a2c936907f18b24994a7c9515280640d4105964b1faa32a49e9810d2cea41dc61c8e9f2f113ebe9278ca8ad37462cb4d4fadaa8e58cc7d6531baa8e4674790827b0e521cacbd88fe727d251d480c931a9b8b4c2c6e295cdabf25734ace4ff7aa8e20b44078ff72412187430f8619103e1f248858faf288a3e427d6d5472766196c98d578989ce5e245178ab51e122d149de88b924ca53e4b46926d2a8e20b44078ff72412187c40f95871f5a57342bb95c9256d4c6e43384e72a8e479442b8e171c2621ec44086d10c3e5e2498d971aa77b22ec9de98010926570e7908e192a8e0d6c36285eb105e4e2c84c880f102a230cae18fdb0e5251b411d87bb2a220a6c7c997392b0a406428084e72a79))) (q (q (ReplayFast.packedGroup 6 0x5ea4b468b03278a3c5c61c92429af735ec0615397a34a3a14165803703ee0d84adf9099272e36acacd93e9290e08bc7ad93b51b0e409a6b2cd652a3a3f42bf3c8bb0bd65f9c89550b3a08622ec41b96250926123436d864f09ce2304165803703ee0d8424880af10ce54148f28e250bf6392413d97811b0e42ccafa91491db23954a6190b32292193c73d92210a0e59e276cc8c1047654041d68ed89c93139c9f497171c2e39247f392a09c4b139c41b82cb101e426483397b11c4957f645d883711865414273803703ee0d84adf880f21324e5cafe93e9241608bc9da8d87216657d4a9b938f1c7e3a1c81f8e7b1ca61ce2b0ed61d218537a67428de929264dd4be2565ba516596c46080af2fb9596e460965b092212342499043117620dcb8488c32e5258bc6e98e7f2ca2203ab84d7090cb2196cb289066acb7596c82188bb0bd6124c41b95bf2132583a945d04311764a2c9888b44a5174a2c4608bcd091a480c8218ac711722acc99c978d2e8a40bc58192572c2a4cd445d85eb214e124424980af106e541464c8c591ce24f1c52197b1101d4a2e94588c1015e5f72945d28b118202bcbd89043117622e441b9030a517410c45c88bb0bd6139c41b928b091a3a5c462902f1efa2acc99c978d179a124c5638a43278e3ecc431886110ce563464c958b1df93ece7d988b89dfb2f848218ac72e8a22ec85395df2c2a53cc77e9171183a23046558491091a124cb46926d18b242327d9d043117620dc246849320621cac39494751f6540be45c9043117617ac248849311862084817552386c200dc13795229c93392470b8ef4a5273e349498ecaa2db53cc60d8c31158e22ec8b6968d284a37cc9368f9d1a8e498a738cc31118230747d08b032ce25d1c9ee97b91ce2573a8b6cc31263a5854a79905d1f3a45b4931d3dd2806573a8b6cc31246e45b4931957118724d5496d55cf918a32ac7be8e94a11b41748465605a49a58126fac0871be9351e6188c1b118248dc8b68d472b9d3d0660d8f4124da306c460923722da35a47e9508da11a370ca448f62ab7b30c47d095bca9cf1244a7355d5a4362f84aea96db2f864c2c86655d5a4362f84aea984729e65ee482e947f29ed35568bd93351aaa37c471e9844add70204b7553c596062c6c90d8be1117e22f4b18926d27895796b0a95e4a78b370c9e293c91be2435c8ab8dc3282e544aaf2d7b92bca55ea77ed7451df95f7ebef9744ad0b5ee49368f9d1b8630e4b428eeb23215d1eba397eaa9cf22f4a73848d1142551c99b8657287e221c9b988c106b65d04461946f2cfa08ec87981ef305a0c2c1ab500ba016230299bd4e7266e4c4445d54e7a9ce551c8a9848d258a22e496484932df61d7cae952c5a2a6539c24692c50c9e551c7c180b9111a3c841ad91650476109424997032df65c24a3890f3298a4514ac588bb042604aca2996ff0f0e551c386882d244e1cdc2748dff1da64a04b7e8f42a8a709eca29558bab1650f28b2d547111a230c249903a9f073c8470c8f211f0608ec8a994e7091a4b1460e864f2a8e28bc8b28a4325f65004ba9916f111a0d6c62c8b4517c25664416929b11762b2416597e12d763264249848b091235247e3906521e6531496485c7279a22e455a914f2556577ca35842507e658548ab94471606438c8b897b92912395ca7183cf28064624b2296f720b25e84b6b56bb8f6a551c386882d2b32193c446903b2d76227444d8f652b42171c40692ab2066381c3f787f123ce59ecad787951c213e0e8a994e7091a551c4468f21118640ecb5d875d1c32226c44e88c310ce3e0c32795472b3220b43da91a31cee56842d385c710122034831974b2d0640cc3f792a72cf63de470851539e42539caa39153091a0d6c24994a3111240ec461864f2e065c9419a91ff211238445e6954711860ccc70c94dd145e459441680b92f6212348188ab51e125d4c8b78c1d1932124c5f08fa1186231645a28f0f22f659c49ee981318b2326460e8fa11862386419994dd17c228bc8b29547105a02e4bd8848d20622ad4784975322de2d14787917b2ce24f74461936711725c5c249837105964a1458192572c2a53cc82e96d328063a546548f0d26a211d4ba758139632604cb0a94f320ba5b4ca01964527a630e4581927b1b85454e7908e1922a644f4aa394e71ebe4b24517916514864beca00975322de2d145e68f0f105a2f841658fa118620d6c62c848d2cb6193c44496bd22b6307424988fd20625c0cae9903b2f3647fca6290710a2e32649aa83351f0a384456494dd2fc23a848bd95df24da59c4b0a8dc327ba3d04a448c39208e49928adc869261e456ab5ed5471112193c96486c5118620842d788672d765af49a392f51c8e3fbc81693e52032135ca075153979a3c8470c8be1168a28bc8b28a4325f65004ba98ab522a65854a79916f22e253e445c82cb1f4230c41ad8c5929ce551c85c823b0c9e222424684932c6e5c0c81d8c1d23fe41c4a628c992ce24d5419a93dd1c22537482e96d3280659149e98c391b862c0c9368e8b28d542e6aa394e711861234433864f1112124c42b4f039e0642e293dd27b24d9539e7908e1929cd49969e99644a9cf3c84a73954724ca12349de882d09265bec3ab82db2ea240c413d872b29dd5d46932848d1e42539c45f93bd041622e421295470926) (ReplayFast.packedGroup 6 0x214cbae92f528da5d241488353305a17ecafa8d872c1639e2a7dc361015e53ecbd8982d04f209ccb9985fb2c0948c641784932e723f9c9918ef51ed61c2ca3692310522361c80454bd9182469489e9043117620bc24884931186541445c93b5297a08d482188bb09261244246913d105e230ca8288b9006e07dc433847509ce4e5c2fc90f928da202c6c3937ca1f3124c7b590f90e521f74a3a8856a97b410c45d913d06c223042498491105e230ca8288b903ee00dca5e80af21de4bd4a3697491b0e0d4c8a696cea97b1234461919d09261244417950510ce214ca5e8e1f0cb621ec3ef87dd0fc25ce47f39231260e3bd47b587b31bca51b440f94e1264a0a4297ac4e7092620bc4619505117246744338f6b25ea09ec7f397b11c064fa4ad28e131f1a56247f74d49891a20bc24884932df61d743af8d491dea51b47a54d498ebe124c3ae93b304f63bd44439739233a19646a49078a27b44f4057848d06c2596c8f984931e0621a478251f385c650a2781c8bf208622ec78185f723e6410c45d8f030bf222fc89e940903ee0d84b2d80370a1a123443488c50926230c9ff91e508ea51d437b836d20161e1470c8faaa017386480591b10bd617e4a3a8eef12b609bc462848b091212442498f1d28da1ca440b4f03acb6124c2468f390922410c9d888ba9e3b0a5445f8f1d020a361c0f18f02a3e7231423a913d06da093ca04803706c209bc8f982b5084a596c43481f70a1a4c54b74848b09124664a8d8eef0f0a381409992c7264e0a8c10097ff2c425baca91513dacb644f482188bb106e124424996252f961d6c3ac8fe71dea203abe5c493091a21a4782513da27a22fca0481f72cb621a45e688c5208622ecbe5961d2ca22c0cb1885fb0bf217d49ac930f2292486c73f94832bf6150c76b521b917617e424685f5261e17dc5a285fb158e3abc55a88bf0922124c8cc8c591dde4c9c1068a43243632641d79439074a0ea496890d8ac63502445f913d2f9641d45819651118a58742128ab52cb62f3424684910926410c56388bb2c620b8c62c91692132583c8558a432fbe45b432c88bf03ee4fdc1d78ea9267e4d64861924d03c637d28b6cc9924364c445a25631891a596c2498f3922d3123482188bb092612449d8965aa4372c6c5f08ac711765e2c9e3931d243645a4b0a963122da5b6c8c05651acb612342488493208622ec3ab8f39231659449d8d18b20cd5f2e89e8ab5117e410c45d8837281207dc1b0965b006e1434246886924062f34462849109262b1c4618c972e12462cbe582e30eb23bd49d895bf213257c4833872b052a42ac9f4920b0cb2169c9fb923b1486608488a8ea92f164f1c98e93971cd62d140f681eb03ca5fa4bab938e9cd7306c7358c591862139c5f08cab2c2a4cd4a7994251f3a4f746a7903f0e72394c773901d11265b849b486e10a7e3fc29c7cd87271d353e6a78d532db6524cb468e951e82500a9cbc8bb106e46949cb95fcaf97410c45d848d09223164618965b0926462c46288bf08ea44f455a883717c250240fb8361015e00dc286886924062f34655848b09122b1c79c91e52f964c8c8338fe71dde2d14a1c8ef5102e07c47ad86f728da080410695351b0e290caf4978b278e4c74b0a933529e65f4c16594b306a64d8c88854b3806e0d84b07938f05d652cabe9cc1b2fa659c4a12939527ba48dca018e95273a0dac888832106aa02049c7513da812596c2488493208644f482188bb0926124441b85eb0a1a21a4a288814ac3b4694b0e513d917617acae75409acb622e482194091176124c24885eb227a49e4ae7c6590cb6419a8c0cbe129e6306c618926d2f7246049ee95cf280648dc6ed8d46acb7230470c88c12cb60b2c7d08c31251600dc0fb8c1d091a480c1b088c5091612242488493015e410c56388bb17c220dcb8b8e851be645ecb3892590c9e1b6ca4096251efe0b2c1b0848d0922124c05790431176219c8f2949b1c4a17ec72483532f02361c79a8329048e39e40378d7a9eff230cb9484252c5e499c6e9806d1efe030ca5d832f1ac9496692c8df31d0a20dc5f0803703ee30744608361179a32ac46280af117e4694b0e88c3192e541462c8ab527ba4ce48fc931d272e17dc5a2961529e64174b6994031d2a524cc128de8ae2f410c45d84e7106e2304165928b006e07dc1b088c50922124c05797170db642cc4619729084a08eca80962f24ce5f9c6e9806d1efe030c1978d652a495c5e82188bb106e2f84460965b05963e84618928b183a12349018bcd195623142488493158e22fc8d284752c3a230c64b88672a0a316455a93392bfa17dc5a297171d12492c93491f9263a585499a94f32ce24f7474a94032da64174a1297ab2fad5c5e82188bb0926124424688c12516596c16588bf234a2314b0e88c310ce57f42fb8b450bf620dca828ab518b2325c58d8be11f4230c401b81f7183a480c5e68cab091612240578ac72e2e09e413997812c0a361c521930b16065e2cbef93c722f6486c92b93c52ce25794b1890852912411c61c93dd1d2a3c5c9215717a08622ec2498491091a2304945965b059622fc8d288c52c3a230c43395fd0bee2d1441b9505156a316464b8b1b17c23e846188c1d24062f34655848b091202bc563971714865e2c9e3931d2c2a4cd4a7996712f4a4f74b6994031d2a)) (q (ReplayFast.packedGroup 5 0x410c45d92032316574c45c81f7084a00dc83a960f0742358486485fb305a426a901cbe1233a12349018361179a50a489e9043117620bc2488493015e2b1c4608c1d16063abcb7d8c311f4246949d8926718b217ac9c59031305a5cb464c97b12c5e3cccbda8a4315663a9c8fa90392f9a5e2c9e38b1b195241346aa95d52ce2357ab7dc48d227a1244249904311765bec3ae875f2766574cb1788b8a33b02bc8c390431176124c248848d227a230c8ce970921de3a14b6e97ab22f543be82188bb0926123424888c3227a5c248ce88c121de5f7c11794bd195150a6a148f39891a0b8c249913d0596230479c918b10d20b84248904311764674b9c95d3264657ec4615429815e0d84a148f4b00660d84246913d0922124c82188bb1a92462c8ce95d3118622e4b0781f7084a374c3ac93b31dea09ec7f395cf213650dc7924d49a08622ec89e83611a923d2cbd596dd1d0a23048bd93e9276145ee618848d24062f848bd8c1d11823e84b3891a5208622ec89e849118b22f344178493158e230c64b88672a0a4f7445c8ab503ee57f4859933929f617dc8fc8a43168a4c749e396152d1a5ee493696d31b86500cade8fd49e970d84057942920ea410c45d913d06c2352446091a51e9623048d2848d208622ec89e849106c235244178493015e3514a5e9267047658747f288b90bd64e2c7c9971d20624274411982d20ce5cb47f690df0e565ec47a9907d273e3f6c32d914323be452476087bb249a39d442b84e71c063d3c7098f911c2e56240858f8d224a161ca564f4b99525f7c9f49728a0eb410c45d8493091a124489e919d1186462cae988b920ea109401b81f7105e02bcb0782371ba61d649d98ef51fce3d2c32c85c51e4a3eec8a497211f92079cbdd93b49ba721a479c9738ac1f22e4212803703ee0d842488493015e583cc168dd3250a17d491a9230a7634694b9455d39f26574a8ced18b233a4ec4b7c8eccae5322e46e99728a7d3410c45d84e7118208ec1b0848d227a20bc2488493015e17ac9c58f932e3a40c484e8823207260b4833972d1fda5ec483e93e90cb63fcc8ef8e172b12215c7018e130dc221ec94957df918246947d08c1d091a410c45d913d092231646188be124060d845e6882f09262b1c46188672a0a467445c8ab503ee00dca7d8a432f165f7c9e390ef241608d411793f9276a5ce47b5946d26da361ca9b930b0fe645ecab293112bbe2c0c5a296152e8e5a127b5c82f1ed6545c13d8fe71c064fa47098fef1f195ce6429865b2e72598477a50ef91820d8487790431176124c248848d227a20bc4619505117200dc0fb919d10ce0d8405792310cb6) (q (ReplayFast.packedGroup 1 0x22fc246913d111240ec46194a31182193cb819471208622ec417823b2d8a5ca42f58ea69e733ce48ce80af230d46768ce83612852123489e84910926) (ReplayFast.packedGroup 0 0x22f4a7384931e72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040400900000000000a000000008000000088020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040400900000000000a000000008000000088020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040400900000000000a000000008000000088020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 91, 123, 157, 159, 204, 207, 218, 226, 235, 243] 0x808040400900000000000a000000008000000088020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

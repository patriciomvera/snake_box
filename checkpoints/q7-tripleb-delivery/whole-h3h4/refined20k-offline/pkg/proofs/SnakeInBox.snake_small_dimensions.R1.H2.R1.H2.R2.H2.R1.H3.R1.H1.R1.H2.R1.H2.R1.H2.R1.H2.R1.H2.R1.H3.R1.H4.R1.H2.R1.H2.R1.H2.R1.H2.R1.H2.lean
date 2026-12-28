import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19e3346584b)) (.fork (leaf 0xf61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4e891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1941a825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x116a2b)) (.fork (leaf 0x16a2644a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7506a)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c69857)) (.fork (leaf 0x20220430841) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf617c2d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394718a5)) (.fork (leaf 0x115195) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x17a2ec4e89b)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e43a869) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2c45682d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d86d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11318d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea19431845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846e8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde19c23827) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee35c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc568a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b617c2d81b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1d432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c52865)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2844f89b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc578a7)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12222408809)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6604c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744d895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f841) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10f18d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1141bd)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2102202402803004)) (.fork (leaf 0x1161a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xee19c31847) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422744a81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x14622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023e440879)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x14224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc35867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1151c7)) (.fork (leaf 0xe21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x19626c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f636c5d89b)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2e45a835)) (.fork (leaf 0xf21642a819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822844f821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b434865) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e434859) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5b036)) (.fork (leaf 0x1ca29451825) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe16c2b853)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce19431823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10d1d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c45688d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c434851) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1101d9)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17a2ec568ab)) (leaf 0x1161b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf61742d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x340380600a113826048020) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239471865)) (.fork (leaf 0x10f195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c31847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043c841) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19416825)) (.fork (leaf 0x1622b45588d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da394668c5)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10e1bd)) (.fork (leaf 0x1c61ac33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x79072)) (.fork (leaf 0x1111a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2844e895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0x10216d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc678af)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842f859) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234466851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xe21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0x15626c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b435865) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c48821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43a859) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c45682d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2b84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803)) (.fork (leaf 0x10d1a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x17626c4581b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2ac5382f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1942a835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b234464889)) (.fork (leaf 0xe21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11518d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43582d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1c22844f899) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1ee1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa25449815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c436831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2981b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10218428821) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x3603c0600b11582a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2d452835)) (.fork (leaf 0xf61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45682d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0xee1a433863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043e841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x110197) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc59833)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11218d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1161bd)) (.fork (leaf 0x10a163) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45582d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xba1542681d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a31461845)) (.fork (leaf 0xce18c23827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0x18622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10e1dd)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x85)) (.fork (leaf 0x1c62ac51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432845) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee19c2b847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842c851) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da394568a5)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2d452835)) (.fork (leaf 0xf617c2e85b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xea1a432845) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e434839) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2b45282d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1111e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x18620c21803)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b859)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc54831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2744d895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2bc5582f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac32863) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d236464889)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43d875) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x1121a1) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394718c5)) (.fork (leaf 0x111195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x19222424809)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x12781e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14227c4e89b)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x1ca2b452825) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4b857)) (.fork (leaf 0x20220438861) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1161f7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x300449d445b871a10d222cc8d115ba29d2229c4d1174e134a228c7830f1e0c22220c98705190d761ae8b3a887f20145a1442f85661662210cb3f095e12dc04084dd053d1076599812f0a6606b2205c31f0815106e59a8af51059104e09784ca88230fdc1f9829e836306c4599440f929a251c150440d939e274c150440b862e09fa200c96b12de0a321fdcb3504922e1c12243e192822cea1eec399072e09fa1edc44707af023407343d586c60da414f43d39f9a3f7216dc2db1c510f3e16d8e2687930b6c71243c385b6388a1d9c2db1c410ae615c8d3c875f0ae469d43ab857234e21d2c2b91a6d0e7e15c8d34826704cc6974387826634b21c1c1331a550dfe0998d2886fb04cc69342c3858634421b7c2c31a1d0db61618d0c86cf0b0c6854365858634221abc00b1a010d4617e8cae869f0bf4656434d85fa32aa1a5c2fd19510d260b88c8c85bf0b7c63e434385be31ea171c2e318dd0c061718c6c858f317c18082c718a10ce61808c4c86672cac3a8430f964e1d02186cb270c050c2e593860085bb2c9416e430996661f145e987c2860f0e8413f4305967614c417fc2f706a90bee3878711169d0b6e70e80011c3d0b6641c883b107a20fc150896112ca2d3a0d6c1ad16650b3659c833d005e0d12052c677014a2cd2161cd05054e341a099cd231a4a04c6098874f02662cd2098c13116650aee6898b7f1a290ae669882ab1a650ade6798cf116f2332a005c00b19be33ba005c30505760bf465882d519460bec64982df19060b6c15c82c3059a0b6415b800b1fb63f64609400b8016308215bc2b7185d0b6616c8c38859b0b3462342c38586315a15cc2b918cd0b6e16d8c7485770bf416a817105be0b8c6628cc7196a32bc64f8ca1192e323c63e8c6f05fe0b1c15d8c4f18a2312c61f817318790bfe62f82ff18b50c1617e82d502e2336c66e8ccb060633046578ca1191a32145b68c868607332c6598b7519690c061808c3b054630f2180c2bb187d0bfe3768b2e85fb32941548ca685ab05c417d8c9082e30bf417f82d5058e0aec6308c6318b6313c6288c4b187e05c461e42ff85c631c217ec2df18fd0bee17d82e305b631ca17dc2df19010b8e634800318d50b7e63b82a518f10b6e15c82d518c90ae616182b918a90b0e16682c318890b3616c82cd186d0b6616c82db1fb23f5c60842db8016307a16cc2b718590b5615c82c718a50ae616182b918850b0e16682c318690b3616682d51fae3f5460742d580163072166c2b718550b1e15c82bb18810ae616182b918650b0e16182c71faa3f4c60642c78016306a161c2b718510aee15c8c3105760b0c7e88fcf18110b0e0058c1685770adc61242b985720aec7e98fd118150aee0058c188573309c15bcb291845002e5928c14801300245e4800a856b00245e3800a856700245e2800a856300245e1800a855b00245dd800a800f00245cd800a800b00145af8006855700145ae8006855300145ad8006800700145ac8006800300045ab8002854f00045aa8002854b00045a98002854700045a8800285432cac5938b4a853f2ca45928b48851b2c9c5958b4684ff2c945948b4484c7002c591800884bb002c58f800884af2c54005423d9626002a11dcab7001508e655a800a846f29240054235948a002a119c8f1000d08be4768006845b23a4003422b9176000a114c8b70005089e45a8002844b22cc00142119162000a107c8ad0005082e4558002841322a40054205914e002a101c765000d07f63b0800683ef1d7c00341f38eb2001a0f7c757000d074e3aa800683a31c9c00141cd8e4a000a0e4c723000506be390800283571a2400341a98d02001a0d3c67f000d069631d8002834718e400141a18c6e000a0cfc62f000d06763168006832b189400341858bce000a0bfc5e3000505e62f0800282eb177c00141738bba000a0b8c5db000505be00385d9000905a600385d70009055e00385d50009051e00385d10009051600385cf0009050e00185cd0001050600185cb000104fe00185c9000104f600185c7000104ee00185c5000104e600185c3000104de00485bd001504d62d98008824316bc004411f8b2e002208ec5950011042e2c980088213164400441058a9a0022081c5490011038e2a3800881c3151400440df88d6002206ec4690011036e233800881b30c3400240d38616001205ec309000902ee183800481730c1400240b78606001205ac301000902ce17f800481630bf400240af85f60012056c2b5000102ae158800081530aa400440a78546002204ec2a10011026e0a38004810b0514002408382860012040c141000901fe09f800480fb04f4002407b8276001203cc139000901d609b800480e704d40024071820a0002037c0bd000901b605d800480d702e40024069816e0012033c0b500090196059800480c702c40024061815e001202fc0ad00090176055800480b70214000405980fe000202bc07d0001012e03c8000809301d4002403780e60012018c071000900be0378004805b01b4002402b80d60012014c0690009009e0338004804b0194002402380c60012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e00080130005003600080110005) (q (ReplayFast.packedGroup 6 0x2cd21a2c34516710cfe19f8b388d0329e459f467f94f62cfa33ec913167119ee53e8b3e8cf3245459c4677856a2c5a339c91916710d7e1af8b3a86ab0d5459d466b959a2d0a333cad11685198e5648b428cbf217c59b465d94e62cfa32dcad3168519665678b428cab2b2c5a146538dee2cba328c2a50c79193e37d8b2e8c9b1bc4597464b8df22cba320c6f3165d18fe4308b368c771bd4597463990b62cda271c857166d0db627184e916990d3659f8a990ace15f2171c36d069a33ec67e82b719be339466782e3018f32cc0638cb4869b337c1a64637966e21645f7885c8a9f2cdc439854e8c6b0fa420883f507e2072c0e78b4c86570c8c195827e8c67162409782b88c5f35d43e88d7687830e3420883c088b3116459f462d88f609fa315c037053d18a65a08baf0a0917962f28c5c869b0d34674448d891a3e8a313c48d1f4117762ee8c888bab175464c462582aa057418346239672010c024833e8c431ef4599461f922e2ce230ec21d17020882308ce9106d63a4a2e8c2a507321742306cdc51082371a303cee113aa3b8a302c91b008d180e59986191546156a300cb39067a02dc19f45ff8fbe07841508005053d17f6701829b1c0117ee6e98dd51b8a371c6dc8b991b6117de748894f1d2517ce4168b3486830d0459c45eb912e215a2f4c6ab10ad179e17b84d48b672cd42c480a1047d106e30e8b2e836b06d4599435b967e0b442b984ae86af03bc5b180ea869f162411f4349966a19d420d429b8536226c597429b966e0a6c59a889f165d0c0e33a86f085fb046c145818885ab1cc439a828b00720622161cb39032a067448942bb86b62cea15cc53d0b6505c615185e882670fd41f88b4c81973a441bd8e9280170aec2f382b902660b7c69082c3069e0d24005817105aa0bf46808d0306060d5c6598cf1190a032a1abcc8d19420d5c65a8cf3192e1b9c5974357995e32746568cc319ae337c6754349869232f41ab82b719a50d3e1ab82b7069e335c676800b1a05179e0af8d4a8577357c6ae85e70576353a2f3c2df1a3a0e1c1d7836f82be352216fc36f0bce0d3467682df069e33622f3ccff069a337c674434d85be3354669830305c70b1c65c42df858e0d2465f42c7869a179c2f582df05c6179416345eb8bba322a2f3c5d5193517962f28b2f18b2187462d45e5967617945978c5b0c3631622f2cb3318b6015462c45e39c1e001c70843299c920014725431d9cae0ca472b831d1cb10ca659c85e31cae0ca472c45e39676240472c45e1965e3c5422f8f168a3f147c2f08b3f1eee2a6c7ba451f96723dd428f8f768bc33dd42898f76891b12347cf85671f39123659f848c8bbf3ef415a8fbe86a33f140048fc6869f0d2466183510baa0b5464f4349869e177c2ee83488bbf175464e45dd990a0264643415f9a7e35040af8b408bb738f417c8e3a847f08fc59a45d9967e11bc21045d7824a06ec0da426f9b8a09bc6e345d5992a029464b45d39d163a7c7508e911d263a145d88e7a8ba3023c04345cf871e0b141df45cd96862b7c3fa8ad08b9703cc14f45c9942e284c5a745c792f6191c31e43898712253c59c45c5966a2cbc33486f3035620ca2e1cf5909ce3d6a0cfcb330f7e074c0cf82a08717078c5a641d39666156c0e987be87030e2c1c0829e8b832ccc44e874d0ab515be59a856f0b7f028414f45bd83c2061a2ddcb431592300c5684307873a0c1a124c249166916e62b38b3e8b6f2cbc35585b5912e1bc22d9c2f7099516c621e8b3882b7056c3ba8b368acf2b842b38b428b5f2cbc37a81a70b5b1c0415045a583ce07a413f45a396de087a2cec1510b33044c0dd818e8b2f093c08982208b2b07a40434593967e144423c84ae89bb137426f829e846f08dc1048257169d164628585171699163659d835f08be2cba2c3c95f12d20a820d3cb2f0dea069c378458380f2026c26843d587aa0cfa2beca75167d15be11f824500f215ae128829e8ac721cc43b84470ac3025c07340e18006077c07080768437086c5b4821e8a27144c5a0455f822a118a2adc7bb1665155626a8b85099d11064c484408a9f2cdc3b8880d10b11536481828c8a8b2cdc43985448a4314c4290454b966e224c402885c8a9314c4282454790e621622a2cb370ed61a5444b84768a8723144638b3f0a7715cc1db420b9672247c10589188a6f2e0c0d942798d2a2c2c13c885c893b127459c435986b22cea295cd7b1b2114a66e282551b8d149e51e8b4e8a4728cc4fe452185ee0d8228acbd10df5143659b876b10c1029e04e80a7042d11c657784708a131dc4283c7310e5113f67c482b11f1513ee77083f91dc513d65778af308cd13ce5668bf915a502960528b2e89af3ad476444c99e420ab479144b79f5212da262c8d1167d12ee41b8b3485670acc7d944b785663ec222fca3f08be2cea259c6f7179e1be216bc2d711aa2cfa254ca3f0c3211d2252cb3b0a620d6a250c6910c79127e1dd8ba107791276150840f11f622fc48c44998f961f3c5a744939eb213847ad448d9f3a15d47cf448b96722454600891285673eb41598fae88eb11d45974489901e20341464469930a11a223bc85b17f2218223ac6f117be1bca238caf3169d11ae4058809051911a64c1828c836f06dc59944679292252c5a7446591be24ea231c4b3174212d222ecb3b127a) (ReplayFast.packedGroup 6 0x18b618c80c30f1511e623c862c8ac30a2c2b0429d852e0a745a647af82a61e7c049849e86b72cfc08c851d05a20d6c5de84ac8f5b0b1415e414f8072030c0a780328f530bd415e47a7893e054c0c743db90e221b406083da81170a2c04580e68f4b0b2415e47a385360a642714153837606fc208414d829a054c271429585060a5435a47a1830e2e240c4479f837606fc14f479d812e0eda3cdcb3905a2147419e45758146157e045855e8acf159c2ba8b3e8f2b0a2c3c9c10d03111e2e01d816b00651e2635186508f0b0cb4197827e8f072f2c023844901ce025a3c0ca5114a60a323bfca5111be1b0a224c449141e2ce23beceef09f51dd659b876b10d6197a3b7cb370ef21ac4271476d8f361e1c32f476784da085a1b5c95f06d62ce23b2c4db0af21352077c0ef16d603a23b1c589025a132a3b0c0f70ebf024c07543c99e623c341e4475d9dce3be21d9c3b31dad1c4675e8ed68e1f3af476847059d2e3ab218ec31d1d011c0e7358e808bc739ac74343298bc60ca237ecdcb1bc11bee6e58de68df317946da46b39b3e36d2330cd9f1b750e7e1cf8d9082bf057c6b646459aa635b22fec15f1acd176e6a98d6687670ecc3888ebe87670e0c3878eae87070d2c2fe8e9886970c742ed8e82863b0c741a58383076638ca18ec31d1cd90d2e322834b0e0a37e2322c60b0e06378a305c6090dfa3732304c5e50df636da2f2c5e50df236822f2c39f0bca364a1cfc37d073e35f21bec15f06fa35a21b2c0c50ef21acc2f58b2e82bf0d940af8d548bff1f5c0ec85fe8a132cdc3bc88970d4e215a250c9850c8a0a943ff867109410a9e1538a53101a14222efca410c15147e520866089fb2ab43044461961a220a1c3cb0d144d0b8623082e0858f0b1c1c34339858e339419c85df19f10d9616383650a3e339a246c4fd091917862f0848c8eb73d5c7b347599eaa3d9a3abcf571ec91d567aa8f648ea33cdc7a4474f9e6e3d1a3a1cf050ba91d0676f8ef48e7f3b7477a47399dbe3bca39bcedd1de51cd675a8eca8e5f3a34751472b9d1e3a8a394ce8d1d491c9e7478ea48e4b0f0c73b42db9bda0b6a391cdef05b51c866e18dd68e3f37046eb471d9b86376238dcd991b55002e0058d88875f002c6c3438799ca0d92163c387058e32ea1c3ccb719a10d467da835086df3ed47dc42df85be35c21a1c2df1add002e16f800b1ae50b8e1a18d5685bf1c6c1b783af070e0b8c16f8d1e8e370d0c6ad4719868635621a8cfb706a10ace7d582b2891b3e6424646279f2a189a27ecf7309f917867b884fc8bbb3db42ee45d59e2617521e7cf11079d132678784c90bc23c6a264c4c91e4d1c46755870f9d2a17f673f85db863a39a21e1ce3907850eae71b83aa874b38d41d243299c620e0a18ec3b3063a0ca471785db1c7d0ca61948e4c863b0c7472d42db9bfe0b6a1bfcdfd06fd0d9e6fd83668bc737dc1a543b38e0a0ecc2f18df50bfa38122f1c5e31c251c166ef87039b921bf66d986fb9b3a1be66c785e59af20e7e6b2837d82be35421b2ccf70671057e2ef815f073e0df468b8cf506c9057e0af8d428bbf338c28fccb719990c06625830087a73124180435187a60d442ef8fc286a30d447e543d387a6147c2ef8fc08a3f0d447e444fd89fa3e1c28f8f7c89fb13f47c845dd8bba3e1428f8f7a8bbb13f47c745d58baa178478f45d589923caa1e7c3cf0bc23c721e7c4c91e510f261e485e11e310f262648f2487870f0c1e485db1c8d0f261948e5487870c7473143ab87560f0c2ed8e4487870ca472943ab863a39821d2c3a50756176c72143ab865239421d2c31d1cbd0e0e1c183a50bb639021d2c3291c9d0e0e18e8e5c85b70b6c1c185fd1c190e0e2f18e1a86ff0f3c1bf85fd1c150dfe2f18e1886cf0f241b385fd1c110d9e2f18e1686970f0c1a585fd1c0d0d2e2f18e1486870d0c1d582e31a360e0a1a1c15f1a8d0ce619c83a506fe0d9c68c433982be3512180c34b0baa17741a183010672179237bcf7f0a6a3e02321ca530e661ff4157445f88be2cba13cc29b04f1041e15381630252041a31ec2a50c8618f2043c2a50116021a37acb37112e17a2379cb37161217a22e3c2a50b8d1a4615286910b8d168e12781130b46165a283c2a70a0d165615280a3010d157e1528594855b2cfc26f855e84230ab44f08a4e811b0a940468393010d082e108820a8de30a94250441395ea2bdc2098b34895312a459746eb96862b7c5288aca8dcf1f5c0ec8cf319e21c342ff80f68dcb0fa45d383ea8dc7017c03683e68dc3062c5bd818c801322840048aa5147a2c72231c463167d11de23b8b36817f0aa405f46df8f7e2cca36ec7c516651b6e41a8b348db320c459a46c990662cd2363c7c116651b163e18b328d87000445e46c185622ae235dca77167d1ae600288f88d6f24ec59d46b590ba2cda354c859166d0cce0988332857b000415e4631800618c234ec2ad149d1a6648e8b388d27246c59c468f928a2cea346c94316751a2e49e8b3a8d1324fc59d44af895e2cfa343c2a7020d11b6156846c8d0b0aac3b34683854a021a19ec33d167100ce1518032836706cc599433b86762ce2256c4ad167d12c62588b3e896b12d459f41498556052203bc00300ed14162828b40855f0a9c394424384862cd2122c245166909061208b34800f001c1574247848e))) (q (q (ReplayFast.packedGroup 6 0x62a4bac09507751bfe73d8b3b1d363a742e7c5f71cce1c0a2dcc6a50b710786073806501d107666ba8d7703b2078414f4249871e0b1412485ce8b5b1bfc2d64971831201f40c5496b965e18ec5ed864a80ff086403f821c868b2ce4165834492d3186431d47ad871e0bd43d647ff81b20a7a20dc8970ffd015602a841b167524fe0358065042d17be66f82b6876b1a9c3b986150bdd02a605483b48363025c49f857301532ecc1db409d815202740d841b3966604940dd81b292170aac150487d975e116a423c78103951d0e59b86a1161218da171c87d1ac62ccc6a781c305c635ac6bf4719908e1d0a1e4c90b108e0f22264c8470991182e43e87188653214c19443a590a60e92180c87d0602182c6f343ab90a60eaa392c8530e490d0e43e834292cb21f4171415f860221f40af42df90fa0b7a1a5c87d10a60c041a5431d860221f4429831c8df321f418086f88c1321f4180860887070c0443e885307063ab22fec30110fa17f238dc30110fa182c6f0439f90fa0c041cf437d90fa0c041be42b790fa0c0415b45e590fa0c042f28dba8def002c38d43b390fa214c18083b28bc31bdc2f0448d8dee12322eec6f70bb91d4648587508e9f242c3a743cf908e0f3a2eac8471e0e17524b0c90b1e65257e4858f348cef288433b4687825a1a1a4a5c27f060e0bd41f14165967e0a7c26e82cf096100b60c4802d031d05860b0816504fd17ae2f58b36929310f4454484d8a52374a425c84d10960a824a2c0ed16c203aa4a1c97912f60a324a0c38d0822127a202c43d0076039a1fecdc504da371a18dc3fd080a2d3218ac315063609fa49fc0970ae60ed249ecb43100a2bd4331493b9026162449cc805166924de21d849e926b33cc3838cf087a73ae427d83d292672cd42c4812f0481215e59b8805166e152c4498bed10ad24c659988970db924be7b18f4b1e9d24b67ac844b1eb524ae14580e6925328bc4fe492781d22da40764925968214640a88504923f02441288220923b01142238560923704bc0da48958ae6225248ccb370c72197c3538488922f39f459d8e9f1d4224563088e851cca39ba22dc43b08b5244e1598627096e2402163c89310060b1a487c8fb11fe0a321d7c455071a0f8a005c87d075e002c6b081c280170d0c005490b96823cb42418f2e90fb344c08d8d148def1bdc5a0485390a621f459c49019f760d4247cc6a50cde194247bc62f1a9d23d617b88f38a62132a478c0390a2223be08c8188809f06940d1864c806b013c01a803288972a3454582a0888b11142258b4c91db229c3f9829e91d7029433a83e691d3117c51883ec902f205c59f48e780a62cbc5198b3a91cb23142be48e385ee11541f648e1807200ca46ecaf50b160fb241bcb350cd220da2d7cb2f0542183c2d748db965e1bfc334865291af00d402680328de319bc37848d59536144e2898b3e845f187c11786788c430bcc15e41ef83de1882385c4dd08a51c263858709169d234e2bc842e909f2ce4207884f0541233e26584d305de231e042829e8f932ccc3e4874b0611230659c840f0542233434c48bf82620c2243bc8770d3122f629a868891770dc414f409f8af62d32044c09f011122e60d481ab0c8122de3e482a0912b025c44a48b5824a137c22948b39b8a21146e348b18c5e358c2ed43d39d820ce676a8eea858f19bc2f942b7858e0adc19c430187a6011c18048af881e20ea456ce6f1d091b8e07580e70dc600ac14f48ab9eb22a347ad48a981d600ac07348a781260fdc24f41c39aea070c6bb44099dc2102477148a5854609fa451c4cf174a134a450cf3f1e9d227e04884dc913735d43ef8d769133366c6d1489582320862447cdc51092371a446c0f9053d222e08c84b491071b240f785f289772ccc59a874b097607f431046c391861b0a2a0c541166521fe6ba87d71aed21f671582d71c59211e784844d1e15136e26d884690f7234453f483f95ea19d41a481ef0d9120e641c883e90ef2f3434948619676117c344885f8c322cba42eccf319e2216e07b80fd053d2166157828c881b0a8420688dd139520fe41f8b4e8d073b64777408981121a0a42aceef1e01214e71582d31c592146029814e909f2334339484789b22d32421c047091520f66d18db89077187c5fd8672906f20f4364452d89b214b42694835965e28e459786750c321932419cb350e9620ec36d41f3840607cc36d48318c9e2f7431d45b98ce219422bbc5770b7120be06080c304fd20b659c8519008a0cf2122c24317060912413c28d0fa205c2412c29d0369205e39d8a8d0cb9204e2bf858b0cc52046052864c8fff21ac3b588628ffb00fc07e80e88feb062c5be81908fe70b3c1f983be8fd318043cf818a8fcf14d429886b68fcb040407f8b4c8fc71dec0ac84e28fbb138c5f686b48fb317b40b84247966a093c09182468fa31de43bb828c8f9f055413f47cb814a19323e2cb3315461f3c36f419f8d6e1a24116819e8f871dcc3b8828c8bdf17bc0b8457580721582045c0c101150e861d080c10ae91f06086814b0d0d1efe59a82510142090a3dec1a90356194a3ddcb3f15d6234435d41cb918a1b0a0e2c1c5039610423dcc48308de11f459f8adf0ca91ed614d82990d691e2e0df80430dc109265b783bc848f2cd41238b71049114de59985370361159e2b285670ca9) (ReplayFast.packedGroup 6 0xc721c1c853070512b659f8573023212b45de84ae95b7109c21683e295af2fcc32d4ad382621332568c29f08220b2c1de4acf8d2e28344fe4acd81420f9a485c90b053d22f629888bc85cf0e3c17382bc81df00fc0774acb8e9a190a474c45f11d2018c5034ac9966e1ddc37a4ac1968211f42824abb968211bc02dc5110a09015e02b805b07c52ae6098874d139a2cca031c3ed00c60f8a55bc57f0b16199a2e9ce8b0ba52ad659f811709be12d2559c6071d9922666e985fb0c1a2262558cb43100a2c1c5798658955f15cc10c4aad89de13c414f448389062d02555c6130d3d067e5998909033d256674889591d2526e62948dce906b13c44dc46dd906a2274597451b8a36235459c40cb9d223a4c06588ba8d8b1b7436280550a6a0d52554c86710ea2d3a553c449140a20b2550c0050541106e58487fb083526e627789b8953f23cc298807b80f6135254dc6710c991da609d813f0ed21cc43a68a7a952f294c2834a8d825e2732129c253049a2d324d6c12713592a1674885871d2529fe1d1866290a737cc1498df085bf214c16f8a7d1ad50b7e16f8d8294fb35d46bb8d63172635823eccea907463a9a34fc69f0fb129ee3c0885894f315dc56e83ba94ef1c3438982a094eb1a545974a738aee15443334a7188220faa536c1e709021a1a534c0970516299e10c8a65972a085a52fc0470516064252ecb3711221dec27140b3815e02cc1de40d981b202ec1de43d784fe20bc1eb42e985d20af252bc7fb0b422d0a33fcb3f0d762ff433f4a558d461a9c1464069838206f45a64065853e093c04a805d80ca01a402e80be949f0ae429e82f7177a1332526cd4f0c8a35fc6c081c31ac2176a431c69510c5292e7758eed0c0e3b34387405580aa2cba524c097043126f610f8b6f0441073e4b989bc838f071c0e78410948f37141348dc6877f0ef45b783be93d7117c4f549e7967e26f656e87509303224c27147218b4e2d0238ec7210e3a37146e38dbd1b622e646d74961967e2b7c2be495f940a25cc4fe4825801a004c18382f108aa0f8a3a8cb430caa2fdc32d474f96660fd41f8815310491c6638c87508bab17543a843a58baa1d3a1b3c36707490d0e1a18d8290a70b7c6c2475192be1d42264c95f1e890f0e2648ee71dfd0eae1d58853078639e2495c3ab1ce915061d58e72899313244b043cf9e060f3a29fc53f16762a9c2a046ad8d5a2cba423c141108d0cae195827f08f2279a3cec5730f3917c62bb89bc8bdb17b42f8892a90c311541888434907f20fc59a47a588aa21822a1c8c30a851dfe4c1877e8c431fe4324878888e711cc17a87a48c0b181459c4323864618823d6c31708fe1eb22dcc9810b7129164a9838112b2242a0e5c9870395277e7ac8f5b0b86277a163c2c7166920ee41d8b388fbb1f7459b40b18162034c266465781322c9c32b46458c161912521c38d08aa0bdc1f548e3871a238a520cae30cb128fe57a8658947b11fc51bc48104fd28d63fd865494532b745a1466b8f0219aa310c47f0c410e161c28f42944f3c041e7455b8c32156a0cfc617033d28863a68a20944725b45a14a218e660aba50fc7190e9d186e1ba8379169908761be839f0a56070c6b0405580aa186c599405d80ba018410e42dd85a60b7250eceeb1437258477e84c8916f2a147ad4245848a2cd2034c06900de0872032c06500d608723e6c7cd116d20064018801051924be00e801b10b9240679c8f3f1ea61d6c2f082b3120212dc313892f0bb921564498b2e870b257c76c8855079d0de674883791d250dd67498e9106ea0e143aecb3b0bee2ce21c4ce9117623a4a1bcc38906f22cea1e4c75d0791285659b876b1423224432f490596821464508454d920a1532508c505124a1dec5994689967628cc30c8688941f2cdc44488690d69282e5978a330c991b6659b84e317c2197a26dc6c917d21b6207dc4db01ea03ec26e4a07817a0a7a501cb351b5e1834500cdb91b9d245e29984d1174e27222e9c5d3122d175e2eb8b328ad700fc0df8192849f093c2b549ff808a0a2c07240b5899602d426945758876030c2ba49f380760cf24f6cb3716120a3424486af09c5176659f8573059e17622fdcdd50bf636bc6dc49eb96760c4c18244b389662cba4f3c2f1071e1e924f1c47f0f5127861628346916722cc44782a093bf13b45a6484b9b8a212c6e3434196720d045ce833e93bb00bc01b80e483bf076c0ef8b4c93b71804311829e93b3014414f49d79dde3d847808f51079e27564af8f4293a305544d849bd95ba26f24e7cb9d0775273629984ca939314cc26949c78d621abc14649b7966e1ac44db49c38236197216bc3e917460f9a169c2d305ae2ce24dfc3bf16d60ee24dec447012e0eea2a3cb370f86151a4dbc13d027226dc59b49b393662cfa4d8c519136126e62258003053d25f64be8b36936f21ac3e186a893671aec5f3867a936301140c443d596720c4c1ea49af8256132a4d6c081099d072e52881ca93570434145821892072ce4223882c8397240c0e540ed8082111c07649a982b614124d3cb370ff621ac31b499f83b6077c099499d85260862081c0db02062d32472cb3f051a1e04472498f931e2cda4cdc7d109c526663558b2e92fb22443b7428f851e25f24c8c6ab165d263e448877492fb0434016497782360632438c86b10e2)) (q (ReplayFast.packedGroup 6 0x11ce02a829b0c750ed647f83b4871f0e3c239430f82360c3a1b3c36716611bf64ea87d886531bf41944be7940a24a25e4ccf319e22f2442e42e585ca0af20a5c14b0f291c6e38d83289797025405f4b0b9b9e1bea1b3cbcb16150c06180836697c314ac33046fd8df214a437e4b61808e062219cc339079d06360c78b6103190b8e1718b48949b29345a44b519d3a2d425efc69511262e8a5eec1e1053d2f6e44886d897972f2c6e741218242042c5a64bd9871a10e421a4bd7881e1a225eac3ed11d6117c23a4bb18a562ec46bb466599e633c4332885c97a7113c5a64bd18fde260652a8980979f19bc3104bcd8556032a5e5c60d1b612ec66a78bb097872f0c1944bc9800a29da5e3c7f50322046c2be49b993722cd22f4c8930bd12d960de8b64978b13247a849559d2225547494bc396f61bf2313ce911d2625643134b8d8c1e25aa37fcd4f1666358c0e18b8c87132d441c486fe977f3a145c7410199e60404678485590aa2eee35680c509c52ee659885291b9d101e356827d09c50ffe7708ee307fe101c5a64bb7871a04cc372451d808a14725dac38d02660fb25d9c0f901f52ec6295821d0dce35d25d6c03f03212e9626084bf09be1ffa254c4a916752e7659c8045087a2e945ce4bab9bd20dfa5d3cf59155a3d6a5d2c08b06292e8e3f7886d0d692e8640088930db12e7659c804516a92e6e03a84ce973335fc5a44b97913622ca580c3150f510d8e1838b00868b0d8c1a24b938f7e2ab2343c10d0d0d17fe2ff8d76971f3a6c5a84665855629da31ec6650c792e362ed852a8783025c1e04b89808e011433c44039dc23b8c201840707fe077a5c2c8030de12e065ca824096ff14ac6d24b7d821a06425bdc52b0d6516fe20885be92172cc46e7852b07fa0762204cee11dc6102448545ad8cd216b24f4ce711d09242e4f4890a96f31acc1a34b779d362d4476043719d220dc47494b75900e001445947d79aea35dc0ec82a90fad2cc66d28daf140636e45984b719daa28722dfc3ed07d20bac2df4b6f9bca0d9a5b6c52b1b4a36e23ffc3ed00c61ffa3beced90e821df450f8a270eaa27547a88f6116d7177448942f185e20af22fac5f50c3d1f2659988910f91227e493803f113e2512225cf5908963d6a5b4cec31daa13ec7754b658512062a0b8ca55051a18540b8488d81e62232019c03b00652d8e52a8b5a96bf0a345aec6710c412d6e44b85eb17e218e25acc6111cc92d5e381870496ab2ce421e833c83fb07f459f4a3596862b8c51a425f9b8a097c6e34b53966e201450a456f965e28e433a8652848f091c2b749019012236e3a682ae90a7358459985fd11b5035e06b88528807102414f8ee108063b8a46dc52b11ee08722d7c8db0b5d214e06a81888de3191c37847d78fae1f7c150484d821a29b22c0c58f0b02196a2d6c16902ae16b43278bd111b5201e6e2826d1b8d17be093814883fb04642f741ef83fa07ba347c7d7031d0c7618e870487c32cec1f08bd10d1d189e4a982a0896f189c25b45ef8aee2b742574057857a015c13f40c7818e17ba10ec807018e08723ecc84d12011c163ec87048603031c40383008e6b1f6439a44d78fb2135a0afc0c702bd0c76063880706391be606388070df1182606388070c1117f606385fc8e37031c403871a873f031c403839e86fb031c1be42b7818e0ada295c8070a55179640380c70bc91bde40386f68017201c0058d991b590ece3ec8807018e214c1d942b3909a0aca25bc84d096d2d463ec8eb09697201c6cb4b49900e36525a3c7d91d650a1614281bd031d20b659788930b5a145628a865287072ce421e882c8697201c3ec80c706961c1458d8382922721342468912968b14a46d7444b955a0aa42254b3d8aee025c0544b319ba2366c3594b2d80460d82595caad09992ca62c48a8c84cb09945a646fb8df60d9a557cb4315be28d21f2c45f14620f9228ec51d031104460888aae964f0e544b983bc94ff19646038a7e964b043c0c44b2385ea0f9a590cb2f146625a2253c06d006e281a251c4a3094e0eda58fc0850102064258ecb4312e6290249cc57f0b1224e45a14b1b9cf60e2473e484d9f4a162c7d345879b7e17ea13bc40f0b0e2cec298832505ee11541af41c7853609dc35a41c5838a071c0994841814a193a12fc84104be2cd2136c26d04d20a7a403cd8b03da36320facb351b6236f442641ed83ea2cdc40381ed16690dae748836b1d25246644b891886d3010c1b4834087ab010c1ea4b1993aa3d42484c90712120a324f9c44713e5010622380408f9f05743e74b178b462c5a1a3c6fd065101060208346962f093c14f809504412c561f58b7107d9096e6e2825b1b8d2c4e145891e96232ebc21a49e5888e2792587ccf319e21c5c38a8b4e820f04440834b0d8bde031a585cda51b7226e2583c5411d11222e59f851111152c0e08c8a68960309fc05183e295ff1ff414f47f78fee1fe41464afd8a3619f257dc7e50c752be608d81190af9279616881b09217100c4f2890a88432cfc14f82cf08412bde01b80ee95e32cdc436863695db2cdc3fd863687033a441c08e9295d70d9c6e78de495d33a445228e9295cf0e3c13f4ae587c62ecc1f24ae18d26011a56bcad70cc50d9e42983668653214c194437f90a60dfa391c8530e450b6e42982da8697214c1a5431d90a6) (ReplayFast.packedGroup 6 0x260421a8c0b0b610176127805d053d2a5e3198a96817f024405f410784fe16940834a7b874229ec13f4c118d46215a54bca97165d17e650c85f909152a5e54b87210a721dcc2d08b430ee2250c59a8a2110ae1a8c55c8b3f00b52ae65a18add18212a5e59785a114422cd45a1880515722a5c59f853900b52a5e17b8b4315ba2a5c3a8872114a2260255cc539166a2ae402d486390e6218a1bbc05106ee0d8255cc5a11686300c4028a21167e0bdc54b8b2f12f220143908980952f2a5c5298ab71571302e59f8a990e62294c22c4a3f9686201451f49c9825e27225e0c0bb17812fae0568a3697c713b42738b4c94cb1aac5188a64978302bc2664a658a9a257a520cb430ff629024ceca6513392ee60a88aba976320bc21a4b5f8102085a43bc8730d2a11da02dc15100b5125e24b84d4880310045af416382d6058a135c8771671099e1358267053d2e760e18b988d331a6459c4b859ed217725b4c967169d2d8609289c886f3399459c8b8f168e0de4605469986aa0d8447e894f0d3122de45b8f58857702bc05b82ba80bb024402e46fd9d863ce45b48ed514363bc451383a50df92c0602a864c954f0a4c43980e68fef21ac3fb86a89403368c5008b6e916319145cc88b116910c0e4498302954302bc05b836082c7058c13f4a7b80a618b24acc7fb10d6254e3548be30cbd22ce0c281af1285052e59c8b9d008a052a394ce7b16761cbc3948e911d26256474489530a8222cc531cdcf06fd29864228aa104d928862d48b4093db2c0413f49238c4e2e3a490c54117711d263a4872d14f5242e38380f081d3011421e80e891df19d4364488f965e224c2d74437886e113c58845358a6a2d02063c0c70a662d02347c92312d51a1674f87348b9f0d1c306826e88d739c42e98e850e6a173c3be41c988d607241a445c184de1be42e045cf971e173c5a8463d8bee399a2e0c60d068d0c8614589b085e30c84178453f967639ec2fb8b56818f031c2d08b40895b223c1fe85fe818f031c59d85311681031e59984ad1686031c4bd89790fa22cd4402853f1682169c2d48b2f09ff2ccc30c85c1130112ee4bd89430f022882256cb370b4e2d020fecb3b1cfa18445df40c7818e2cd45a08beb178207f42d48b4083fb13dc5a18af5095a20140fe8658895b2d042d38b3683fb2b740fe4235936a0e345d840c7968213dc06384ac83df0a2c47740c7966a2d045f58b43182a2b742d4875114a6294406381ef14aa2cba0f7cb350b4e16a452888051666224427187d1165e19bc32889a2818f2d045f58b43182a2cd456e85a90ea2294452980c714aa2cba063cd4f12ca0b7c0058b3516662d045f58b4309fe305440285311676169c53b85a915ba1d4432c85350a0213dc0f786851b36369c38e8daf1b7a23447c98f691e9639ec04b828b1dee162c52885f71bb622446b08d6b0c6e138c3e880c70c7a176c5a48da3113236e45d5890b07562dbc397892b1d123a7c39a8235170a2cba11ac68f08562cbc4f1866f0c3220bc327864d097604343ca8209046a09dc4d880470cfa243654a890c8d1f0a2c7668bef1cca39bc7428b8f0d1e3ce43be8f591eb60e3421d84c109de13c4371468f8516298c08c8b6109151a165288a53100a1a145e78b2e8d0b1f444c08b2e83df2d0c4028add0b521d445288a5314ee23442d38b331122109c20f842d08662a9c4f688fd138e278c3e8829512be0a9431e8097182e2fbc07380390c0a2e2413f827712422964530810d0e9607bc3478684982f234456e85c70c8e02945d889b4982b2d042d38b369827217c50544b98a2204642b984b898231e043a849ed968620144488b09039e25f45298a5113d9303e4598003100d2ec61fc86e486a32cbc66f8bb085670acc1a84c0d9612148a605c265068d2e165c287d0981319bc3264c018c32069a34fc8970eee1f4452a8a9a8c2f185c34f45238d56148a5ffceeb079d2fee4958e8897f300fc3704bcd979a2a12486ca8f08e121660528ae4909b0a2c4868af913611e4e3e8885882ab0554426433188160cc43c94bf592e20a7a53bcb3906320e0a501ca0316dd1f566798a7719e11f4e3e987d5169d037e06f8b4c97e70adc2ed4bb99d122e5e74f8b4a92172ee44858dcf0a5600145cb4bef808a10f40734bed99e61f946784beb8b422d023becbe90ef92f9e6cd8da30cc22ee210ac28b042a26c25b5cedb1ddd07766ba81dd1aed2d1e2f18b8f16a217dc73e87028d5f1abc5f3483581ee0a7a137cd9b0c120d1c5a2871a84cb37146e3826f04c917fe2ff8d748fb33d6441a8f5a8ed313243ec8f5109263d843ad8b6a8b5b16b45974723828620243b443ab8e460eaa16dc2db07551c96391872486df0b6c39242b385660dba39acb470e692fa65a38ec696972d1c762434386862d2a16fc2df16950dfe6f5837e969336045a443c188760f020cfc19f16751b1618486c491d328c4474498193022cda5e8cbd1166d2e865d08b3696c72d8c59b4ba397462cda343c1e70d0d17a62f48b3696b72d6c59b436986d22ce24f9c9f3167129fe53f8b4295571de455544c58a322ce428d8511098a122a20dc6ab083527ae51989ea87df0fdc2c4838d08aa028417b83ee839f073c5a145d9803a00642ec4847827a211a440c29311011216241848497bf2f7c59b41c78d5a071a173c2c105cd)))) (q (q (ReplayFast.packedGroup 6 0x358c6b58b991b5236946df85fb175624ac744800b0e3a0eac393887d082e10dc2cf859b1dee371c0a58669105636bc22c8b391cce0cfc73785d31d0a1cd41bf8b8f16a23a4c3818a45068e024435984710cb5052e22f841708ea0a2c2ce814b17b90dc620b843702a23ce459f859f0b363bdc76684f9090211fc13f8371008a00fc59c8e650bee39bc74f8e850e6a2e3c3be837f0c1e112a1b8c9731dee25b476683a11b5e376c370808b037a07045ef89df04ca366c5bc846a86d724943148b390a3615f4468867b035e22cc0fb894314aa18540ba81a7115d0b0e59d845510fa2d0459d81cf1a9e259416f800b0386115466f82b70c8a2e646d4871d165e224c0a8853317720c1402880551e96376c7b486ad10aa149c3e889250c5218cc6b186ff1cca146c6d78b311b4a0dbc6de8b6f0bf639bc5d58e850a823a2439385d30e6a0b0c5c7837506e20dac1bc86650df21acc2388cca85872cfc59c88d11e723b343be8ba708960fdc4ca8a4305862102293c48108fe20ba277c155050a20ba25dcb2f141e223c43c8a2d0a4d11c65ef8d9a88b315f44b683a312e63d2c43e845f086e054459f85331dee300c2fb88d108b219fc74f873506fe2e3c7428e6f1cca213448886e10d1a06f417c8be309990dfe79c8ecd0efa3d644ef8ba7097a0a2407983f717aa1d7a157c2a71a9e25940e1897b12f206643e88d631ad62e645a0815118422cfc2d3897314422cbc66f82b70dfe2f9c598828b17be0e840aa887d082e0a1413f82a30072250c3c080e7035e084c2be8188850b0bd423f8b2883332cbc5a082a71842169c51088051126254c36c8cdf1a9e259416f800b03862c343228b991b521c744b98b41167e25e42d3898114a630744b68c03156e0a4c4bd813b0e920e8c21b8ddb1dee066430686430e6612ec09888291ac61bfc6d78da5166236f42fd8b6f06fe24ac1d58e890e4e15f479c8f4b1682052c6658b4102a2070c6a785330b423e4c2cf8baf0b363da476685050b3a2f2437c834708d63d644ef84bd037a0a140c58213007e1b8c20b87fe83332adc1498b4102a214cc2cf859b033210f402285190dc20bf40f081bd0f3e0abc17784708333353c4b282df0386332c5868645173236a46cd8da31b7e17ec005871d1682169c6ed8bab07560a4c0a88f390a663d2c2d08f930b3e2ebc2cd8f691d9a2ce473285f70a821cbc7448e9f0e6a066428d85050b3a2f2410e8be716de39bc7428b8f0efa3d647ad843b012e13bc25e86e28333353c4b282df03862c343228b991b52366c6d18dbf0bf6002c38e85a71bb62eac1d58b390bee1cbc73285411d123a7c39a8b3f11a20a4c79c8af90cf6207c0a881c31a9e14cc7a5804714be06240de81bb09f22f8c4ef891709aa1df40cc82ef171e358c42e8e85060239ba40fc48b13291ca62c483a102aa252a2bec5190a36116459c414b8a660bbc05a8bc1099a13e40a584ef0cfd11c61b68ad2854f2d042d38a2112f225ec40287c3165e254c14989591b361bdc4b9896d16820e8c4028a2112f225ec3e18855086e073c6108f39167e3d2c2d38ddb0b423e4c2cf859b1ed23bdc7668c03112626044a9886318160a9c3988a530e46219c43a8b391cce30746b18b0d1052207c3058daf1b8e0b7c6b5871f1b4e2e741b78dbd1b4622646dc8bab1b9e1ca42a08b6f1cde174c7428735132e15f435d8a9108e225545c7877d012e3d644ef894906ae03cc5564c21968214cc5d78bb897b71f445ed4c1f9ec223c62ee88f0983b16a42d085ba8ff31fe43284c1b966606d405a879e907f2cd4449883e98330e840aa878494db0e845368784982f06fc01f8bc6820f0e84083471b9b621c6a5a2cb3f08de137444549138d461f72083c479020d14fe732853e91e328844894769900a198a37dc28b11e114ae7a5876886032c343058d6b1732176c2958be71b3618241808b450df530565238bc8839f0c940e748399072257416c44df8f862562258c45500a2014c18387fe822f045c26f84b098232d0c56e8a96959f1534567434f966a04bc1a74b69876a0a324b1c96316d1073e0e7846f039e14e402d4a978f02195245dc37b117529ee08b8269042d1d9e0488766946f04bc59a481191262014431458f887a20bc430454783da07942a341cf839e2cba1cec4890ca9073e1ce8483167e16842c78a21087a073c59a848108fe29ea0e7c1cf146d0236408808c873b2cfc2c785a1152e18cc59a42f1873a0bc254bc43d1686288451b86ab0e42215a51bcb430b4e28dc42b83a30d5a218232dc28b17dd16c626b87368b1f2cbc2d08b430b622cfc56e8a211822120c32a81ed167223444d9865b0ea22cd42c78503166a0e8429c8a97090211fc13f882f006930462d885a1167e28842d38a370c662cd251bcb4310ae30443538ab88b632ce42d08b43181628842d889790746250c2d38a550546215c59a83a10c660c8c51b4beb853a092a4cec29313391c56679871519e12e4e17c84d48b630c942d88b2e952f2cd417b812f172613322d8c5b108de2a5a2d8ca970b4228842d880ad166a0e840b1848305a62d0c59f8add136614e42c482f7090204bc5f58a7b105e13345e082a3006a2ce4278829f18161efc4a181ed0ca916c622a88930b422d0c4028a97090611bc59f8add144219540e7897b12f20e8c3e185a7080e) (q (ReplayFast.packedGroup 6 0x184c413435388be0d4c22e4343868635d416f89651a9e2e446bb496f887628921cac39513150c36023830c8617011c18546af860e27b2198cba906610e7e4b786ae82970e7c0a54b9d97b62cda34fc69f165d0e0e1c18b4080b7016c5a0412382462cca5c3c32516812de62998bb892b3256459b4117822e2cfa181c303165d21de43b8b368c2f1de430b4a619686199c602865489b7136c59a48f991f22cda279c4f31685207e4c4881e89df13bc5a04851864e2142424c84914c1254e4a98b36880f28842034b5d92de2d72458c8b114992d865e98bb4812b02541614b31803200540ec4b15803e006c0ec4ad3808a1e5254ec29b112608fa544c2cb07e60efa524c0a5129528fe02380e6939f0a4c43688a8933326643da49ab8aee2b7c04b89aa87d70fcc1df80af07d524662088b148f6f1edc22e48c7896a231c0c7419987c60294597889703311e4e1af802906a91da63b48b42873b0e745a1435d96760d745b3835e8a770b4429d474792322cda396c7470e5a1e4a1bccb3f0ae62cfc1648378936f13545c384d08433023c0f482188c63253431849a794722cba25cc46f053e137416784b892eb2cbc30986a70b6925863fd8adf0ccd231e01688c692b70c9459d4949823629a207dc0fb176603cc26e493d81b202cc26842e985820ba220ac56d082a25d2492c2c50645248e28c834092230b4c1de41ad836a009c0d648f98c722fc427148b9812a22ce1fb83ba911322245a148af83da20143fd859716691016417840504fd1fde59b8b090ff626dc3fb489996862c244bf8889947e301c49e48658f022d0a0dcc3a312e60efa0b0c27f02c2014c0dc48639676115418247419db61d0450f87550bc20acc25b85dd1ec23d444ea8a2709f63bba2b2c5770aca199a426cb3b08be16345b3835c8a272a742894841966e1a54578483982b21dec59b4829967623f45eb407b80f6132a40fc80b11f11fc620e81b5004e233a3a4cb3b0a620bcc1aa46a985ee2a7a321c2bf05d117ee59b87fb0ee9052e0a58b6e8bdf0a7c26e8b6088cb28bc23245e5915210421eacb390a32005400b83d48ba72cdc25d86f48b272fe414f457d851629222aac73d12c1048e0dd812289df14e418989248247048c0da4471966611c420844bb8ef61412258c2f911be2b92153c1bb037e1e7c17782a688eb05443f18b3280b714e402d447182461d3a235c8d50a09116659b886511121ad2221cb370fa21bd21dccb370ff618dc4d3829312e10e0e299892486ff0a2c127805d0226086a1bccb3f0232164a1bac8fd12bd0b6641c895b05b10dc622381e086d701b402f83e886cf1fc446d42c3939e0ee2157c60b1666358c6b58b9c84e3368c0fa8dbf1131080e14981ed04e21aa20d7c0550c320c120ccc619141505ce26e829f049e17ba081c45505ee018a04ecb39008a07843f4404d944225b41d18c03100a2d042d38baf0a66013473e8e7b08aa0bdc5dc8151167e0664314809d12da0bdc22a83a312f225ec601880500c62adc3c08a53035e05d42628994813b027400c801f04062adc153409d968214cc0268e7b039e2ebc0cc89250b4e25b45dc8b3f167223440a886290a360bdc22a8e7d0b3e166c51083a3180620143cf809d0a3625cc1d1897912f6300c40287d11122215432f84e316220a4c22184c5008e05cc3c08bc6813b080c60e8ab70cf623742aa88f5153e13b4556812b0962305c1b0809d02050a9e3ff8554840725e44bd88050f02294c0d78175098a26520d7c981165d06665a0804d1cf625cc22a852710f9052e586860b1ad62e646d285e506ce0c02026cb4112e616847c9859f175e166c2d38a211dee25b44bc897b100a0b0c5a085330b4e376c4b985a11f262ebc7b48a211dee25b4766897912f6201461082a71a9e070c4b282df0016013435688550fa22cbc66f8d630a960adc6b586ff173236946d48dbf0bf61c745d583ab029613bc598414b96de24ac74485270e4e249459c8e650bee3a7c39a8e6f177e337c59786ad03863ce459f8f4b1bb62fa43be8ed91eb23d6c45588b70e821bf42788a8b15121c145e487030976332c2e786f909de36ba026c2a712f225ec0cc87d1009a1bfc66f82b6809b2d044bd819902a2308459f8533009a120c3c0862902ea13144ca404d92e62d046108979033221f4597889308be054459f8533175e300c1b5896d12e628844028c03156e2d041d18f690b423e4c7a58c210b4e376c1578b6f054e353c4b282df038625ec4bc81990fa2358c6b58b991b5236946df85fb175624ac744800b0e3a0eac393887d165e224c1b88b41054e25ec0cc815118422cfc5d782a3029e00e44a18781035e15f402681970dc101364b98b41175e0a9c0a88533184225ec59f82a30f0206644a181af0afa1414597889312da28844028c03156e053c02a804d007221441d18f690b423e4c7a585a71bb60abc5b78d4f12ca0b7c0e189790fa2358c6b58b991b5236946df85fb175624ac744800b0e3a0eac393887d082e117c21b859f0b363bdc0a588b908b2399c1c18e6f05a6174c74286bb0e6a080c491837e829725cc5a08baf054e05442998c2112f62cfc15187810332250c0d7857d0a0a2cbc449896d144220146018ab7183a053c02a804d007221441d18f690b423e4c7a585a71bb60abc5b78d4f12ca0b7c0e189790fa2) (ReplayFast.packedGroup 6 0x25b457a84f286eb1aac584837497eb115443e42cb859614645fa4be58cbe2f9431f4c138a2205443144bdb8a520d1a3beceb90e222f6a24bcb3b167217dc73d8e650a823a2474f87351d9a39bc7428b8f14421df215ec49705791f7e5a18b370d2a215a1c4cd751aee2cc422587df03862cca0fec1fd07122e3a5e5c25107ee2f2a5a8c5a1168528261428a08807b14cc01e489d8ef618a2444cb8f16a22c6c381480b966a22743a683488de32d0c4c288888d4b2cbc352866f18251ae640586f087f3233435c83f898532cfc39889b3118a0a32422c2f916510e3e1458596865b0cb41c747bb947a23d2399cb3f0e661eea2d5c5ab056509f6356827d09c504861db83bd01ba048212ac84504aa2cd2613c48308de1aea606cb4312da2902604ce7d16761c9c3978b590a81078e0f1831a83f727540fd48b19162353c4398b370b4e2d0217fcb3b08aa0bfa458c8b119be0ada477caf511dd2ff659c80450a3210f418c8600977f2cdc244844297472ccc6b0862f16cd2d3e1388baa90f314642e945258a4a14bc5a6486995ba147459f40278046009c0c540958822025414f485390a61aca2abc4830b16155c279472b90d221e45a747278e4e1cac58d8e8892d325a45974b798cde243a4dccb0d0bb517d62fa8b3891831a845d146059682146428245f5881e17d446042d985b218121f6c9b916dd02be05780b907d92d9e6b58b98967b2cbc52a8c09051927ce09989be8e5b04ec09f8143101a1cb218fcb39063e27ca566c1ad119e06d255dc5350a662ccc3b586de950f1dec55d4a838b52169c2714a7f939226dc26781310ab529ce47e8c0c944b057455d40ef8266104414480f901dd28260aa827e8ab714d4298855b1675208e0aa80c101861e1413f838e8d8f1b7c41186c693db36f46e949d38f261ffa442ca83150e2d3a27ec4fd1109272e59d8e7b0bee2efa3edcd751aee1f6c3f08b4e8d031a0459f49c395ba2cf21c8c3a3072229fa408c7c3102124661c68918931710445668ad08cef21e458286768603358c5998d4f060124e64028666916715dc04b83b6909f02844f648319512091a3fbcb2f0c76192c0528a9c8fe724e455b46818236270c60386808d5f0b143574043808606fc0c543459672168c28c83d5068a0a7a3e0cb35112619d444142e581fa0392094c1290f810b0616082e48fe320c4597430183860c0237fc58b14e5147608c851c85871044161455b8ab62cca348c0f701260392316cb39088e01143cd45f185920bc22dcc38d0fe515265138a1b0a5717542954547965e225c3558c1289bf0a34487861686d32ce428c831306d1102e04988b285b32ff430f419d834e18ec0ce82a084bf0b6430f4235930e262459b87c30fed080e149804501cd000e001834683f32c3437f400384be000a0bec4df166d008659c8021167e05f40f381e908162de4599403d88de18a2010c02103ce07a413f817d050a2cca010c17d166607a40f38b370d562c2459c800d00420e8c4b98989130e00f43e185470406025c2024021846a07ac59b8b0903da195456e817d16722ccc355857702d6079c0f4840b0a6607e401087dd0536246c59c859b0b3e10b40e285f080432ccc0108b39087205ac28c8a250c022e043cf41f996662ce4316403d82d6146401e878b03f2104419ec51903761b820fdcf510eae307a0fcc33d0f4207ec0fc82c2867b07fc10082c2859b358c1a182af1b52161c0fa8da510ae1bfa11ac17d16662ce40f381e90816120c1c14163966604bc29982850142058c3f84199890615220bec41f166e2c240f686f50ed62ce428c86ab0c6e0a4c2848ac908821dec0f381e9081607ac2198427033200f40be8189067a078408c820105a62cfc5c08c1114121a443238add014a19c411a419983ce07a42138433085a167c2cd8b39166e2c240f686f50ed61464355863705261dec205827f0002110c166858908fe14142988b3b13c602ac0cc85b90132191c32d42cd96720b1416683bf08220b141df8113031e075c0ea813282fb2ce401e898b13b6062a0a4cd4f02fa060c0a444d98a4a13644db484b81ca1c3607e8b208cdb1c34389884e8c83117c5198b108bf32cbc51c830283531b6c0d485f28b972cbc3558a33034d09061208b40895317e459c425b88aa12a2120c97912f616a42d38b370ff621ac3e18953165d000e306884b166a000c12d829e836f19b44e989ca81bf2ccc0da8b67036d034e01b80d30b96037a02fc05f00d60902082cb2f0c3228e444e86750c81037e08280de88cb119459d43e785de0fcc1f34c25824a0a7a611c1510641250621d894097f32fe45a14c218f022aba602cb4312f23042601cb4312da30425fcc78115be29825f8ca990aa92f9e30f8bdd97fa1a4a2f2c5e50775154e2bb85530ccd1c2e237870a8d87243c361424580be09125c0c38d117108fe5c0823e8aab155459f4bdb89f63baa44ac1ed0ff622525e5c0a117952f5e3fd886d0f6909ce149827308ed0dd6519837497ab1aac21b4bd38b422d0a5dcc0550c3206ca5d9cb3f0a220ab25d4cac90881246e599853312352e7e34a8b2e97231a545974a258dc2008429b4895851622524adcb43128628d23b1c2f70ec5218e4ad886293db006c00a83a308220b5a08bcb3f156a2e7c08b498b807a25c20abc16902ae1f545974827851a))) (q (q (ReplayFast.packedGroup 6 0x36c45278b34984328842d386b497ab2dfc5ea4bc18b422d0a5d1cb8f14c9189e3508b090c4d2d3e497814a870b39bc7a88b4f070924565fd891496bf39bc5a744018c2a1002527cb7f149d2d465bf8be0969f293410c4b2d968228f41c149d78eaa275a4f0c2d30aa926ee5a187890cb226d64c487808beb17d459c4923941a110453944d991f6136221cc51908722782323c9231671171e2e38647137626d2313c97f0c4d2b9e13f87cf0df525a644b89688eeb225c3ba8d4f0c15058e61b81631ad6353c6b188970ee92ad65e085ba950b2cd46d88529178524565cb891515ad28062948a0093af275c4784a4f9b7224ae2948aea8e8b3d2c4958ed909f61d1250dced90e8b1ce47778a1f03f7289c0fd44af895e286a295c70f0a55147e28f874493fb1c442578ef1079e0e940fd452b9de23bac1e183cf0a55212e3038ecd1da9108655a842090732cdc3558b5a8ff3028c11f47c998422d0a3bfc5330e150916035824483c735d46bb81dd03c6076203bc1bf00a201da3beca6f1b3609c23b2ce6f144915ae0a8856a8ebb21bc27a46cd96122fa2362c76b0f91189e50682ae8bc739c42f144af895e1df21c9c39315cd16560f485948b7b026c5af450d8d5e2dec49785fe89b323143bf416d82da20e4599449b8aea31221c0c50d166d0dce288802c8657054428c878a85e32a143138b390c222cea065c0cb07021d72047c685011e1cd215ec69502a22ccc44b8474849b182c5d18d4e843f35845a74219972e2b5c047cb1b1d0900be35783468047169c5a88b2f004611541928b37005e1ab422d402f85ee14c42378c2907de13741928455005e2cdc2c48a4f16662a1c44b88f502621b1423b8293011e16245278b33166e225c2988325150e11dc43583a1150607b414985310b12008c192846f05ee30a43b184d90ff20c1c13f82f1057a126c10f859f0b36094c4118436811f046428885bc805f00bc596402388622cdc3558b090b12293c59988970a622a1c379847716b607b4407880d011e14c42c48a4f16661aac584889705ee11bc61483ef09ba1d9426c84550f2628cc48489fd012e11243c982930c3a09342cf8c4b06e60d840118b210d9a212a047c293101a11bc17b8c290a621d8c4b983a308820a8c2b9832b0432023c24d83b70875312e2cd8b4c98930e8413f4acb8eee2b2a2b0c43b0ac1311e6dc860b1b452d262418c1c8c17182c5cc8b4914fa26e2622c0d901661332621cb2f01ce03c434a87070a2931063f7898e987f10441dd4c3d966e09f43798bf498772f8457589610a522fba3cec43b0f390bae5cc81c28033115400c82eb12312f6622a831117b130e65bd81c2986b15cc53448ed871a23b2479c47f05e623ca614c531136d21ee54c887a95232a4436041e583ca0082286c8730a1907d635981f498272cdc3bc8b5a980b19340bc88f897e30154505485f93722dea37ecb570df90b3642f82cc97df36bc5bd45f3966a22442f94be9966e1aac2a54bd5966a36c42948db914c52e7e3fd85a114422fe25b7c16317322d2453e8bf2969f30dc6b58b491746353c5f94b4b8dee2d3a586c6610d661c745378c3a82bf30dc0af4ad79d422d2a532cea117d11cd6750873492573a7c5f4472792561c9a526c92b1d1515062a08726944b150474549619ba22dba1a1c3431b4d24a61a18da880170d0c00542df85be369a359c2df1b51198616f800a843b087433046af843a1aca322c21d1b49182e5868644856f2c343054163856e1912008c0110d5d028e051816291832c2453248b3985219fa361c1430d85209e52a8826873f23f41cf47038e062cda427cc13168100f601e8b4085b30b6459c480391822cda2adc5330ab51fe65128b408fc725fc427420390da080a3c4c96116851cb656e88b28d732fc459f4617828230122edc6ad17a9145628a8b2e88072b5c5a143b980aa0a6c31d435392f61ae21a8ca530e590b6e33788030f1104a60f3812884e71ab413942cd8a6a0d4a15fc8ff0c2d084e1098b430b422d02157c8fd1251084e51082bf04260b3415786ad173e025c32d42af965e337c15b82ae859b169c5a042bf9682169c59b42af9ac60d0c15784031bb60b3461d41f99ac60d0c17184031bb60b6c5d581f91869084e61e8b3704261dac5108959165d084e1098b0d1499084e5a08d4f12ca0b7c61e8b370ff6376c20182db175630e461a8b2f17de084c6658a211081084e5108b370d5a2cbc448828b0a3201143fd88f90fc61ad41dc89b10f2a085440c8213161a1ab46a7843d105e337c1a88001043a176c3e8885d1ac219bc15f87f9009a02a25f7cb2f17de2cdc3fd85a910812fbe1458ccb161a353c1a885db1ac2308c1098bee987b169c5a04b4f8e3a2d3a61dcbab05b52d3e5a782da987336a40fa4c37856e182a61acda91b4a161a619cb351b6214a44f64a4f825e293a537cb351b5e18344f64403801636a438e43ff9e7229bc79d41d5880607540eb83fe978316845a0433b81622f0419d47058a4a114a141c2930506254a381c7770bd5182638285c10e05173e30485ce8a7f14fc59c4c3199e61c5c6784c2f8b4e288436c4bdd889a03aa38dc51b0915173e2e7871a8beb103c5ee85f484d309a436d4a4b8176231a257c711149502ee05d84ae85330a6c14c87dc95130e345444c2d85a6234453b4c2b9686) (ReplayFast.packedGroup 6 0xb6453a849a85b305442c485330bae246c0e08635014213a211ac1510a6618a4285823485732cbc5a08c7b0b4210b4213859b0d56054402b85890a661fec3dc8c5f151a18a459d82f90a1628cc11a86190f6e20e2153ca4f17be126a11dc2850b120bdc319848106c508d60a8812f0b1214cc3a783e9014a028405182a705362fc429b4219967e316a10ac151053a083e034891a83671e1c4f0890281df01140a88215065603ba04ecb410b36167c0a8829310da02720d3c7d10bd503be19e809480af288407781b300ae31ec0d38b35165e2d0444987fb10ae256435186a702b605f43c087c918c2083c2aa876c81df015c63d80ef034e025c59a8b2f08760e3459c8a2103f71cf456f885712b21a8c0ad8773007b128c01e41b38b422d020d3cb3f18b504ae4fd823481f3399459c8b3b1cf617dc49040ef968231ec2d08a2100ae2cd43fd80ef04821bac5978c6902f903be5a08b3f0a22054401e40579682015c5108b2f166a2f7c18c83830a4e247202bcddb1a9e25945108c7b0ff62cbc3ba86b314de2eac5868b3517be332c5a085a11f263d2c0e18ecd167239942a080ef1dee069c75c84fb09ae1cdc66f8f6918b62cfc79c8a1f03f6069c27d8ecd1bb6353c4b28a2118f61fec5978775161a1acc5378bab1cca150475c84d70e6e03bc77b8c5b1e72287c7b48b4119be166c2cf8b3517be332c2d08f931e9605440e1853305ee2fd429386290a16015c00b801b00f62e9c2bc875517da23c44c78f6114060e1202bcb4101de14cc0a881a717ea149c314850b166a2cbc5108baf08aa116c6398c7b0ff6224c61e8c5b1e722cfc7b48cdf09f63b346ed8d4f12ca1dd458686b314de2eac73285411d72135c39b859b0b3e3bdc59c8bdf199616847c981c30366115442882f7071a10ec2c588dd05722ed4208812b01f200fc03b89dd0752015a0d9c837043239bc5018b7f15e206cc4dc4219943e13ec75c8f4b1b5e2cd47668a2504323b647778a270a9227541e98f51168e1d6c4788f6111561f645e483f70b82290c6b180a50f6617ca0fdcb3b1cf62f5c2fb8b0714062e5c4c78ed9125e055c77787d903f506ce4198bc8834f2d045d78b39166a2cbc4498c7b0b4228840a885330ff62b8c6348c5b167e01344688a3514821ee43758ab11822294c577846b14aa2f442a58459030a05d40bc886f0cf220ec2e4896712ba08ec233865d16761cec17b884d033903be5a08c7b166a28842d08b2f0a662ce43fd8b1d1ed2376c6a789650eea2c343598a6f175639942a08eb909ae3b3427d873717be332c7c98f4b038636bc213859f0b3610cc2168c5b167e3ce440f8a031cde2d7c76c8eef074a337c0778a21168231ec2d08b2f166a224c5ef8b390d5631cc29987fb163a2ebc213859f0b3610cc2168c5b167e39946ed8d4f03861dd440f8a031cde13ec7668eb912ca1acc5378bab16be3b64586854109ae1cdc56f841f1f2605446d782f717d226244c389f913ea27c42218d63079e0ddc0d981a71602120c0528ab715b5069e09282ab18b63ce459f8f691672224c7a581510386353c29986290a1614ac5dc8453034e2c7c20782d88a57337c7328b39199639f44318e8500aa2c044b581a7014a1d845e687d90dca2e3c1fa8ec117da18244fe43cf85ee2b7c3fd88dd148626ec0528c0481df2cec4e583d31d820f3c76a89d50a563d4429f875b11e23d847ac8f5b0b8613b42788bed01de17043728d63014a151a5f4c2f70f7219642c588dd153e0dda40fcbe90ff62dfc4dc88191ac6207c4be8ac908821f2258ec5a114421fec1ba8b1d12e62cec2c587b9084e0c9417b8a9f09aa10b44e94c7b968216845a14c799cde272a63bcf591eb622ac2788bc898eb015430c841c98e71fbc44982948eeb1dd41714c718c321f1a578cb6f0c8a2dfc6658bf315e2358a3b9cb3f15321dc43b988e498c3143c01e4ae9966a017c5e549d79ed2275a1b1c45510a20d8a1bbc2f70a7a03bc1bb841094373b3439b84fa93af1c9c60f84d71435095679c8b3f1d9a24bc0ab87d915d2095237ecf39143e39bc7428ecd03fa299476c89d70df914ae60f8ed90a55275e79c8b3f18ce0514225840913ad307e73d8b3b17f631825ebca1f1cf62c1c75c8f4b16763b346308e6f1db23a147778549144e0f4c4ea8b8f1ea2319c0a2875b0896307a16bc0a107ee0b5a53aca7517ad116e35586ad08b531be4498b3c96c31c1c4b5805e89d3162409781b5035a175c0de879f05de133448c84e908ae2d8262bcc570dc131b622a845a906720cc6b14c6b9b7219146298b7e98d325ec5e747e988be18ea0fece711d0a07f218ec63d063902760c581c116ca1fa404e80a1063610941f44255971e1d120a3cdc704aa3712065c01f003a032a0a2c145028e0bc20b4c16902de0bc2633c015002e032a632c43b012e24dc35c4911968619643dc858b01691ae604b89110d712fe65a1898517f1318e1d08a0898c32e5c31e8b5e85b3011c16c4c5f96861fec3dc863298bb2d0c3fd86f117f1316e5a0853308de213a5edcbdb0a7d31665e7828c98af18043cf46438c860a7a62ac4e1122d263e5bf86450bfa353c4c78d6298a72c545e44bdb93722dec5ed4c5199be1aba627ce85174509662d08c491841001e12c800697c32f844954c4d91123b02625cd6b05d531263fd8b42949f)) (q (ReplayFast.packedGroup 6 0x29540a8812f0a663d2c0218b9f034e243c0be86151ac6353c2fc8bf303ea293c5ea8c1f1cde272c7608741115606b4083405f96762cbc2d485a116861fec0218adf14c2294c5288a5502a228e421d80ef025e14cc241805f130a128433886f10cb2244404b858b128a056c14d87b50c9a194c4e78bb91069017e59d811d175e010c2d08b430ff616a456f8a6109060e0c2d38b2f0a66294c5288a5502a218a4285846b147210ec077812f0b36167c5cf81a7121e18542fc811f00be0a6c53a87a30fe20a5457d817501ee19b42bd82ab016a2bfa02fc12f036a04ac0de805f01ea027a08fcb3b023a2cbc2d08b430ff616a40218adf14c22e7c241853302a218a421d80ef025e025c3fd8945023e21b413c41c18536194a0d9c1b30536193402a86190a6d06ce63a85b5036906b617c8b2882b731d402f864d112e306a095c5891835047e4a282bf036a05ec0bb80f0823b010c2d08b430ff616a456f8a6109062ebc59c8382820f2cbc59d8a39020e251c0ce840f0536225c15485891835041e59d8a390d1903be0218b350fde16a42d08baf0b4e2d0c44c8c5d01de2bd409d813d0f1214cc2418b2f0cea224c5ef883f06921424353815117a209643648333180a18a40c2817510de1d4c5158a3b0a360e0c1c38b3912de097a077cb4315ea3032033c06709ca2172051ce6f0145038e0bd817701c9028e4e58ec0813b1aac44987dc80af2cbc5198b3c80872d042d3809d08760e34021805716820a1409785890a6631ec3fd8a21175e028c241846f0902149c27c85030f722cfc0958adf0e7a025c5d880e3097a041c5a08c7b00ae14cc0978043013a28845d780a3050a12041c6843b0ff61ee40958bb1165e038c4ac876b0a4e10dc2378b3f0e7a2b7c28184830b36167c632867f023a071427380ee820f041c59c831f11ae0b4c4c584f10d75041e1d08a3c81df0a7448d40e388760e34597895908de120c2c484cd078a1ae40d940a398f6015c5a08533008602741c6843b1442028c04b85890b3e166c4e48b2f01de2ce45d789591352038c3b5815b151a21ac142812f0ff6047c59c89990d9a0084083411f823e1ab406181c710ae1694083411f886a10dc1ec83c504a60eec084820717d5041e0d6883081df25643b5815b167e1cf456f812f0b121fec0fd87730d460a64566805f1795028e02b8b410b1227245d7859b1442027421d838d0a66167c021812f18f614b44538b2f12b2056c3b589a9159a1244247829713e502760218b4118f61fec04e824114421ee204ecc7b0086028c120805716822b8c3fd8a210b421bac5578659013a04e40be8b2e813b294c120873d15c621ac09785890ff61e04324881d10422cbc52a809d0c41028e0218c7b00ae2d042c489c9167e2cbc29988b514422ebc4ac815b135212442478823050a041c46b83c0813b0a64052823e80872884021408f837a0a245e3406790ba13ac5f6404398f61fec5978b4100ae0a1402188410145010e5a0806716722ff407780431682019c59c85a11f260c6421e80450a32399c0fc8d6318f61fec597877500ae08ec73d8b3b1dee353c4b2815103863d2c09785890a66376c7b48c5b0c521ee41d1804d013a337c6d881f517e62eac5278541160e39bc0478e851436095437e83290382315a077c38d01dd019e0fc8d631a9e259463d87fb165e1dd43598b4100ae010c11d8ef703860a147a58ddb1d9a019c24087b90a4e0e8c21b82031d7213ec43e845719be2fcc5bf85871756047c6ed82a6823f11f47c9846f1e72166c08f89d684072d040218c7b0ff6019c3dc83a30a4e10dc23e8f9308de3ce40fc8057047639ec59d85f70e5e358c59787751dee353c4b281c31e9604bc2c48ddb1d9a167c2cd804d1ed236c40fa8bab023e085449782030386376c5278cdf17e5080e5fd84970d0a1d1421e81fd19be024c1948203038108565a08057008631ec3fd80670f720e8c29384370b3e166c08f8ddb1a9e2594597877508de0544299804d03ea2eac7b484f9043230b423e8f931e7207e411d8e7b167617dc3978d631dee2b7c0e18f4b025e162466f8bf3149e125c0228b65042a2d040a882ef0f3e1b8210ac4cd06da2f8c3cf8977184d0706665827915d1047e7ac8f5b0b8613b410a406798f6015c0338a7516820a14051c1550935019e5a0815100ae246c0e081bd025e14cc2c48acd0146167c4e48c7b0b360c6c03383a30dca113c20b80690212047c205804d1265019e5a0815100ae246c0e085330b12167c0de812f159a166c63d87fb0432028c0338b2f04762cec63a8aaf0dd6294c3148a5502ee05ec21d8093176e117c21281e116c203c2033c5a11681010e5a0853318f61fec11a8b390a322cbc0218509159211043dc83190ba5010e63d8b41046a015c59780210d562ce4022851904322b7c0a8812f0b1214cc3fd85a100ce1aac59c80450a322b7c0a8812f0a661fec14d8a750f6a1e8c14a8871008625c40cd89eb088e0cec14f80930d2203943fb8653048a05e441589ba80cf06b420e85d700ce015424187b90cce111c19d829f014216cc3f18a9d1056282c59d40678d5601145a0815100ae04bc2c4853318f61fec0518acd153a0d3c125806b00ce200c14a843d01c908d65a0805704762cec59786ab050a31ec3fd859f0b36109c21682b91312261c22182350902) (ReplayFast.packedGroup 6 0x9601283608e6f27a439ac55516b22dda38fc97113b51c761b580f08e232ce453b8709808a0b2a380ca05055f25fc4e382ae8bff169c5a044ad85a606b4613448d9d722ddc246446d83c2276a12ac70904a910362568b4083bf11b40ef43278cea2bd4206411d95d60c9c57586330bfe04722d5c5ab1e96228237ecbf30c651bde59f85110232292c44546f187ce0a7a1f6c6c507d91bae29580ef162a21fc5e445ff82ae17fa018cd6117e6214c0ab80308d8b1b1443f8b6c8d9b2cbc5198c008bcf14c42f342679d9a13ec5b8400396ee000c2aa41b5944e2d0450f81b483f72dac42581fa80cf33c45f6806701fa15b413383f511a51b0e2fe86c28d8b337c5b78c6b165d1b0e66f8b2f16f6314c00844ad862614c425646bb915a07f20dacb19040e06d20fec4fb1d9a2e8c24d8a270baa2ddc0fe445b88b616a22a7ce7b17f6153a35cca1d0d2d07f676a8a1d14421a5a0dac5a9036a07f234bcbc50eb2070434b82b28d3b16a40d94697836610062d485ab08022282342c3470aa919de59b87fb108119b65138661963216a2328c45f10b1002e31e800a8c930d0c00546459252002a31ec241125118d62d689288c672d444958bef12c118c65978695111d18860658c67100d06de4b681b70819184676684fb0a9e18442a9448d8e220fa424645bf8d060fa430385be8c2f36c459a852903e9153e73d8b3b0a9e154c304c63d1159177673d8b3b13d217722f4c3b11d7115562f18c4c8a5b14b4559855480bf39ec02f45e186261812001c0cb02d2000a2eecba30c7a14322ebc4e90c7a141a2e3cb770c7a31322dfceb916ed16d627d852c82cf05b40b3835a871720041c545b39666358c0e1826e8b5f126c513435b966e2c241ad4241856e090412645ad843e30dc62545ab9ec62e120dacf61036916a67b08b848b0f39c452641c19ed207020fcc68503f1155639a81f889af135c0fc45538d0a1cda2a7c7350e6d152634287388a5b1cd439c40ef81de161a295cb7f0b0d14364448a648a0f222476144e9971e3b0a273ceb9132a264c34e40318a1a00c224ac47d0929096612c8b2e813b027459b40119872214a006c00d00210e161c28b2e899728842a944c9875608ea248cbab169608ea1c5c491051907766ba8d7703ba0e2a25ec4d916d1038e071824c896f006c00b81250efd12b651e860489530cac14f44a19cde313a24acb4308de1ee45fc8b3e85332d0c584829880632ccc6b18494805700c4015449b9d9a13ec34144978b1610d2118c58904620f8a24ac1c310bd12463a68506891f2d0c50c896d15ba234460184350d36171a21acb43086a198a246c4fb17fd119e2c4853105ee1e4c2df445b9e722c62227c89d11be23ec3f344398a622a1a11acad9152a19da10acf6918b63ce45108f3f042a0ae40e08f4b046910d6603865886470e5c191441d85ee1e4a0e4cb3513060724234439387262cba20bc2f70a7a13320acc159082d0ce676684fb0671105e0b686d88803124c79c43e989f62daa1e9cc6f165d0f3e02a87f08603366c5a6826503ba2f0a153cd4f01de366c1538300848f005459a801d0f7e2e0c12343c391c639ea1d4c8ef166900ae01587f4870b1a541c243938e022e321c2c8930b590dde1da86951612153c491436d8c1e18c2193c92f0239014e59d853d00a60c9c17f433386662cd21b1c38d0ae622e42dc829e86b720142f4434f899a2ef4265434984c204ca19dc031030d0cce404880a863f2cfc2b9835a8543366c1268da31ac22ccc6a789b90541017e02f8ec0863b1e0455a43178ea22cd217dcb3911a22a6425442eb9e820852153c2a1054e2f8447b811c85b339ec59d831d06950ae67a58758854f24ac150cdaf1b722cd457584ad1875093615b824c85332d0c4c386ea851309fc1c98b22846b3d3c1598f630469024e04983f7077909e616781b084bf0bbc0d641fd836616aa02fc1fd00bd096651986970b5d095617d82a084a72fb41588b0e849714d4269424183862d9a071c1c301c508fe249820684073cfc101404380862cfc62d423b9cf62cec397863d0a81028e59c8e65014508d62ee81b2843b3bac1e1421989921d5a10ac4c91ea5081e4ea8756840727547a941fb9db63bc20fcced90e7d07d6330871e838f1bdc38f41c58cc21c72005c00b0e3907067c985e0836b3e4c24641b39f2612da04cc0990ca106b62c58b2a834f069c59b417d862e10e2009c5a116810046009801082f725a45974019803e00620bbc1410d85058e3668b3682bf1b14599415b97ca2cda095c23f1669047e6208b36823b03bc10e4107827a185a079c915183d03be3058644800f06f4144829701e6001a021c0431681038e0af8b98813f135c39c405f9672399463c4043808616845a187fb0b522b7c530848301de18cc07780430b422d0c3fd85a915be2984097853314a2294c2418baf1676017c606858b0826272417c8b2f14aa10045ae81510c52146c24a8c2d0706205c59c890f020d017e59d80ef008616845a187fb0b522b7c530812f0a66294452984831ed23e4c2d38baf1d7210ec08e8b2f14aa28e40a886290706316c732805f08663bdc04f8985094219c437886591222025c2c581b302f605dc071879f0d2207040ad409f9cf62cec2fb8ddb19be30dc33087fb02c60bac359871d06de1cbc26b8f390386))))) (q (q (q (ReplayFast.packedGroup 6 0x31c459740cd96822cdc4488af315de2fdc0668a150fba1dac43a886709ea18d4597861901ba230c46589810e9a03dc59f8c5a81ef057c3e2893104aa2aa410887cc81bb2cfc2378451022d033659b850d17ee0624083831f0fa203341a98b2e819b2cdc2868bf70312041c18f87d1054a1de43bd8add0ea2120c46880971a9e25942fb80571dee2d044488ddb15ea3b347a5858b0c161acc1f08b730d5a2cbc31b86190cde2f3c326864f1b36117c5168209169609c45d5890d0962033407b871303de2e9c2048b751e720cc418685df110e220415a83c3012e037420883f5075a09821e1c5671cca15042f781551b5e20f457587650aa6287c3aa81c1056606cc2d48b19144e1a0c5d183c311590cc6061828b098a0cc424543e1966e14345fb8189020e0c7c3e88add0ea2294c02b8b4111220f8421d840f0719084651682108c8717f43194117967e15cc16881170781114659b8a1511221f7435186190ed609ac487874d18b624c4228878d091518d62868bf70e46041c52a8b2e8bdf030c417830705ea23722b3c0c305161464198c79512e20cc441783070c8512c614580e513fe210a207cb11165e117c30c866f0c9907be28881ee87c32954597431f8312143456e875114a62fdc0838981165d062602b8b41166e22445fb818910aa1b643428b3f0b36144408c846f051610ec231887d0ebe08f622b80fa83132d0459f8511023211bc59b877b113a1bec0c482d3018e05541d08a6d060e1ea4573418985162d0459f851102322cdc3bd818f15ea015c2cd846f113a14bc0ea85311cf614747328c5b1ac206243bb84931e76353c2fb8ef71bb614347668f4b165e337c5b7863517e619141b7872f07c2011c2458b3717ee1a541a98637141e243c11e831e87c3332c3758bab160e154c50f875503820acc0d985a91632289c3418ba3115a15cc1f08b0305410c7e27a8ae080af2cdc5fb889100ae1a843a186cf1641015e04b8b370516224402b803f132210ec38680e480af2cdc2f7876b05162fdc584897d0eee11043bd8b41165e058c21d80570d562c24448801b063e103c14580450d222c82207cb3906ea2fdc5c086a50f02159a18fc097167e0c7c59c83751281015e34286bb0d561864220858b14e60e3434e82ab11fa22445798aef0b16151c59080570d9a029411b81cb081e2a8c3d284b08d772ce4022851906321c7c370469d853e104417788eb0a8d1a1659f85731689052e0a5864780863582316ce7b0d7517be59b889117ee1bcc5974213893615541d283390425173e27a861e8b9711bc38585ef117d11665a08bf50a62149c2f043e1966e1ddc0018b41165e1de44a18bcf121e1f442868bf712b61ee46088227167e144444e85350a620b341f0887d0d5a18dc22c875c82d31d540b445b5983e1a0c5138697163228743ac8ed50382017c15985cf03660e242d4458f81f6118a08ecd4f023914362d08b4084c30a2c08985bd042e01e41308704892b2cfc1bc8ae6804b00dc01240438bfe010c59b44478b422d0220dc4930b510f6e4f48310862703cc58d8b9686232e8c5ac850c85af2e2c0c342838fde2842001c38d1682000c2988b39062610f418885ff166e010c59982d7166a224420d8b4307b6011428c833f14ee2cbc3f789251442210414188610a4e227220dc5a116810c4e59c800316820c4c2ff8b3705ae2cd43f78043166614c42238b43161225f45978ac9083611043dc44478b422d02001c00316720c645a04299943e188a109c7550b1d05a60e084948007111c73d8b2f0532288473385ff1bb60b5c59b80431ac22d0466f863514de2eac583821f1dee2ccc59a88910fde18346d78841023e14246658d4f13721b1457588ad000605a45a087ef0eee16845a18107128631620b4c8f90d4616845a1810715960a32001cb39166a17fc59b80431666047c022843d16822ff46a787ef1082332c2848e670426376c6b0863514de2eac2a08f4b1b5e3ae43cd8b5f1e7216d450f85a118ba07f424d8169144e19943eb86970df2000c1334447967e18b214ccb3b0bfe2cdc0218b330c322d0416b8b3511222ce43558a33008a111c3cd8647167e172c352896b1442111c5a085ff166e010c5998519008a28cc355861911221fbc42081a7052a297414c89070d222b0452288bc8c471d54513858f83822c6424ac69d0567288415943ed8bfe2cdc0218d611a9e337c5f9821f1666376c1f6419f96661de40cf441b966e2c243fd887885af0b5c5a043ed9b620fb21edc5ff166e010c5998a210bf50b5e3118b39124a14c424a83db0c46162416b8b2f0a622ce418985ff166e010c599841b168611f45108839120912565ec858f0a4e1d8a20dc5ff166e1aac0218b33112e2ce418984470ff62c2420d86f315da1dec149804507aa0b2c48143db8c4614c459c892506262cbc1ed85a116850f6e2ff8b3700862ccc44b8a571672288433b85fb0a1212540228903120a0f6a311ca211682188c2d08b428c4717fc59b87fb16762ce4223804316662d043d68319165e19dc30c88970bf6011453b8bfd0a320d04141877b0d0a1ab421286b5052a21c44b88623053e104405086910fe21b92342c5ff166e010c5998b2f0cee2ce448e43db8a320d04141c0450bfe2cdc0218b33112e111c4a98bbb05060f6c0f08af70f9e0b2a1b0cb7b0d09) (q (ReplayFast.packedGroup 6 0x3f420883bf11c617bc16980af1cf6043414f80dd06d6399425880ef04ae1f6a080c34d0f2e285207ec03f05c903de06080c305160e34372894b0822043401f899f0321033621d838d165e18643208c210c9a05ec05286cf0ec21ff43784099800a28844688b4100ae10ec57a838d19be30dc597809709f62cdc2fb8ef71122376c2868ecd1e962fdc083850901322b0c4bd899512862e743e8838b1596236c665865f10aa353c6cd860b06fa0a9c1498bf500ea0b7c1388a3f1cf612447328bab091622b42a7876507fe287c5d185af019902665a08b2f17ee1424286810715ba186459b875114a60f4c3208b2f0c322cdc3568b730516250c448850d17ee041c0d381ef06a619bc04c803f05ca193a066c3ff14d62c647ad816880cf28840808e6500ce2cdc07e85f705162c5400b800500ae3bdc5a088911bb6143457a8f4b17ee162c06681011cca019c59b80fd0bee2c5400b82ab000a015c77b8b411122376c2868af51e962fdc2c580f70ed61ddc3bc81ef1d722cbc66f814b1cf603bc66583850d2a18dc36786d50dae14545bc85f481ef2af40808e6500ce2cdc07e85f7162a007c00d8017000a015c77b8b411122376c2868af51e962fdc2c586d909c6197c42a8ccb034a2fd473d8b2f19be186428480f717ee2cdc44886d919962d0457a80570876337c0718b2f0a12215443e845f0516025c51f894509c6069432f8ac3162a005c77b8ddb0a1a3b347a58af315de30b4083899503de0e2c24584c50e9a2b2c46d8d4f152a16746cd837d061218cc1028141121a13d438b84e681ef3ae407787230eda1e443cb8abb0b962392066c0cd1d72025c21d814b1cf62cbc66f850901ee337c5978e650bee2c541558ddb166e1dac3bb80ef19960e1434a86370da61b5436b82db121e17d207bc6d909c6197c42a8ccb0d4628fc077878101ee1c8c3b6838b10ce243c46284f50ce5052e17b8bf50a62149c03d40ef89f63b3415b80e30d6607141b7872f0b62353c1be80ef17562c1c0fe88ad02960a9a0a0ce651bb60adc30586b3038a0dbc6cd8271175615045af84d7162a3584184860304de08142e4855509163b540fd83ff144e0e9427d86b882032cdc0898b4111222fdc06e8a2100e903f60898b41166e22445fb8b3901ba288403a40dd8ed6075203acb370db2215448e40678036005c5a08684800b2d046798cf1125e03f4342815f05162cbc49a8cf319e203f44978b410b16001455680dd16722ff421e8519008a0a7c4b8808b022605743e78a3d030e0bd45cd400582be0a2c6788cf3165e1c4c38a8c31126a055c5a08b3717ee019c12e82b5160a2b6428482110faa2f240c48113000a1b9c3f581870fda2ce42ef890d04ee04041868a170cf900160af8b2f04222f24089828b126a18645a0858b00ea2d040af8b2f04221f540c4800517ee142438a8c3119e633c407e892f166e22442c5890d020203340f78ac30eee1d3433d855b0b9501d659c843d06420114611818702da057404586c7010a01d451e824a80cf2cbc38a8c3116822bcc5778b0f1546019c0b787d30cca2ff448684f50d81019e551815f05162cbc30c8b41166e22445e4811300ce146c54782390b3a2ce40ea86de80cf2d0402b815f165e1f545e48951000a2a8c158861919e62cdc4488bf70d821f840a085170b3e019a0a0c28b022616740c7816d14422cdc271885509fe1ba446c8bf50d1503765978bf7166e2bbc57980dd160a142456c8715186218646798cf101fa24bc5a0890d02822d040af8aef15e62cbc06e828b126a33cc67880fd125e162c15581130faa08cc0eb843d064201140c3808b02ba01d451e8501119d075e5a08157055609dc0af8113003e2cbc6188715121a2cdc5fb8b0519e233cc389889103ee09840eb82b519e6167c03341f784aa2cda0a0c29f17920bbc1a881f7071a12e420888e511ba050422f83d284c3011c14582d714bd095633e849d04ae197c31b86a30fa104060ab8277165e30c438a890d0faa062449a858b012e10ec1c6825519e633c407e80ff020224bc237849f09ba0fd41fc85251725095633d8a5317ee142459b867b0cba2b0c528878114aa0b6c31b8819061e147c32b4211965e2fdc2848715186218646798cf101fa2d0459b816f05560d4433282ef17fa24340f78097071a104446e845f087625041df83d305a6294433d41ef928603320eac77b0641061e28c8045030d062616988cd14ed057e5978c310c3233cc67880fd125e2d0459b889115e62bbc5fb876b01ee2c3c24c8aa315761f1c098874b0e161f5459f8a8112a22a4207bcb37160a21d450a40dd8e2a30c4587888515021f52066c0dd01ee2d0457980cd14262bbc50b87db143211342fb80570a1a2bd47668bf719be2cfc28881190b3611bc1458ccb1dee376c59b8f4b02be05b431288551622115c342809101d6163a0afc2b71a9e182c3598b3f18b635844dc852b038a2eac1d585110232166c23784931e760a2c28e8629031e3994298852f0a8239ec0ea8b070aa6287c3aa81c1056606cc2d48b19144e1a0c5d188ad169e1a1207bc50d17ee03345978b370a12304416d89a281bb2bcc0668a1315de285c5a08b37112214345fb8a150ed6219c554849909ea2a8c54986c101ba1c8c0838981165d03765518b3f09c203743e28619165d037623789170262) (ReplayFast.packedGroup 6 0x2cec24185e70d5214c417b845513a60e320b7c349042d040e0818c25082d05a624382e105b9057e21d80a882830b243ce40838106085a080c533090226ba07bccdf165e366c3198aeb0bfa03360a38c14800b2d042d3850d15ea3d2c59b8ddb000a2ccc6b180431b360d0c0a08d4f05c60a2c0e18b4b04e22eac0808b4102a210ec1c6859b19be2fcc3198727019a2d045d781011dee0014599814118b63ce457a84fb1d9a010c6cd8ddb1ac60d0c1718b4b04e22eac0e18d4f16820e3421d8cdf17e618cc393816f1d7216c450f85f7165e166c0a88533166e14347a58af315de162c510859f02be1ab406180c10a4e152c5968a090c5211ac7328daf0a161d945bd81fd01ee178c169834703de0efa0afcb41071a10ec66f8b2f1e722cfc77b8bf50c82307c0af849b1996289c34a838507262c644968168819b2ce47338a77008a0cac28c87ad15a607843b282cb16ca167c41780cd082a186a0b7c5f7000a2ccc0218d9b1bb6358c1a1814105c62d2c1388bab0386353c0808b4115ea0e3466f8bf30c661c9c597859b09f6316c79c8b3f02a214cc77b8b370a1a3b347a58af315de2fdc2c58add185a078473287650aa6287c0b78baf168105be0eb8a210b3e01340b781070ea218a4529850b14aa152c07b8bf5086e39ec13288ad1746126c5138b190d2e1d6413381c109d20acc29f81b3068e16a45bd89df1b5e06f414b891a81ef2d042cf80430b3613ec62d8f39167e05440e18d9b1d9a3d2c06180c1084a28246d78b7b03ea2cbc449843b012e3d647ad88ab116e13b454584f101ee029428a882d0fca08dc25841f58eaa070415981b30b522c645138683174622b42f18e7b068e238c0f7c3f104c907865a0831916820544299816f0c09075e5a0853302de11aa0c4c6d50dae122a0a6c6cf01f9040659b8b09000a2ccc0a689731682040429981510c52146459c8375165d053657a838d087600145998097166e2c240a0828b17ee162c59788930d5605340c48e671cca01140fa8249077e0cdc3c585990f2a2b4441784270e3906260a08bf7166e2cbc355800516662c24449814d02c60a2c5798aef031201140fa81d71d223a4c63385f712aa2d044ab87110e5610cc1b8418982822fdc59b8b2f0d5600145998b09112605346b18d4f19be2fcc0b181891bb6143457a8f4b0b162ce42fb88fd03ae054c0f08113021a104401f86e111aa07bc11a8a0d141e1b542e741e19666054c1fb8eb90086366c6b1834305c609c45d581c30c662d7c24d8ecd09f62d2c39385b10516025c21d838d03aa3ce41d28191031e00fc5d3875507e6201c75c8b3303862d040e085330b36142c1598471036636bc2d48b7b16320d1c0f041f5808a2cdc59786ab161205340a986e10a322d020f7c03f0876025c14585610aea03f40458429149214520f0c5550671075e57a8eb91bb6001459980431b36358c1a1814105c609c45d581c31a9e337c5f9863316be126c76684fb16961c9c2d8828b0312025c21d838d17ee2cdc59786ab1612224c0a681d51e720e942868f4b0b16238c73d88ad16ee3b5419c8b190eb21a5c0e0821d05661c3c0d98b570b523d647ad88ab18ee2a2c12c8ccb04dd075625181190f4d06260028b3318b62cfa0b5cb391cca17dc2504141968205020abc32f02d6235a0a0c005166605042378533109d05065fb8b2f013a06240ab8bf50282332c5fb8b2f013a3bdc57a8ecd167217dc0028d631666010c6cd86491bb60d0c66f85ad04e22eac26484fb1cf6399458385531e72287c59f850d1e96075459f8b37165e2ce41da850d1816250c51088570d462ae20eaceb901f207f424d88ad144e2c643ac81c1056606cc2d4838918ee190a0c4c157012e050432d416f94420134080415f9e722cfc27d83430b5a09c45d58ecd183e16d424d8c770c45027659b8b090139055e5978b370d5a288442b4141966e2cbc4498bf70d2a21cc61041018a1a120c23789e6800b2d045d7800481f7182c41e8b6d1b36191c4dc40ef83ea07143068d9b05bd019e59b8abf14a2266a02bcb3f0b3611bc04b843b10fa118c11e80ea800b2d0459b8067000a2ce421e80570d5a0a2c28c8bfd008a0cfc5c880e981d2078431540cd9dee3ae45fa86110c59015e5108bf7166e224402b80051672019c5a08af50b16138c52e86370fba03740868519008a1b8459c843d008a276c0668b39008a0a4c21e845f084a02bc0bd40cd871a2ec417a8062815f1b3c236400594422cdc5a08005167e02bc06681190516019c4488bf708ea138c1b987770ef210ec0f78362819b02bc5a08b3711222fdc3b58a82815f10ec5a08005167e144408c859f166e1ab42cd846f08c62e4407d889e81330a2c01f833b124d001604c8b41165e2cdc033889117ee00143b583b515062cdc3b5889110ee1c8c145838d0876025c5fb86ad0d46295445485e50f02288446283630201001602b8b410b360a2c04c8eb908762bd41c68cdf165e025c59b85f700ce001477b8ddb0a1a3d2c05786ad0d2a176c5fa8ccb123a17942cf8e7b1cca15b40ee80ee815f162c5fb8af5166e22445a08067051603342cd8b2f0c3228842cf8a831842109423a80f7014a193451685150d9e332c14580991d722d0402b843b15ea0e3466f8097166e17dc03380051dee376c2868f4b15e62bbc2c58209121a))) (q (q (ReplayFast.packedGroup 6 0x1c041cf86b1101a300a00fc28b02a22ce400f81131361007e59c8bfd09510076597828b0122006c51786ab003a0cbc01c80c3029e0154181841f01e21624122401d9412084a00dc04305162f044bf8b09003e005400d801d0122247c02e8577084e084c59d859f025e055429c8851064a0a2c0a8827f147a23cc179857b0b0230a41af81990302145c219841f01a5007e0aa821b167621445e0897f025e14e419281f7040a28f42138b3b05da007c1af81ef016e02c42ab857715ba0e644df421b8436025c2138b3b00a200fc29c832505160d643a48037105e107c078421b80860a7c1c7809684270304216808881a7034c07842118846106404380e701e2029438384b2840b2cec176812f0b1227320fdcb39008a2ff4001828b0a32169c0a881930f3e247c0f58021168507de59f85110bb102ee59f8511023202ec445407d80fa15920facb39167617dc73d8e651d9a2c1c2a984fa83e3302c1da894283c3169c5a041d78c3a085c2bb81ed0cb106ee53c80b90e5906d65a1815513560c5a0c3cad5168505a659c843d04fe0c5401d860082cf10ec61f41619686201406d839114f1056e06d8b34826b010c6cd8cdf0b5a20f407b81c2824b258457580cd0d5d046e5af811b172d047666f86c28237188458541159ac2353c5f9821f1666366c15085290239040e5a1804b0ed1036e06d8b4282032e5c56b8b1b0c11037e766849b09f616c40da40dd84e2124206dc04b127102b65a18add128619aa053cb43100a012c4b98b090869020e28c8ad2802f005c2d38b40802f2d0400b80830d5a2fd2041c0831bb601e46cd80711ac20d0c402801719be087c1388bab16962cbc0898ef71666224458a8a210b422a0c28488570e0603744a18d4f08d2399475c8bf31d9a150431984fb16be16c424d8a270baa291c6cd8ef7162a3d2c0a586970b12099c6d783608107020c3568b2f00e22ccc44885a114422014025885708ea10d43b484830135020e00b8bf480f3005c5a080790d5a2fd203ccb2f00e22ccc44880791682120c402804b01062b1c11586b5034e068c3548589102a136a041c0791682168424188050096020a04dcb3f0a2204540c6808508c5020e5108435176501e603c85a1168101e651080711666047c02585cd167e045440286670aee005c03c877b168214440c68bf5010a030c0608a3d096901e6402889104fa2fd45a040178bfe012c4028b0900f22d042d08071166625f403f801b002e1a1203fc781131210d203ec5770ae619644da8b3e80f32c2402588050aca01c4599809700f201f4140827b00fd01f60388b3300f2025c584804b100a15944be80830eee0a2c089857d0b7a01cc220807d0cc5020e4028b0900e22ccc4be8079012e012c2b2889102b60a4c03f85bd00e601f43b484410e9a240408d8217133a09a203ccb09100a012c2ff8447080625f433389871312110440d87d106cd01ce03c8073042d01f62ae8559114501c65978893100a01f40388b411442040c3568bf480e3288402180970136029c03e8a471b3614f47a588050036005c025808300e215cc2b685710aca2cfc79c84830456294c5d38b410e4229544c083251bb6215c0b68cdf0b3e353c2ce8605009a044c0dd850b1cca3ae40c88bed01bd01c606d807108de2d02038c043012e01fc06d807100fa10ec402853d0136029c04183a30096120c2dd83b7015a20bc00f8bf517b205a424240df986e0b7c5b78b4b04e22eac2a08b411dee13ec5fa858901aa36bc665883d0d5e2bac1a38b5f0bc6313404f8b6b0531036e02180970b7a14f40928452814f15442ac807e8107012c21a8663167e120c45a407d813614f4402804b161204d4402889300862c2435581030136291c04b8d9b024a14f47a5801b002e25fc4b9898713123ae417b85890afe36bc06d8f39174e01f4241858308a60204042822104f62d0427d8ecd162a376c04e84431a9e061c6b182e31cca0d0c66f8271169620f45f98bab15d62dec2a08b5f068e16c4109407d85ee2014449804316121aac081809b012e049429e86ff0b7a13445a0848108fe059c04d8b09100a1bfc55b853d01b62cfc2c285791312261c1d18043012e049403f807d01060274221859901be044c28b850b014e04cc0804135902615fc2418435116a2cfa081c29305021ad2080c44514f1020e13a81f102c101f603e808281b712dc5a0409b85ee010c092853d00f613345108483012e224c402804b0aca16f414982810d6a058c5a086ad17e9018e2de8113099a01e410b405992d61944327405397e617f46a788111995012e0028b3b170e2d040028b3b15ea115417b81d7166614f43c9804306ba014c2c58101060e23741f1806301b602f40f781030d521394040809b09d628f402580590436088409a82870b3e2d320ebc00516762bd422a82f70b16075c5a085310a4e1e4c35485e708561ffa0ebc005167631b451081f517ee2cbc2848b37112607840028b3b15ea11540eb82f70a1a2bcc577858b013a1bd40b18ac90d562d040b6829308820e341d7843b0a6206bc32a8063014a1e4c1af864f0c9a270c04b8ad90e221b3c10489f713de0b4c19a8a3f12c61a4a0fac5a7168107be1ae8793140d078659f8b41000a2cec57a845505ee162c298832508de1aa426a89d30719075e5a0800516760c942c58af5000a) (ReplayFast.packedGroup 6 0x2cbc59d861914661a2435b822d0339024e338866f12322cd2043cb3b00262ccc59786ab084e107c44b8b2100ca029404386710cde2cd43948028810f0a2c0098b33165e1aac2d08b43161210c429a85a7011a10cc5518aa5112e2c8401089090a461b440498087165e16845a18b090042004c59986ab086214d42d3808d1212148c1458433113a2a1c48287d10a362cfc59c88470f06082a043c477010e1fec000882704ae08243c18799032a220427e830a810f004c59985a11686201459a8155085a10cc03280a503da021c20f8b2f112e1aac590827f0051024e5a18b09112e1aac379876f0c6e2a1c11b8b3f15aa2a5a046c80d0e0500d60ae803481132ce453b8bfd0a32011416283410b4a09fc01b810d162d01fe402866f034d00860098b33165e01fc5e985a7004101fe0098b3300ca02940d18bd3165e225c4fc89fb13ea0e8c4b9898712fe203424488270876025c3098047051622bc31d86cb0ac21a4407e842907d60a7a032c013166616845a1807f101a01944fa89750881020e59d8531083901962d08b4300fe1fec1458805166a203c40681ed00262ccc2a38b3b165e168c0418089118229dc5fe836900c902262d08b4300fe1fec4028b3503da0a2c2d180131666151c59d843108aa0e34233406587620192041c07f0b422d0c3fd8805166a07b414585a300262ccc2a38b3b0862020c03f85a11686225459f87fb012e201459a81ed0516168c21d880f101a004c599854716762cbc44b86ab161210c451889750c9a194c244878100aa00a40008531036a0f7413f882f01120d1456781cb01fa0be414f84a5017a0aec1df408388aa0e34233407f80262ccc59785a1168601fc2d3802080ff004c2d08b431666151c59d807f01062c24218808d0caa15dc2c580131666151c59d845500fe2cbc44b86ab0b422d0c58482950862008c29881af05ee2cfc2db879315be025c4e28063123102362c585471676115459784830d52179c47a84c3085a14c40d7879306be23a42db408396862c2421a8023167d01fe0098b330a8e2cec59785a116862c242188b35009614c422a81af0b6e27d421a8769167e120c28885a70ba501f608c8c3480df201402585f280a7057406188e08027004c5e9405181e21c1c073401d8186055a009c01d00262cd41d08a0880432c2444b876f1751006e1108597021a104448c827f01560efa009c5a1165e004c21d880500962c24216802100de2cfc21a89f50036008444986ab002610ec402804b003a2c242168151063214640228a891846020c19e832b012a01fc100841100fa2cec124861504fe20bc046401b967227d400d88930d5602744fa801b085a004c21d802100de224c355809700a60c9429c845500a20fac1f980a5164e2c045504051802610b421d802100de014c00b84550a720c942d3835b13f227c4402804b161201fc28d805100fa05d433c861f05a6253c04989d90a41014622a89f10876025c45c815f053e0b4c02882f70d31027659d832508aa005c1828051160210440528a4280ff01bc59f8097100a012c0a881990aca058445c815300c101be14581510232144413c87af031d014e2d3816313f227c401080130876025c216806f0036004c27d8ecd1d7239ec2fb8e650042353c4b280431b360b7c0e285a71bb60dbc39785b1130e2c24402898908860b8c1388bab01f21a0c79c83a5167e358c1ad89f913e210ec0258151038601f42b281751e96120c29986290a36122c11782d314b606e47ad83f30eaa19940e082b3036616a458c833916ee22b43198cdf00a501be45c815f07760b4c05c815300c2146c2458b890daa10cc2b04061851605442ce8592804320142ff809c8027201459780130b4e0272009cb2f008620140258b0912e6004c21a8b3f023219642bb8103090610b400d828b02a21bdc43480911672075c1ba806f00c22cec22a86e4803b168459786ab065e053c473805510a22cec01c828b02a202c4061815705462c24216811302322cfc00e80a70096201403f8565012e059a00ec113165e214459d80c302ae10b459a85a7003a008410081ff06ea059a00ec113165e214459d80c302ae10b400d841f084e02dc59a809706ea2464059801c816f2ff400e40b181622cbc355814f11ce01544b5805c81632cd42d381fb087615d4014837708e6192c0c88589014a065c095405d887600a606180390516025c4858574803b2cd414f8589048d006e5e98b2f00362cd400e8b3f0b42226200ec01b166a201444983a90ae600742d08898803b010c1458511023215ac23780bb04da085c0488b448037006c59f8043023230d200dc01b03d62d0c584897f03da10d42c5812f003a006c0f58b430b4e00a4517801b03da07ac0978533168625fc58484350b16079c0f4828b02a2189c04b805d09b210ec2cd85750b4a0f7451e8c45082602ac39683bd076e29840858a530c52271c15784330b3e142c5ee88a90fca01b4090829f02f60a5c091402980422cba00ecb3b10a223cc2d2401b886216845a1842d083e10cc510801d0036010c1458533025e00a40588b3f03ee0464288879f0ad605ca014c5a70516054459c8bfd003e1464022879f067e064c089829f01d22cbc01485450a6d02c65a1897f0516025c313859711520a7c0dd805d188a155c49e405d9686136447e8a2f12be)) (q (ReplayFast.packedGroup 6 0x1f440fd86e309e229fa002c043166608241458097115225142ba8b4100260e3421b864110fa17fc59b8c490a12225c30c820b086a1f242c58005054a1a8c59a863b08ea1f2c343876101fe0f9c144829f07ea04cc1e2852509ca26da02bcb3f0a22046402b4049968228842ff8b37015e010c5998b3b00ce04ec09f81a1167e0124597820900d5019e2ff8b3700862ccc03387790205019e0578b3b01a22cfc510815300ce2cba081c0af00862ccc5108b3b0006034459f81af04222cba068ca21015e2cec0688103015e010c5998a210bfe2cdc62481530a122cba081cb2f00cf17fc59b8c49086a010c5998003035e02f45308619112e28e452a80670ce21932033c10300ce2d0a070c0131ded034659d80af168201240218b3300d628841048b2e809311bc2888a210bfe2cdc0218b3300061ab459789a70c3201240f8406b9682010c599806b16750126227869e80570304061838d16822cfc28888a708f2026c28280270ad200ac14f894105ce0344592882e805700fc015818b133e01240ef4027871a2cfc45385b911da231c01f80270056043c1eb818b01c20b240ed89f2840f17041948b3483973cec59f8f4b0926073a082c207039501ae59f8573012e11bc21d828b0aea251408c83790a2202ec5d988a90842216c03581050446169459a422d9d7213ec04f4227966a36c45004221907a056a08fc043023e2cca0a0c3970281078602182831665056e57581e11bb5006621d838d003206ec0ad421d80960582086c28b021a274210bc251042d02ce2b988a901d624fc05941bf851606fc5d6421b83ea126c50f821a839f1d540e7421b8eaa086a0e7c661036504065d18101115a3ae40e78e7a843719b40d941cb8b5206ca0e0ca231472072a0d9c1b3015e07020dbc04b036d01663f8805881ef090407b421396de1baa049c093168106ee04b81bb1685023659b808d168508462ff8b62841711f43dc8b4283cb0e6c0f24053865e014a037cb3500de2d0a104c5ff0cee2d0a102c5bf093507fe2ff8c1283f71ccc00141f78bfe17ec5a141f18bfe2d6a0f7c04b0b9907ae39a805e83d30f6c2ee41e78e6e017a08fc5ff023d03be077861683cb0b4c4cb83be83670acc05781b2812b02545a141d783e22d0a00bc0171685074e18e8b4280f301e45a1404b80962d0a002c0051685072e1938b42836f06dc5a141c9897a2d0a0dcc1c9168506d61d48b42835f13645a141a1973e2d0a0cfc681168506761a88b428333132c5a1419784e62d0a0cac7471685064e4578b42831f302c5a1418d90ee2d0a0b9cb531685059e37f8b4282cb1c8c5a1416392862d0a0afc857168505762a28b4282af152c5a1415388d22d0a0a7c4771685048e5288b42824325ec5a1410b930a2d0a081cac5168503a64078b4281cf25e45a140d395b22d0a064ca53168502f656f8b42816f20345a140b38ae60592058c6ad01922cda032cb35165e19a403286c8815f16845a040ab966a224c33786c8814f0cac384409d965e2cd433487bd0d9102561998a54812705b43b5851c810b02140c6408785161bda032c1ab0a2900d652a8a9b051900a64228176804312245a140138026169c59b401380ca02942d08b43005200d459c8bfd087a0f5404381ed100a2cd41278013024e16241214013806a2ce428c8029002616845a18087100a2cd40f6843d07aa2ff403280a508620a7c048819902ba10cc0494013806a000c5fe8029167210f41ea808703da16845a18805166a0dfc2bb824f1612008403280a5086216041218127053e0244009815d0866024a009c035167200a429880130bc1024e001828b167210f402280f10ba20222009c03517fa00a459c843d07aa16845a18087100a2cd40f68065014a093c1218127053e02441fd81550a620a2c28c8431008a0cfc0098b33165e225c355852708fe131c02880f11642129c1f283b900a60d54108827e810f00d40148b39087a0f54001851917fa16845a18b0900262ccc59780210862021c24181030caa2cd42bb81e506fd021e29885a70ba500d621980290b422d0c597843100262ccc04980870b422d0c04b828b00522c240098b33165e225c355802100ca0294218815d0072238401a8055087601443f8863b1486117c17b841115ca22bc24b4093967e169c21c835b00462cd2043c5a11686025c5978065014a004c599843b012607b40d08805101a174459a854d02aa09fc00080870911024e01485a116862c2459786ab004201940528013166610d42c5804b166a05541ee855f04fe169c00088250ce2069a043c5ed104d00a62d0808709062d0c584802100262ccc59d852702062cd459788970d562c8403280a5083e10b42af8a3d0051021e597801316662cec30c8a33112e1aac3668b210b422d0c0108065010e067c1458095027e068404e82ab03a6029c491845d14e60be4224809701fa109c04940a780262ccc3b58b2f112e16845a18b090d5611d414584311672146421e80450dc210cc0578c20813b2cbc032809500262ccc44b86ab0342021c59d86cd164220a459c8045086630843678560812b004c5998b2f112e1aac59d86cd1466021c0cf85a116862c2404a8087165e004c5998b3b0c3228cc44b85a116862c240108065014a074c3bb87d11212119435b82f9044e24ec56d4095812a241c2d38bbe812b) (ReplayFast.packedGroup 6 0x144c3c78a7b0842176442d82a906da043a039c5730aca08d459f406d871a025c21d83bb166e2cd40af86ad023e025c009843b049a0a4c075806d1d7222a45538e7b1b5e332c15b80ef1bb639941b78b39167617dc39780371b362d044498ef704462c441db80b919be09b414f80e314f616f40398bab1e72052407c80e1024a08b44568a1f01ed044659a8b37012e057c05e40f796ee0fa451381b50796099a01bcb37166a2d044498ddb1b5e371c13480031b3603dc08b883d15d63d2c59a8b370446034427d8ecd1b5e093466582b701de376c5a082690006366c449801319be038c5d583ab047600dc75c85b11dee03dc4f28f39143e2cfc73d8dc7183e1a0c51381b51632099c15c81e703660d1c2d488ab18ee04740884117966e088c12081119ac61dac510807481ef376c6d78b35166e088c5a080d104d2000c6cd88930026337c0718bab1cf639945838b3b167217dc27d8ecd049a332c15b80ef075608ec01b8eb90b62012c36d8ef71e9603dc3a68b331ac604d445681fc81ef3d2c59a8b370446034427d8ecd168209a46ed8daf0006366c449801308760e3466f80e3175600dc75c80f90d062cec59c83b5056e03bc1d5823b0b62025c02586db02621b2433480ab1dee243c1468a2102be044435686ef0dda0894115887d0fce1a342b28277077607cc1e383c51eb60d3c79c821a81db116c0d94037966e2cd45a0822301a209a459d803716720ed402588930db604c40558041042e02b411a81650e62063c599887b08de3152020cb35168209a459f8c5b01ed00de59b8b351682088c04b804b11261b6c1268319144230740af8483039a1ab41378b3f0a1e0b4408b8041006e03b2137c6a70d4602b20dbcb350446012c51c87c10cea237c0db424d966e2cd45a0889304461a544398c2081c730dc16f8b3704e2038c2d68ccb1ac61a541c040f79d9a2cec59c85f71cf636bc66f8c3701de376c732836f0e5e000c6cd82df165e004c77b8b331ac20934317815d04e220f46658bab01ee2c1c0fa8005006909a659b8013165e0c9463686ad1442057a132c293050218e2130cbe7167108663d68b4083d7012c46d85651291068659d853105ee16320adc1eb095e1c3c10c83c9034206ca0a2c3110bb9046e76687270b622fec4f481fc8223094401a40df905e2eec0f6811080272d0400940159d9a13ec2d88a1f160e2f2c6d783fd002a2dec0ad811b115a126c51381b504ce2ddc0f38145068e112c6ed8f4b01bd09761288b3e84b3171c2c3831307d109565d18202821f02bc0874103815e040a068c0af01a10066057801880af02bc02b404f815e013a04ac0af01290876057821c80e302bc0388b4283af02bc0eb4017815e005a06dc0af01b5037e05780de837702bc0dd407f815e2cdc03f8b42811b02bc046406f815e01ba056c0af0159074e05781d282c302bc0b04079815e01e2025c0af0095070605781c083fb02bc0fe4215815e08520dbc0af036d072605781c884a302bc21a41b9815e06e2125c0af091d092605787de848f02bc5fc41af815e06ba122c0af1855067e057819e833b02bc0ce4199815e06620cbc0af032d041e0578106832b02bc0ca4193815e064a11fc0af073908f605784f2809b02bc0268b42847302bc520418f815e063a0c6c0af031905ce0578172846f02bc5574167815e059a0b2c0af02c9058e057816282bf02bc0af4235815e2192119c0af0b750576057815c82af02bc0ab4021815e00820a7c0af029d048e0578122824302bc090410b815e042a111c0af087d03a605780e881cf02bc0734187815e061a069c0af01a5032605780c8842f02bc5144213815e198a105c0af0cb108260578654816f02bc05b4205815e3122101c52d045907ee29f84ae83ef2f143ac84010365077e6cd883d02b618cc6e28dc71662226c42440059cf62cec59c8e650bee22b400240618f3e01820edc151012e011419e832b0585072e25781b584060ae42d581b283430bac2d4413b9ac616b46a7813a82a72cd42948db119be0d1c542811d17e6332c4398d4e81c730dc16f827113da0334071413f965e295436e413b9666358c0e186fc826702c436e41279e762cfc101823f083606ca087cb35009610fc3e081c08207162c0258a3709a503fe5f1867a81c336bc62340d1966a224c0da40bd8d5a1a5432d409f96be027a042c091042d01ae4178bb100a21fa2033cc5b167d015e4ca89a10cb1013e4cb89a50cb1012659d853f0bae099a01aca270e32072a005c035165d00165d18204800710ec5978043015e2ccc2ff8b37112e31240248b411676000c35685270186109406084070bfe2cdc6248a2100862ccc44b8475052a18dc1c68baf03ee082404b8815000a002c2c4872902aa0294050827f0a2a0ba417a80fd053e26b403d812709ee0214267400b80862ccc2ff8b371892142459a804b03de02ac43240058bfe2cdc0218b33167e12542888573150e0a3c5d2888a80072d040098a21015e010c59982090516015c2ff8ddb008635840578a2116662cdc44b81f71a9e082466589b90c7a01245a0838d19be084c5d58e7b123a3994583800b099207d42ba828b012e2cec3208baf0b3e166c62485090c3203847a580030bee02f4002804f10ca036c3f98b3507da05542ca88ad04fe28f40fe8001065a0ba417a8eb9051a)))) (q (q (ReplayFast.packedGroup 6 0xdc6a789650c161acc3be8bab17f6013c01b80091ac2010c6ed8d4f12ca332c30586b30efa2eac2ba8bfb03d2366c6d780c119be2d040318151051637141fe8a470c422e8c4568e650656029c611820d0781018e1a386af125e007c2fb8ba3115a399418c8b2c809f24740b54041967601c40208b370446012c5a08b4909dd010673288ad1746032c310885d18a20d1a01ace65166a2cbc44980131dee088c0258b3b0a7e019428383e9144e06d402484af0bf21f0475c860f038100265108008802304dc4ef400980223ae40208009165d009e288809880132cd459b88930446012c12883a3004e004404b8013168200dc2cd843b1d72376c6a789651996182c359877d175636bc07783ab1372013c393828b1b363bdc27d8cdf00ea2cdc0098b350446012c1288b410022337c27d88931d72376c01b8d4f12ca332c30586b30efa2eac6d780ef075626e4013804f0e4e366c77b816d00122d040b68b35166e088c02582510746009c0088097002600dc2cd843b0516024c28580350d5a05fc0d2856110fa08d4039818108ae08740b785e4806b332c01b8d4f1372009c02780111d7236bc6ed8b3700262cd4111804b04a20e8c5a0843b19be070c6cd8b7b00f205b404989650c161acc3be8bab012e0a2c0ea8f3909f6224c07783ab0e4e3bdc0318b3502ae009c01b8b370446012c12883a30026004421d8097168205b414581d51e72337c27d8eb91bb6353c4b28ccb0c161acc3be8bab1b5e03bc1d589b9009e1c9c77b8139027a14240bc818502ea00d428d85191cca027c50f808704ae01b41ca898d08c20e1c440826312dd021e6ed80371a9e259430586b30efa2eac75c89b9009e39945af81c3166a2cdc111804b04a2004c21d8d9b1dee36bc117867903ca0fcc3328c0f0b660d2c2aa84af07d2289c10a406383723b342d88a1f010d002659980310ef21ddc0dc8ecd0b620024111804b04a20e8c04b801308760a2c35680bd034a29545fa887d167208d40398225167608742f282cd078a0f1c03140098012048c11a8f4b00fe02ac16388830f621eac3278d77035601e41788587023607f473d85e308b23992004cb351bb600dc6a789650c161acc3be8bab1b5e03bc1d5872709f63ae459b822300960944449877903723b342d8816d00260e8c21d8cdf012e166c77b80db0aca08740c380d30376102c1fa81d900f2161c189849b144e175404a81d9166a055c66f8b37112600dc1458d4f00263bdc1118ddb009636bc22f845708aa027459d8e7b0fb200240bd89e902b6094c0a6880705b1025643e8527012a0c9429884390132141203ac85500ea138c5fa887d11522ce473286a7034a2cec73d8c1f08ae027c456823500e617dc06d821d08162ddc0dd83cb03c62e9c1f48ecd16f601e4513853f0baa056a04ccf39010d02567668097002610ec75c8ef7166a088c0258b3b1cf6017c03289e904ce1f640da815b1e7214ec29f40938446012c12883a30069021e0098ef70a3239945af849b144e155413381b480f30d1c066820680db270418140358a66025c21d828b0c52167424185270aca1792008c011166a2cdc111804b046603241288163165e14240268b3280232cd40258b37044608cc2418b41006e009c0088855167e0464288828b0876025c2b98463013225142de80bb127e0a7a008c037004e2cfc08c8b410a222cd40258b37044608cc2418ddb1a9e2594665860b0d661df45d58daf01de0eac4dc804f0e4e0a2c6cd80131dee05b4016851d0c5239940638765008217a4167809b010e21744038767165e337c0688011068e178c0a28203093600d2027cd9b006e353c3058ddb0542070c3194041806e009c59f8b410a220a2c6d78d4f12ca03bc6ed860b0d661df45d583ab166e004c77b806708de2ccc15087270082227404985311672399459d8e7b183e1d942fb88ad04aa2ddc1f4803480832cfc5a0846f004e0464288828b166e2cd4111885508760ab404b80b2804f2d0459b8b350006010403c8013087600dc0218b331122088c025804f14422cdc0098003064a01042cf8b3500f200dc0218b331122088c025806d000208ac01380af03dd009e5fa8b3f0d5a030c13e882f0a2211ec23a829509762cfc288843b0b360664013406d966e2cd45978223009601b40d280ab102a055a036cb37166a010c59988910006004c11187d117762fd2027ca21042609441058483167e15dc2888bf50be2167c2cd86ad0182030c13e87cf052a009c44e4041966e2cd40218b331122088c0258b2f0082048407387d1144230740f08211039a205436d40418096288411c4037965e288401b403d966a025436e4037966e2cd45a0801302be1ab401b832518d900de59a804b166e088c0af86a70d46047c039824d022236bc66582b701de376c732836f1672366c16f80970d5a004c21d8b411dee2cec73d85f70e5e00dc0b989531666358c0b682410efa13ec1c6887d175604d45838101115a152401e811116722cd404b8b3702be1a8c111803712a61f0c21d8b3b071a150c3b8890f0d4e012c02b81d304d601044a681b6807b3ae41dd8b7707960fa419c82670baa049c0da803d1e7100de59d8b3500962cdc111815f0d4e1a8c08f8073049a00dc0888b39012e1ab421d8b41052601b407588a9147e08cc027805703a6120c2458b3f0082) (q (ReplayFast.packedGroup 6 0x42c0d3402f800a21446314007800e0012016c0e9122500ae15f80210495009e5338004803701f400240198b5a2dbc6b1876b1a9d005e127801a802b3bdc00940099d722ddc24681ca800b2d042d38a21166e002459a80271682004c002832500320e8c00a8b33165e1a542cf8017112200dc111804b02ae17ac28482950d9e115463680d50056068c16387b10c9d00ae59b80131682166c04b82231122056421d804b046a2e740b0800108222ec44cf8b7c80332cd459b80270446012c5108250802b2cdc59a80270446012c017802d166e004c59a80271682010c01b80050056376c6a789651b360b7c66f8b6f0efa2eac6d7883d00122cbc34a88930a720c9411183a3002a006459a80370012009c0028daf0086366c6a78b371682337c5b7883d1bb6259416f877d175600b41d18015165e224c11181b9185d006663680cf01aa308436a86d70d9e00640d1864f00aa0bfa00ccb41144201c404b843b0446012c11a8073003205840ed83b717021044169806100ee0dec57e402f9442094200acb3716822cbc34a88930446005401786cf184100be59786951126088c3f88179185d00566ed8d4f12ca010c6cd82df166e2d0466f8b6f1696302473e8013005601c404b843b1d722cbc34a8893051621440a881c3064a3bdc1118c6d03aa0304067840718423ce43bc818502f205d436b86cf1ac625ac5f9840d1cca09840d08015117500b659b8013166a00dc0138005005610ec0048b41165e1a544498851064a088c0258a21185e308412886d50dae1b3c1d184550ade145458880a50cde03041f5802d00e62cb40c286150d1e0982016c0970876076c1db8b8105a61c6c030402b9442013a002ca21005a009c0048037166a2cdc111804b04a208a4002802b166600d45ce4005965e00f473d8daf006e353c4b280ef1bb639941b78b3b167217dc397802d11fe009c59a8b370446012c12882290006366c16f80090d2a055c5d088b10efa2eac58381f500822cdc34a81570d9e224c76680031b362cec0098ef70446376c0258cdf0a2a19bc03f81d302763ae400280a3144e099c0174041966600d43e8403d805a2cec59c88ff004e2cd459b8223009609441148009165e224c0dc8ba0805f175410a402d966a2cdc6ed80370012009c0168daf0006366c1718d4f12ca0b7c3be8bab005e288473d8e65160e2cec59c85f701ba2ccc0e18d6300263bdc5978cdf070a224c34a815702762fcc36a86d70d9e22b45bd85f50ade09545d1814709360d1c51380490baa0852017cb35004e00dc0168b33144200ae59b8223009609441d18b410a320544015823301b615dc0ed402d805e00dc1458b3b166e2cd40138b410012004c111804b112200b421e8045021a00d459786950c3228841288b9d0746000404b806a805b00d473d8daf006e353c4b280ef1bb639941b78b3b167217dc3978009166e0afc0138b350006366c16f80131dee088c025802d028606bc0568ecd1d7213ec2d88cdf070a2dbc3be883d17562c1c07c849b144e17547a581fd115a2bac0ef83fd17e61f646b0875518b603b201acb3700121a6c59a889116762d041118b2f0cde14543678c20805f2ebc5a0402d966e2cd44488b39004e0024111804b09be1f443a6819d035200b42fa86d50d7a053a016c6bf0dae18fa015c4830a6618a2013c02700ce2cca013cb2f006e2cfc08c828b00122cd45a08511166e2244009846f004e2cdc0048b3516822244111816d185d009e06b802d0c522cfc2378511071a118c5d9887d082212fc26088eb04b5002601b80091ac236bc66580431b36353c53e80fb004e376c5978cdf0249009e5a08013007a21f459a8b37006e00246b08b410a66009c0158e7b167601046ed8d4f12ca332c30586b30efa2eac6d780ef07561c9c0a880431b36358c44880131dee088c02586ad0266149c0328b2f19be213c3148f390a3239940fa88ad143e00d40178f4b043501360518266805f1f6463b83fd005d00f6212845f0012009c0158ddb006e353c4b28ccb0c161acc3be8bab1cf62fec59d80411b5e03bc1d58727166a2cdc6b08b410086366c6b1889100263bdc111804b00c617dc62d8f391e962cbc66f86190b8a00f476681f9143e0134732821b115a126c3ec8c77144e0ff4357805a809b2d040a88223009614645108251009a024a01ecb2f035e00f2031cb39003e024432d405b868e01240da402b9ac2019a013c0091682016c5a08a21166e004c19280091ac200dc0a88d6308aa337c0208ddb1a9e2594665860b0d661df45d58daf01de0eac393804305162cd44488ef70446013c75c822d087601c42cd838d17ea167c0998bbb09361ecc0158a2700de1754052809307d61b94285802710ba0fd41f8837d0601016e6b080671ac62cdc59a822300962cbc51082510a12115459a80131ac201c421d83a3064a358c448822316222eec0dc87b300de020c17b80a514e1013e59b82230096019c0268250808300246b08037008239ec428804f087a01140458b41021a09fc10c404f808239ec6ed80371a9e259430586b30efa2eac59b8b350012358c4488d610026088c0258e6516be3ae45a0832517ea288460e840706ca120c0e8805b02c60972020c0091ac2010c6cd8ddb006e353c4b28ccb0c161acc3be8bab166e36bc59a8bfb01e607a475c80411bb6) (ReplayFast.packedGroup 6 0x21f422b83a1012e0a2c0aa8045017a1f3c13f8051006605ec239820f1665005e2d38b4080132d0400485a71bb50026001801308762d04000801b167e0024510805d07462c442cd8457002e10dc2b681dc8013000c004801b167e288400c8d4f007a088c0258b41002e2cbc2b288930192048c52a85a70fb90066009800f007a088c025800108762d0400c8a2100ba0e8c588845f0b4e005c59785650c321424064812307a500666b18cdf17e5005e21d8097071a0eec05480b9003100260028009071a005c052858907ce006401e800500122d0459780170cde02941c683a10446012c0aa8c1900460e9c51089e3114a01ca011c03d000a16241d0822300960a241518a2100e500660028003002600f421d8097071a0eec1fa8001168210dc597887d08ae088c145859b14d2169c0898a210822179401f899f04920af4078818b111a164200bc019001a00bc012801500062d040048cdf186e0b7c27d8ecd012e10ec75c8023002e01545b780dd0c663d2c2d880f30936289c0208f391e7615cc0d884ab0516009a020c015143e2c640824017800a000c007803d00022cbc44980970876353c00b828b14d2060c62140238026003c01e8f5b1eb22d04000887d078e0f141fb83f3071a10dc22b80970876124c2788b3f0fb20e1402086e28033004c0178025002a003401e800f168200040048cdf186e0b7c43e845f071a10dc22b84fb1d9a025c21d8eb9126e0eec59f8f390ae23d2c00b805516de037431985b101e6287c24d8a27163207dc08282671eb23d6c45589df0146036454584f1111a0a1c3188356802f00f40078b4100022cbc44982230096025c21d8d4f0516310c2d38045144200b459c83b500e500260048003167e006a004c00f007a000c00282230002025c21d8b4105162cbc44986750046310c0228b39035e0024510813f0eee03240f54009800a2d046318b3280032d04004801700020062023c025001e003400a89e900be096451381fb03690006007803d000a2cbc51c86190d3e00040aa882e803300145a080c301822ccc5044017807a00145a08009002e1dac59980c30182282200bc00d001e00bc01e8003000a3ae40628ddb19be30dc16f80090032037427d8ecd0b6216241c68b410a4e09c45d58b2f0162030c060809708760a2c00d8155183220bc173800105ea011c30c8897144202343bc804d0042089c31b83d300b2117c0a68231002d011e01e800d005e00140018b4102aa20bc00d8eb9018a376c66f8c3705be002400c80dd09f63b342d88271175604ec0264009807a00145978009112e011c5a082851665011e002882f16820552004ca21007a00340178005018a337c61b82df038a2cbc6ed8b411d722eec0238223167e30cc5d584c9009e20bc0048ecd09f616c40268227050a087a026c025002a003479c8a1f16823ae4079849b144e06d43d6804c809f00145a08154808f000c01e8197012e050406f4009807a2eec004800f007a00140018a39177602dc07481ed016203140a781970186030404b843b168205ec3678047001e00f40588a3902f61b3c06080c51682019c0868063009d019e01e800f168202c451c817b0d9e030c21d882f07ba0b141df80050006025c21d804513fe165c253817c808f2ce40d7890f02e2149c0aa80fd0b2e011c3c2882f07ba1a44174829e8013000c6b18b33018603045a0801b03863ce400483191659002601e8025002a003c006802f000a337c61b82df038a088c61980c51bb62eac2648eb90b5a089c079822d143e36c405b80e9167239942fb81c9115a353c5ed800880cb00f42418a3d054608fa031c03d001e225c01681c880bb00f4025822304a1016e1458005007a169c597889700b61eb43b5818d012e0e84202815480b7004c007803d087a0e3459788970c32025c18c810d051602f402287ad00d501560178c3705be2dbc1388bab0b4e376a027c00500060c6404b843b051627fc2ba8088808700e40c8400b801e00f451c83b5031e002a020c2870522277a01ecb370b4e2d0201bc529000900be6cd8003801a000a012c00d1cf5003e59d800d94422d042d38005012e00dc007803f005e2ccc597803d0162023459b889705162dcc5a0832508aa14c40aa852705ee020c41780250002003419180e505a6137c07484750c6e11ac0c4403d80262d045fa40379682003c59c843d07a900d610b804b044617e412280c904dd008e01c80350d2a1582007c00f018600da007c0051682008c007812d0b121eea011c01300462d044178bf4806f004c5fa8b40806b014c02e83ce8047004c5a08bf505e62d0401a8037166e2cbc0118b3f005e2ccc0588a21084a010c01e8205046e07fc123403d800a2d0423f82f31852288401a8037166e025c145803d153e16f40c98166807b00145a08397064a11fc16083ef053d00d6002803d168214c4241804f007a10945a082f3008600145a08023167e00bc01e8037166e2ccc0208325090610ac16082f3165e048c0648a5514421de40108531006a162c03d83ef053d013e3b1882e8087001400989190b12052a020c005005e00f401b8b4100462cfc24182f318520c9421582c114422cdc5978123019229545998897150607c413281ed049e26f404083ef053d00f60098bf5168100de2d38b40804700140118b40805f00bc5a0403584a2))) (q (q (ReplayFast.packedGroup 5 0x140c27c816305aa00442c4812f0f7e007459785330036075c33f825f00c100ae59c8169087a00ec1278bb116aa090c1ec84ac8053001401e8001001e00640088007090628842c4812f0f7e0e8451e801d054613e42818533003608f4104806501d200a40bb82f9035a19fc45982fd007100a601e8001000a00640048013000e0e8451080651192120c11e80110b1204bc3df8a3d003a13e45d7848108fe14cc00d8b3902d2007c21e824f1366090c0d683d107b22ec2008c03d0002001c241804b04463072003c00716720c641c140078052001c00080050026002400c812907421e142cf812107460544468801b050a318c0978533105e0a8c01c891708d6166c21b8235011e03fa003c0010012000c002802902a20a2c468801b025e14cc314851b0a16145c008803d0002001400488d1005200ac0918a21005a00142cf81510a6618a428b850b025e162c08180b5000e00746314007800a2ab4127800717c603d4050831b017d00b612880210546318a008c19f037e167c594891718c616241778039049e064400888cf02120212008c00502a20a2c6318011008500ae01e8005000600640a885330c52146c145801b047a305c33d8af902062ab458981ed14420822014c03d000a2cbc015802d0b16012c51080290536225c3fc402d801200f400c800f00022cbc1da801b03ae08f409180211442082a015c12f000900a601e80090002003c002801b031e169c0eb83b5005a08d4014828c804f003c0008009007a06bc015402380120004025805d0242074a00dc0030035006600482170001005e01780370441004600281bd0f3e01a4050831b01ea02fa004c003167e006a000c003003600dc0068025002a003c017803d144200246d881c71682000466f8c3705be30cc00b8ddb17561324597843b071a190475c8b3f1e723d2c00c8b391cca03e42fb8b07045a287c011802f000a005c6ed8b4119be2cbc0048011044e2dbc2d68c630aea353c0ae8d628023004c0178037001a005479c80091b62071c5a0800119be30dc16f8c33002e376c5d584c91d72006407c822d143e3d2c2cd838d086e21f422b80a307d2289c0e78011001e00dc012800d002600bc00a800500122d040008cdf186e0b7c61980171bb62eac75c801901f2028c1f48a271cca22b40978f391b62071c264822d143e2c1c59c85f70b123d2c2cd838d086e21f40fe81cf07be170c14e812a80472ccc6b0821f0c32089c02380a3115a0fa40fe8a27035e073c34f8389115631dc0a9819480330e3404b843b004615b400c402387760fd400cc013001e00f40028b410f5a2ebc2cd8001165e10ec1c68641086e) (ReplayFast.packedGroup 4 0xbc138402b806e0d1a014c015143d009e00a8a2680430094397401f8bee003a00ec8ff001d005e111803c80270004468800880232964004400b807a003c000800d002a002401b802f004a00146b086490686337c10f8271000e39943928b390bee1cbc5998b2f112e1864510801b1e72181c01a81af004e3d2c6d8800b199620f46a78a630062005c58388ad1746095450f80110b4e376a008c3470a7e13a41f48a27036a073c50e838918ee0eca003c0051666016a002c00500260024007803d0002006400880070906006c09785330a4e28842cd859f0a0613e42c483a1147a2cbc151801d03da2e5410483a302c610dc16a801f03ae19fc14580530072062c5b287a1033601a45f18201025613341e6842e803f002400c8001000a00f45108007090600740f682090242041c0088b2f074228f42c484f90a062ebc293812f0b4e2ce421e80330076007c04880a10256066c37087c3154e254a00fc01900020014004803d0b4e2ce400383a1147a00ec5108483003a07b41048121020e2cbc293801f0f86158c4a9401d807a000400280130012006400383a1147a007415184830b1213e42818baf090211fc299812f00221efc01483a301ce058c01082d5183a00ac002800f007a000400c8009000e120c1d08a3d054600a40738021183a)) (q (ReplayFast.packedGroup 3 0xfc011803b003a000c555803c8007332c0018114800300947a5801b1e72002c00380051ac200dc0198cdf043e00b473287251672007c0108bab007200a40188b3300262cbc5108ba30936009c0da81cf001a3d6c0008389001100060008c7700110006015843b012e00bc6d8804b002e0064011800f00ae0002007c011001e0d9401e400f8bda122c007402f9ac201040178ccb17e600d46a7402f805e2dea020c02f10a500fe02e8008802b00bc113400d801a0054024403b800200f40eb800e807300340fa4019807a006406d4037805e1922012c025115900d6007800105f60022019c02f068500c60128b06805b) (ReplayFast.packedGroup 1 0x5a080010b4e376a000c0071cca00040038b39000a337c10f8b2f1666288400d8015002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000000000000000000000000800008008a000000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000000000000000000000000800008008a000000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000000000000000000000000800008008a000000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 85, 87, 91, 103, 123, 230, 234] 0x4400000000000000000000000000800008008a000000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j4.mp hpred)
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

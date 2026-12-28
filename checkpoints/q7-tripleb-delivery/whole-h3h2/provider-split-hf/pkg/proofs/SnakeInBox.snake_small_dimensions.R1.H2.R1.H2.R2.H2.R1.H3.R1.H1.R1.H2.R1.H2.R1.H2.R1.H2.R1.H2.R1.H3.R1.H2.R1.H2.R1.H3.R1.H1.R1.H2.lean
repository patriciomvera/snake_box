import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf616c2981b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10e1dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635469893)) (.fork (leaf 0x2022043c841) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a31461845)) (.fork (leaf 0x1d21c434867) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b3)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c434851) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023e478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1151c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646a859)) (.fork (leaf 0x11218f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a23346288d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x13224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x106a0b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b45588d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c17827)) (.fork (leaf 0x1e62d459893) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c69857)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1b434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0x124818))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d81d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x18622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x79072)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bb)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x10f19b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c64859)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1111e3)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2744888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x17e2c45782f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1942682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625449883) (leaf 0x132834))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc21742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73066)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10218428821) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc2b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b7)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2023045c8a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023c470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101df)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc53827) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235469855)) (.fork (leaf 0x19224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x14e29451883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x112a23)) (.fork (leaf 0x1d22e454889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10e1ed)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466851)) (.fork (leaf 0x1021f43d875) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1622bc5582f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xfa1742d855) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5589b)) (.fork (leaf 0xce19431823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1121ef)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459833) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bf)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x110197) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39833) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c457891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda1a432845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18c7112ae)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10615d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c436851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744d88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61b43582b) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1c629c51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10d18f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842e859) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1d2394718a5)) (.fork (leaf 0x1722844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x20220438841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x72064)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b5)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2744d895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x16a2744a815) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a23346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1a433827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235469895)) (.fork (leaf 0x15224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433865) (leaf 0x120890))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15a2744688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219422825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1b235c2c857)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1111d3)) (.fork (leaf 0x14624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee19c2b837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1822844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bd)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39853) (leaf 0x12781e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c457831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea1b434865) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x107147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23344684d)) (.fork (leaf 0x1021c437851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62dc59893) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c456831) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742d84d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da374668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c61853)) (.fork (leaf 0x14622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b9)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4b817) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xca18c22825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc3585b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1151df)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748d1)) (.fork (leaf 0x15629451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1161f7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233448851)) (.fork (leaf 0x1021f43d86d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd219c32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a473869)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b2354698c5)) (.fork (leaf 0x18628c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227448821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1a432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466891)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x106605408))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10815d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c436831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10d1a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f470881)) (.fork (leaf 0x1622b45282d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf61bc35863) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x11018f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1021842e821) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x10a133) (leaf 0x1da394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433829) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d81f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eac25d8fac85e313a425984fb0a450bbe7f785391fe10bb64a88c0b129d0bae4948c43124d0ba67ff81b520010b963ef87dd03350b5e1558aea85ab255c551892a85a72c8c5ca40f981f2066a105c20b16ed0b464aa89571729075e0eb8b8484d738941358e26859f2dfc4a48c43128d0b361b28402858f232c5808a46854f0a9c5c042c389562f9c25642c196f61f5c5938812857f1f5c5c442bd96fe067c15488d1129d027604e861517010aee5bb818d0a0e073a15cc18d09490ade5c487cf160e2bb2159cb770e1e1e2a158c3d507a20672157c20516ed0aae5198a3503350aa64ac8953033d0a964e882a4854f0a144d382a593a6067a150c70f146a1b8a14bc13d027e0672149c97912fa066a148c94d16fd0a165c089a302ce269a13fd01f205d074e0e98e8884f7074c743427983a63a1213bc1d31d0509c60e98e808247048c6c9426d82463642134c1231b1d099e0918d8c84cb048c6c5419183223612131c1911b0509860c88d8084b706446bf4259832235f20c9c1931ac5095e0c98d6084ab064c6af425383263572128c1931ab5093e10c8cfa849b086467c424b843233da124c21919e9091e0658cd483f307e4662424583f2330a0fec1fd196d086e0fe8cb483ab329c10d81d51931090610d8c94847f2dbc46f423d96de1c6a112c0b5086604ba10fcb770f2a302c3c9420386f206620f9cb7f0a0a0b8c19841f19d3e3a840ebc8dd05ca2dfa0e9ce7d000239fa0e8cd650df2359a0e7c20116ed008e09780230269064e6ab81a51ab106466bc8d7b031f063c38a871716f6064c5c2418f96ee063c0c88b7b0e322e120e6cd65179a359a0e2cd951b2e06ee0dd81c516ea1cf45bb41239b0e06a46c4411f823e34b2005c00b1a7a34b40e6800b03ba086469e812319d633ec686800b1a7e348c68b41cd99fe2f0c68041239a5a33745dc8cde8017087c091821919fa0774677820319b607e466581d1039e074c0eb81f1039a002c816902b18b5002e0058c68839b073463b41f183e232020ebc1d7191d074e0e98c9e839f073c65741d183e632f2091c21903ba032c0fc81fd1a22344c67f8d0119f633ac6768cdd19ae331465b812303aa074464b8c991926321c0668c848247329c6508122843f349c68b421b8436320c0d08c8484370744643421999e2069c67941dd8196080c66c40cb8432086c0ee81d503a232a46558ca3192e32646498c870196321210dc1fd197108660fc8cc68407080c0fe81f31975080e0fc8cc883fb32c40018cb283f332fc0d18cc083e7073c0ee8cac839f074c0e78c9c83a7075c0e98c8c83af07c40eb8c7e83e307c40f9902b205231620f9c00b18cd07c60e68c7483bb073c0ea8c9a839f074c0e78c8a83a7075c0e98c7c83af075c0ee9029204e315a0eec00b18c9075e0e68c7283ab073c0e88c88839f074c0e78c7a83a7074c0ea9027204a31520eac00b18c5074e0e68c7083a3073c63c81d103a6408c8108c5083a7002c62f41d1839a31b20e7c1cf03a240948118c5283a3002c63041cf98de07365b68c6a80172da462e40098012300400541cb80122ffc00541b580122ff400541ad80122fec00541ab80122fd4005400780122f7c0054005800a2e9400341a9800a2e8c00341a7800a2e840034003800a2e7c003400180022e7400141a580022e6c00141a380022e6400141a180022e5c001419f96de2dac5c8419d96da2da45c7419b96d62dbc5c6419996d22db45c5419780162d94004419580162d84004417f80162d7c004417780162d64004417396a2002a0b8cb3b001505be569800a82db286c005416b91ea001a0b4c8f1000d059e476800682cb23ac003416391d2001a0aac8e7000d054e472800682a322d4001414b9166000a096c8b1000504ae456800282531ccc00341258e62001a090c72d000d04763958006821b1c94003410b8e46001a084c6e10005041e36e8002820b190400341038c76001a07fc635000d03ee319800681f317fc00140f78bf2000a07ac5f5000d03ce2f6800681df17a400340ed8bce001a075c5ad0005039e2d5800281a716a400140d18b46000a067c5a1000503362cf80028197167400140c9800e166c00240c7800e166400240c5800e165400240c3800e164c00240c1800e164400240bf8006163400040bd8006162c00040bb8006162400040b98006161c00040af8006161400040a78012160c00540a58012160400540a3801215fc00540a1801215f4005409f8aee002204cc55b0011025e28e800881271104004409185fa0012047c2fb0009023617c800481170bd4002408985e60012043c2f100090216177800481070bb400240818566000203fc2b1000101f6157800080f70aa40044079854a002203bc1ab000901d60d4800480e7068c002407183420012037c19f000901b60cd800480d705cc000406982de0002033c169000101960688004809f033c002404781960012020c0c9000900ee063800480730314002403781860012018c0c1000900be05f8004805b0214002402b81060012014c07f0009009e03c8004804b01dc002402380ea0012010c0730009007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080150005003e00080130005003600080110005) (ReplayFast.packedGroup 6 0xbb45bf450b8f1e2dda284c79516ed12962528b848a03206c5bd44ff902e2dea279c7f116f1139e3f78b7889cb20645bd44e38f262dda270c76d16e9137e00088b889b706b456d44d194922e0a0dac1b51681133e5378b84899b29dc5c244c3928e2dfa089c11316e1130642c8b7c897b21545be44af93522e02256c9a517010ad600082b4895702dc5b786288953269c5c044a783562892251c95116fd12864a48b7e893f252c5bf4175834a05d21cfc39f17010e961d28b8087470e8c5c04117822e2dc2087c10f16e104460888b70822b04545b84033834200ca103c20716ed12762538b84893712bc5c24497895a2e1224ac4ab170907b60f68b7483cf079c5ba41e983d22dd20f5c1eb16e9124e2738b8689230694371425f84be2dea156c0070559123e5258b82891b1d8c5ba448b8ed62dd2244c76516e9121e5278b82890b072c5a7433b86762dfa198c33116fd120e5778b8889032bcc5c4447f95d62e2223ec85b16f911ee3f68b7888f329145c1447795ea2e2223acaf1171111ae5768b8888d3068c300446790ae2df212ac85316f9092e25e84c31725012e02585c516e9036e12a80db1a96350c6a08b71028907f667f80e31a01036e1258b711a2e346c0fe8cff01b63402232cb7d10aa30ac42c41e583ca2dd2188c31106320662231cb89164e1f5c1cc4461970a152c5c2818d0271117e07480e50331113e14d8059025d11366e687a11b9d0b1e1638b828897114c0cc4447970e2fac273440d881a3292177c2ef1fe911161778ff28497092c69b41c5838a3342160c2c119c1110e0db81bd040511065bd80b50536097221fcb81119627dc4d1443d96f2183c21c443b8f1a2dda21ccb79104a1fc221acb81082a10b646589aa86873bcc1a18ef4884f38944148e26884b3cd44ea8f3688472ddc2e88abb06dd107e3d78233033e1076002819c8837398c0ee8e6087af38cc71a8e251c4e38645ee8e1087a73bcc4ad8ef4879f27845ca439590262dea19bc88b10a50b1643388548547143c5bf8ac30a122e1214cc2e3095d093615483d7033d08261048b76848f2bfc57c8b9484332e0c16284b7090507760ee82a3111e2dda0eecb7d053107365bb871306dd064e19b8b7e832312a45c241398a260e52091c1a10b5d047e5bd870b1046205a08dc133176e04e2078c3d3079e2e4a065cef306a63bd2005c1cd0836048c0c881f91aee064c12682470016032c0ee82191aa635046aa8cff1a2e046c67f8d41199a03c45b8411b99aa33b408f8cff1a82337408d411f99f6339c67c8d0f1a46047c69c4247848e342468b8d1e849b345c1268d231a76002c6aa441b837e36820e6cdb71b6a106c6d181cd1b49106e0fc8d7304c609b412bc1bf1b3d07e612b841b049634ec0fc824d1a49106e6a8824b1a6a34b46a78d4317923502125c1f91a3e345a0fec1d51a0907e60ea82471a150756125841b083a07e40fe840d03a910760e28cd288370b04671440d9942018465144079cde001c73844059d5a001475743fd9d760ff475d83171d790ff65bf88fd1d790fee7b284371ec50e5e1cb8b831f922aac7e343979f8e0dc47e442ef85de3fc41c78fee85df2e0c1778ff1072e3fba177c2ef17110fe680781cb2021093e80b8009203109361238d0f049e0b040ee8cea848f09341fc81c5048d0fe61608ce6838b33345bc8ccf013a2dc20dfcd95037e36540e28b7d0e86365a0dfcb751b2e06fc5c341f19d4207c45c282e71d3d097612e8b7a87e72de458183f18dee1fb21f7cb7b0e26221440d42c199ba02dc66f42059dda3bfc7808ef31dea3b9c5f68edc84032dec3898885058101b65bb820100da08121f6c1a703390fae16e831105690fa646489aa87af231449843bf93e627b45ca43bd904a208c15443bb8fe62de21dccfab099a3eb21d8c721143223821d7cfab09823eb21d6cb770f1e043407a819e874f26845c0410d96ee0dbc086878e87432ddc44a870d06dd0e767128e27107e2de21cdcf351e6e0cb44f48b8083c708cc0f1439997122bac6238af284070dd410143978a660e3c5c140878782021c1e3439585c612921c9cb7f086606ee02d8330823b06ec3a18b7c82172ddc085811d0f190e3e58a8b78808b0a5c0228110871b2c045138af480c7219c4368b7116ea0124088406180c601845bb438b896e12e40ce438989d613d45c9438792da25dc0cf438593462e021c0ca4717050dfe7d58a851f590df64f289eb033d0dc62798b8686df1e2c5bb436d970a0b6c25b836b895e2f44254436796f60614137825e80c7018c2eb8b7e86c70b6c1f083c284eb389413a8e26810b2ddc5bf82fd0a1a0bd41988201010a01b40ce4035806a2dc21b0cff70a9e3fe2177cfef1fe20bbc5848b8086b314141ac435f96fa221c3eb8858866b0cd45bf435b9ba637a21acc2e306790d5e4d58b8086831c3440942d3963a0b4a19fc4d317250ce639f83338dda1b8a197cfdb035a3f72196cf3507ae3cda195cfab1f5a2a44549819e86530a6c09c4327833e23144d54323963a2c8c1684321976a04ca18dcf111e410c2e7b781ab1ee10bee7fd82fa860f232c5c14305852a04ca17fc81d16f50bf65bf850d06690ba6174900485f70ba480142f785ee2e02165c2cb119e2e0a17cc7c70dc50bde1d08be107450bd65bb850d055d0bc60d682f085e7)) (q (ReplayFast.packedGroup 6 0x2de20e2c27f009607122fbced11dcd17d66e687b51b9d17ce7d58a9f1f5917c66e682171b9d17be79a83e71e6d17b65ba819d0a72010c2d245eb8a960b8c1e08bf3079904a65bb8709099a04a427145e9970a06445f284968bcf3e347cf45e5816e0e522e9cb77039a1c4c2e945e39b9a1ebc6e745e19bf6380a2efc42f026e021c14b437d9e6a0df479b410386ae040c1c244df917a137a2eecb7f093e30fc14845db9b9a1e9c6e745d99d160b2c74645d79eae10647ac45bb9d16233474644b5896a16ea2eac8cb14a1174e07684e28b8720842e145c9980a24ba0b0c09d021d056e6a18d4102b605840ce45c78922066a2e2c295025d170e4138b9481eb3cb479f40ef81ea03bc28445c19e7e3d3a2c7c05d0b1d03ce24480f3091516fe7c88fa31f6516ee2598b928b73380c70c448d8f7212322dac92b187224b2193c60b08d10a9e5bd870710461402152cb81054e0a943078326895f0a940cf88c5095d16ce5bd854b031a11021c7cb17071e2e022d7cb81162610fa2d6c0dd01be06622d5c6f5153e11e22d4c2e713960f022d3c8670e76217a2d2cb7503ce2f2c0f645a38e9206e412a45a184aa30a4260459f96ee2b040e6459d8e8e1d140cd43ad836e06620a9c4c3093e054c1d6459b8e821cfc0cd41238b6e048a2ccc3bd0552165e37a84e68b2b28a4515819a85ff0bfc61284e48b2710d422484571706112e581846a853b1144225428985120a745c945919702162c29c809b05ed163e01e80df036200ca2c6c17b03d5162e10782130561061e1408287098105d60c381748a73083c109819c86d70dac5c2438f871e14e45c1403f807e071c01945898ca211a220cc41913ee2e022c3ca2f1462066a2c2cf3f1e820cb47948f131e31160e5be873b10ce11f229dcb85096a14ec24d430389de0c0c249418b970a152c0c584a48b033c5c795457f9e2e3c9a2becef71e1515ee0f88ee28af33b3477144079d9a3ba21fec40707f914867158e408a3f38ac723451d9bfe385228dcdff1c3509961328de8837f06fc6e2441b9b523712202c1bf1b7d09c66d48dbe84b7091420d8ef8848b07c42028ee483e307c4122825b04e23a4a0f8c1f11d9d091628d82450a42396228dc40d0a3e390a206c3f90a3a38b21fcc2c50a36385a162c2c5081a3802162c26507f237aa132c25904ca375212cc1bf04b237020dfc251037e36aa0e1c1c316fa06cc0e482c516e9011600c801716e203640224577886e284a20fc7a70456107a2bacb7d0e8e222c329885285f31d1451581a50e1e1bbc17c4339834a28c43ee8338839721dc0e589f3155e2c445a745739432285a1cbcb3514710cbe5a58a1485df2d2c316421b96922ad20eac1d51a62086c1cb8d4884a30754128832f1a650b0616082ee87f70fec177456d9f523ee22b5cfa71f7115867d48fb68abf3e9c7db455d9f0a3e5a2adcf851f2915667a982788aaf3ccc7a245559e623d122a9cf331e8515467988f428a8f3c4479145379dde3c0a299cef11e0514c67788f048a5f09a476c41d39c9a074a296ce4f03a514a67118e368a4f388471b45259c4638e2136cdf51c15002e0058de084c7002c6ef41d584c6075468342639a063472127d007049d095e803900a81b7036c6e4424181b6371a005c0db0016372a0fcc2411b59036e292825704da098c06d81f91ae914961208db28a4709046d7424fa012093a174cffd05d10bbe7f582ee888b3f9c22242c19f8a0b021fdcfc3058109ee7df827a84f33d8413c42779ebe09da185cf5d06160fec7b4430b86163dd220dcee1080b07c476542699d3609a2133ce9704cd098674a826087fb3a4412d41f184e20ff42028e8f03e23a8a202c4051d610ff61fe8ebe83a7397c0e942539cba094a124ce5b0491101e72b824484e3148413884071caa106c7324407880e39ca290ce3f0a3f38a428ece130a3737f4206cde707f33744132cdbd04b306fc6d342519a8e086a0dfc397037e099412c8d691a8a09420dfc1bf1b310e5e697832f9a0634620e2cc93038909fe64881c4849f09fc12783f92029093e127901c84ff09fc19783f920250cbe127901a85830b047ec83971f9d0b061978fe284f709ec7eb83971f9909ee1978fe084f309e41fd8f6c84f30c2c7bc427784ee0fec7b5427786163dda134c26904ee07c47554277880a3ae2134c3fd1d8d099e133826903e23aa2134c4051d6d099e1fe8ec484c3098413381f11d4d099e2028eb484c30ff4761425b84b609840f88ea484c31014759425b87fa3b020e9c1d304b6106c736425b880e39ea129c27b04a6106c7354253880e39e2124c2790492106c7344249880e39da122c277048a106c7334245880e39d2120c24104d2036c6b78260848306fc6ce421b8436099c12d82531ad5086e0df8d9a838b092416081c5048a086c120840c88bb1bec5bc445580962dc221ac45d170a11545168b8287633f441518fd2847f28c437787cf092108f60c78a6d05ce08f41d8823e879f3cd479b839b079d0fae2078b81160210d21f4cb8113ba0fa2000c00107d50cce0d28332812b068c0598094871b0e345c445198356277c51242b9964a2e145948b2b05722dea28bcb89160628bc57642a1834a0a821e4c3c717ce0f2228ac3cb176e0f12288cb790fea30443f9450f913600245638a0f16ad0c86190813685db) (q (ReplayFast.packedGroup 6 0xcfa336c4d70cd912a62548b808b4316845be46178f8e1bac39f84908c0b1f2430b86050b1118d631a8dce88370ff420d40a9815204d235fcb0708e91af659484748d77116422d81988d731f2c23546b796022e2235ac58709051ace7a782768d6317441b746ad8e1a1ab2357c97b17111ab6377849082c7058c0cf405b80b604da071c0e316e11aae09a8bab026d1aa6291855a8c230b8c5c241b181ae06c430846a786fe2e12352c25904ca0d6c2f88db88cc33cec185c6611e960c2a351ca971f590c1602f83048d431f543e9819a82b7007400d815b16e1190e5c18f871f1a3e942b683b105d2189c17d84450c8609ea2e0cf2d0b8209da34dcef30d363bd21a6cef51de60d3434fc3d316fd1a767798bed1de90d461a6835117251a6e4ad835116fd1a66219805f026d1a5e5be873b0d2b221423e463b970e13dc249863f0e922dda272c4e5184213fa1c7c38f16f1045608a8b70862f0c5c47e8b7e82b312d40ac815f07150236046819c8b7f2dec707842709bb386471743d7970a141c24a8be70d05048e5b88d17024509d62978e490a6e094c18d82670aa23b542918eeb0ab63bfc2af8f0f07623c741748f2d0c4e3cfc17d8f4f088a09dc13d865f0b7d0816102863a84d709d41358b92811312940448496849705040a1824b052d059671a83d71c1e3862077c92b02ca03bc0cf438d964a0e3219fc4c717250b9e7d58fad07720cfa157ce2505ce389a118c4dd09b20aba116c22d04622e4a0a5c14b0df22dd2336c4bb09aa2e140ce8a910cd91a4e79f8fb31e9e3e8c13b868f8cbe3e42345c2e30a290e9605a83a48d1321ac55284848d0f14341814685970a141c2524683970a141c24b44c989922a145c2445d825e2ef409843c59706117423c43a5878e2f8c1e2439f97020e945d8839e8d03022c1a5819c84ff2e0434082c904fe2e0a340cb81082e0e9233cc0bb015e19e45be42fd80be0bf219ac0b5078d0bd65bf8b7700ae143419a802d05e919f602a8320813b02745b8467b8b56000c0ce467990ce19de2cd84bc8ccf199c5bb467580060f840ce467380aa04da338cb0708f519be05b80b5040119b6001819e840f2ddc1038bab041119ae08e84928cd3024c04b8b928c972df40ee829b0c961682332c66516f90fce1f98b788ccf014c14d81ce8ccb22142c1466396ea052c0f4462f90ce21b40f343f38f960fca0bec133006204ba0a5c17d08ba2e0a07cc2330046021c0ce40e781ce052c07c45dd96fe0f4c77d45438a86153c24042378c5e08dc5bd4233827a02ac09a403b821e00ec088422b9b9a373c11582330339079621980b5078101c60f2807103cd175e0c787130321169e0a0814317250246048819c85af222c2d3425197122c9c16b412384a2051203dc6530e821734091407980f601e415741a98352067a2accbeb059907e65bf8abb12ae17720e8c1d11b762ddc5ba8da50be207e46e18dd68a47175c2ac430b8bae0c2a1fec1d10a4507c62dd83fc838b07442dd81c503e23ba2130c5bb04c110360e881c5081a391a133c5bb04cd14be2dd852e8483074412045d983a207e20dfc1c503a206fa06dc1d101b509160e885bb038a09122bdc1c503a216ec2bd43f983a207141fc425b838a07442dd825b1e1510160e281d108090fee0e281d1081a3902132c1d1038a099212cc1d1038a0962128c1d1038a09420eac1d1038a0752162c1d1038a0b1470d426d801609b21d8c3b107f50b061d882c084f70ec413d455d8bb215722adc5d90ab509de2eb827684f3175c7aa82788cc317647c0465f8bb23e0a165c8cd05962e0232ec19904060b841e04337866e2df232dc3d71bf2380a173c83d1072067a0ebc2e703ad045608a8ba70225137e46b84de895312b461c84a88cab25fc4c0819a8c9f036409a43e387b60f8c5c9409d813a2de2326cb890fae2ca423f464b8fae2dea17bcb81081e0bda0fec1fd16e119265bd854b031a097a323cb7d0fae2df41af88871852214a322cb7711161422131c58704c6066a321cfb31f6a0dfc7cd8f9e8c8307140e8825906b609942268dba8c7f2e1c27b81b3092518f60c6820885cb2df4233847d0ca60b9231dcedf16fe3bfc7808639868618de7738ec91da10b3620782cc8c6b37342f887b716e917fe1d88fa50bfe15b4160827b0c670ba422282fb0c4d18c647c88fb033518be3e28b788c5b2a142658b848c4b219c5bc426397062c04461838080170744131862d1b7218a4312800a8c5b090400546298be2368a2eccb871ef610d47be41d19aca17646b28d670c5207445bc462982fa2dd22eccb8308ba359a1d8c3b1170d07160e28b708b7716ec2ec8b808baf175c5b84627a01a093a312c1f901b512be2578b808c4700c401781128c3b11346d2461b970a0b8c30ac505094901460288035006504e609c8b848b572a7c54e819e8b1b083c2c644cd8b562e0a1e8c2db07a214520a2cd43028a35020b1c1630999184e02d8611807a00ca306cb290a9a0f2a2cbcb791046165a304caab06e22e0a0b2c92b02ca24a2090c47b024213ca303c2df0569133e1c582c282c7058c2674603894a125c16d8075033917262e489308c030a8c24f4349869206722ffcfb31f6a0bcc7cc8f9e844737341118dce8bfb2e140c184b9058517ee2268dbb04e117e67948f3a83ab345c0ea427f9606) (ReplayFast.packedGroup 6 0x3cd479b85ef13d606a23d9c51d0a411eb61858ed11e763b9c79487a99df61dac78c476d96021db23d3c5d302511e866e68dcf0456069c3ab47639c0a383c2df8e190ec51e7e7c6879d9e5219823cdce4504911e661ad8e051c3102461e5871f01211e5679685570b0a1aa43c9c6b30abe1a3c7d187919f660ad613d863282c70b7415a41298252058a072c0e5016204ba3c7c4d509ae0672081c8cb1602040a3b2cfab0eca3eb22ebc1d70bad035e14181e680b302ac355403f80b2035c01f478d851a04ca3c5c0b508b91e26369857a8f0f066c2bec621061915ee4458337185e119a122c57b048a15f43c1c3431d910a9660882a48eff15e42be424d882a09323bec9d309511ae65c48b070d710fc65bc8b1307e105e671281791c4d1dee5be87d70d2d1dde46583a68edf36e45bb84050edd1dd60bc819c8ee717bc0ce87719e6a0f8479b476f86b618740fe46759e6a3cdc2f7867506f91db646583848eaf1e9c3d7819e8db7389471746a5834e067a026cb0716f100d601a804c8c8715ec2be46279e6a0f7479b43a196ee17441d044a396fe0a4460484a2888b25840cf42fb888a0bea1b0c3610c4d09d636d836104e907f63ab81fd0d4919061b086428bff0d842ff45bb8eae07f4320457d8db615f20e2c75703fa16ec0e2440d83fa1d5c20645478db6151a18dc6db063506fe0fe81be8af707f43ab857a87f307f43ab83f8880b07f420243fb83fa1d5c1fd426583fa1d5c13241d583fa07521adc75706b50b163ab81fd058909b63ab826c80171d5c0058df51c190ba61b082e885f70d8417d476b8db63c323b4c7571be11d9e3ab8dec84b71b6c787404d809a00ca0a3c28b028e02a2122c7570db607f4122857d0eb2096a319c361058218ca3b2c62d034e16aa003c00717251d8e7188dfb0a390086010833c8dcb152c37240138dde004a3b0c75703fa10141ad862904c9147e28f82488ebb063c1b7475b97122c0c35c447f88ea313423f47599dba1a7476f436186c21d645c28ff716623fe21b0c36116f51d667fb854d1ff10e1e70f816485fb0aa41c38b7f0a0a0c4c171842b067509ce17e8b7e82f320a41398b7a82eb05e40ba47579bc608dc6f2465b96f6384470e865a8e533cec394475588221cda3a9c68f1f450eb60de83ac8a4314840f8474d8b9e0a423a5c56f16f91d0e712826f1c4d13761398df91c4e380c26e473d97d6100a39cc17b03d11cde218873581b2100a12cc1fd1a5a051412c44418a8a1102091c1fd02451b567028e190df908de11b86d516f91cce3258eea8e63066405983c08e5f1f1c3e4819a84bb02ac12e41a987c227940d4472d8096012449741e585c6152c0f2472b849238bc722425d87ce0f22034c06904b91ca61858f8c87a30ac41e883c7087302ac0ce412188720482124c5bb049107c62dd81f084a716ec129452d8b7614b20e9c5bb03a509162dd82448af716ec2bd425b8b76096a393c2e305d906a60d4819c88d3027423487d116f1180628286008e4b1c3411f42758b7638242928e1d03a6178413a4723970e1124390c4f109251c460c684b08d0b1c440c7870d0d0a2dda38fc3cb00720f0238ec5410a9a120238dcb89160e25ec24147198c6216d2102ceed0409189e78c8f2f0aae1aa42af83b105d2189c17d844504f63ecc7d1868f0d663cfc2c28717884a3c922f0ce3302ca109c2f0471596f20ef4288470b80be046a384c5ef06fa000c1c5470597121f5c5a28b2308e90936154824d0b7a16d2316c4c90c5a067221ac435170d1c066e687b91b9d1bfe77989671de91bf67188df90a3919ee316867a86933eac7d68a930cd9032e7798ef501960d22284c50909c60184151833089c31384602848a8297052c5bc44af818a031c257447b96f2182c3e8847a8cf7132433d46fb970a185428286f980de126a379c28708f5185630a8b84866728c419946e5970a0634342419396fe0cec5d681928dc72184440847c8dc33bcc1c38ef48a272dfc289805f06611246388849088ff0dec23f46df816a10bc1e045bb9ca60a1c72840db8b76036c36e8dc281b7036c6ed46dd9b9a373c6dd8bdb1b711b6e784837b1e0d19b67d5866d1f591b662c385c68daf2e0c37b88cb08f2312c1c04613837a184a36ac7cd16f11b4e328865303351b465bf805f08620cc2367c21504222e4a366c42f004504e65c281390a260b8c5fb849c8d97369420d8b751bae37642f88db904e11b267cc8a6b1f350486090819e8d8f0c2c362cf3b1e7a1094792857e8d8726641c0465f910e0952294c56f170d149629485251c4a389c70e8e1117ba383a009cb8316060e02006c00d0026080c16e842b078111de5c4846b186a11da070c0e10b33038c25e455d9de625d477a455b8b322de2291c5230ab909e613c855c84c309e42ad424984920982120c2411bb516ee06d8ddc8abb197c2ae42698cbe3e4a133c2670b7609a476d468784ce3b5a325c2671da909de7a882768c070cb45c0837d0f5a1ea41e742878c060a1c5b8460396ea21e45bc42f58c062e12042c2f50109098e1318b82825304a45c2438f8d0e2e1a13fc38f04fd0a5614a864a8d832e243e585168b1b16345ba461381ae184a26fc8f909bd16a62158301080516262a685a8861b1f24305858886070c0c5c3403f861a00fa0d8c05903610cfe7d58fad075e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c3598f3f1e5a1da4789838307221cda1c6cb89160225ec1c68b850d7a1c845bd46bd97121f5c35e4683970a0634341421d843a06723c3c9f30f0d1afe5c487cb0d7d181e76882051dda1da42988f2d04b6155c303485d83661c8a296c31b040a3b9c296438d971225ec1c6478796862bf4242418383060a5a097c44f025d1c8614d82ba852706cc39041b5836a2e520e3c2930f0d07060e381c090b71824249485980de01d41034781831e1e040e748578bf621563148730909b017c14d884c90a721fc23e484f9f7609ea3c7c1830d051a8e3518faa8d431a8432f45fb88361cc42fd87668a5b1f34296406d80da1e3a045c78f0107020c045833c8bd32e140c184b90bd12136219878a838307040cc484b80be10c4368895b067921263e588670b311f466fc8e030fa22de226fca3309bd211e23a8c4f08d502a609e80a8908b2dfc7d687ef065612044ac8a5f094520fe06c829b016a10bc07c4599897a306423e427d84fa16623f7c7ef16fd1e7e7a3842f01b215642018f1308221da47648f2d1da23cfc773879e90772e24513846290732e24283850d170a2dfc2318a350c6120de2b88b868fdf3eb41958a5512b2128a381c64b0fdd1ba638186e90db120d6024841102210bfe05b82ff16f5108620484210e790a8e1518b8690672dc468b82589063005c417c015003217b2416ceff04b520ae789857e905314842138b78904f183c27346638b4a198c3794823919624a2187ca411251058e187816290432dfc76e83d30efd001e79b83e5000d1ab64c086550b0e1ab240ec4110b5114b67c387691e5a1554354852c8b7f1e6c70185be86872dfc76f83430fd9206e217855890330d8c0ce481786ca103c40ac42f01b21cf21eece0f07ba2dea409c58708ed095e5a1886b08f9093e12b824e826f02ac09b43ed87da2dd228fc7af08750fb679a8f370bde1dc43f382830b1a17b2192c4f70649092628f83ed04910c960248324901b075c46d86de8efb027421f43e18c1e1df2116c3e1045909de79d827690172a8453e848690131a1c77546db8db62dda402c125033d171e2ce85c68b2b2ddc38985d309c61e8c0cf43818336165437783808fa3146c20646db8b3a066c2e788850399035606a87d089bb137436d47a58b7e1e6a3d1c7a30f4a2e523ffc1d504e11fbe77587b39dfe1da2087c0490822043a1eecb791bf2109c3d9422d87ce0f7411646c78b021b1a0f3c28300e21efc0f347d1816204da3cac7a10f291f3e7978f3e8ed7014c1c546fd9b9a08bc6e744dd9c222dec3f784dd0df91d5e3e78dcc8a8f3eac33d8fac8a5f37343ab8dce8a5b3c643b542b584d219047d182f31f6615b415a42678a5a099a0e9c1d304cd0ba60e9852e84af0ba412b425b84b6151a3d0c25b1e3d1da612d8f1c848309043b440db81b61da2129ce4b04a51d9e6ec87668a9f15345c28b310a9e2dea13ac00b04e9142610f8508847308e45bd465f8cbe2df20d7c1af16f91e263c48b7c895f12bc5be47938ffe2e023b6c76d170115ee2bd8b7c8207040c5c046e58dca2e1223fc47f17110c1e27b860909e20c1c17543d587aa152c1b2842b015a0b8c1e642c3886a28da0f8c2c3170901ee47d807a83d707ac0f845af881e16ba3c6c5a70f1a2e4a327c5a70c9d19f609f867c8f1f0a5c09943fb87f607c23b5cf3f1e521f4236ac78f1f55181e3548f3f0f2512be44287bd04a9103630386d48493103412442a5854a12ba1adc35b0a351b2e28e87a106b507ae6fc83fa800f189c00383ce83d307ac5d381e883a307443b3465d885617aa2a0c6cb0ecd110677e876a80c72dc402480630881113e0ee847c88830444140847c84770a5c35542398a820ddc36f82e1085e02d422082390476117c227865c8c0f0fb4717432588220c921e5c54b05c610ac303830f0be5023604683ca88170d94205840290070b6c28a44dd86b6001426e822a845b08b40ce47ff8c1e27ac25441af8f7a197a0bac1af02e9197e369865e8f8b2de45ba8fab1f5a0ee454984d309aa135c2d387c50d560a1c5d380ab0cda14e441286630a21187e30f830c8ff723144a9892e85df0bbc25547f9960e2e221f6c4271c210cae7d58fad0656135c26a83ec8feb16940f6814b07011dd67128e2704de1dd239ac42f0e690cd6217833488bb02d414d845c8fdf384471786fd0fde0aba3c8cfa30bfe15b47c68f8906fe1e423f9c6b30d1e17fa06bc21101ad1fc61348fa28e530d8478c85851f563eb479486b309ae2a4c34786750e5217fa37fc7a107f111167798ef50dfe11123f7c5e306b51a766d28b7516ee36ec2f887c08bbb1dac34e85dc8fdb3b9c3e6479f9df61acc3b5868f1e321e7c2ff47eb81c609f412a47b9885e1ee23f4cf351e6e1f9e1ee83e517251f861b280f1079105760ae81588fb7392412947d59f5618b47d6408d8e3e00b6016808c8e63375c3b345f384061cc2265cf871e4a3cb42ab86a917063c642c28f290d663e1c1b0868f1f563eb42f98641099619d433047d381560f9c1e147d18d663cec347830b0c81181e17182030c0e1cc23e7c41f1b9d1f3677d876a8f932e2458387d108d51f1e14d82248f8b17b414b80588f8309c41ad47bf9e6a3cdc3b983e507ba08b23dcc0b107811e3e3c78fac8f6f0d6c70247b586b614722aecef31dea15744b88b948353) (ReplayFast.packedGroup 6 0x162106ce1107f507a60f48b74836b34b40a2840482fb3b244104163906e18ca099c41516e101de6e68dcf04562dd42268b7704460872037c07700de097a097cb270a9e2dec05a808682572dd4158858b0e71047e5938619103d03965bc8b0309cd027e12381b481170e2c25a8053051a05340994085885e1cf2036cf9b056a2e12002c313000900d60458b8280672aa44114005906e00142b38b8916f200cc21a86b90256027a019c56717122de43e58867106e00cc03f820d0ace2e245bc8837006601fc215803506f6058c4c0897f0b361f2c43380050a1a038c201856f109211f40ee805f01ca08940be812f03822dec05b806d08c62c9c332811f146a13fc1c78493010a039c5b888250c120932019c033170a159c5c48b790f96219c00288370a1a2dc41188b790066159c5c4883704c6219c1a9426388c22dea118c05f052a10cc10686bf0a9a17a406c8b8502fa04cc09f829707160b6424d420d92fe15bc4c08676825725fc2b789810103166c424403396e200cc2308b7a8067038c5c2856717122de43e58867000a20dc286808101c62e142b38b8916f22c1c4338005106e14343288c19006625fc2b7859b05c900ce35c86bf0d7a153429485e902720b8c42481890936047439f859b0256015c42d830305c610ac0f9833d12b618c42da893108aa27dc01982628103083402f84310d7e15342f4836d05c60a5c19e853b010208c433540578856015c02e82030121098e101840283bf2e2458081de813f114404f42318862017c27484ed0aca1e342d38345069610e4355420d970a10c402f80050a1a0d3c2b1856508120b8c38c853b067a0d1c3c641df8b0e11aa0cfc2ab092104be2e2812e8103017c182844f026501b60ee8780800b20dc5c18b7910ce1bdc589856717120fcc23d8231086a28bc2cd8b8315522e0c5bc856717121f2c5b8886707e6183c58986f708f6098c02f88370a1a08345138587170a09f41c881dd03be03cc244848b0102067c0668779000a10c40e1806c872314a423e423197121f2c5c18b130dee2aa4106c6c308d5077e0ee81b30926077c118820d110a06345bd426397062de458986f710ce20dc1c8847b04c60edc3a0873f0b36195436043b796f220dc1c8856f1091098e5bc886717062c4c37b839108f60edc3a0873f1552098a1dbcb79072220dc2b488488723159c5c4438d944e2e121c1c4110b5a16a21a9c52906bd0d3e1bd873686670dd40b1431f86361542139c53d0b4d08160d9853904190496309819881ab21c43c340978c160fc2045cb13011502065bc86f10916049428840358626025c02f8035010210d42b38b8916f2219c3e58837013e1ae41cc8b83130225fc37b859b0ade09f4288847d0f8e1ff45bd40ab97062aa437b82c6813f017c21a844908a62e1422f84630f8e2dea04bc56717122de43e58867006a10d441b86b9130225fc2cd856f0b31022e5c18aa90dad020e215805f016a0a6c22f813a80ff2e243e58b07108d00d601a807f109a2dc203fc567171201fc3e58b7880ff159c41b803508c22e2403f87410e7e19544238b0716f101fe2b38837171214a44248b78806b159c5c4883716f600d43eb87410e7e195403f8847160e2de203fc50d006a19ac2b38b8916f61f5c5c282e30106022c2fe846d07ae126c0c7854f16e2036403f408b8a1a00d43358b8505c610ac041805f067a0c7c76485291c7634b40ea873b1b760ff46e1885716f6383c06d8e091c3a17843ed864b0016149417480971f36159404f87410ace2e2439f86551f7604743eb88371fca2e0c7c38b01071a11d4792854f09361bec5b88d1701b20514125808b0ec21a6414682950ec602ac3f48681067e0e42041cb8505c600d4294850d0cd61d042b38b890e7e19545bd88370c8e194403e8b8308da126c2a786bf16f101f65c48b01102500d61028b7b0ace20dc03e803517121f5c4238b0716f101fe219805f01060a5c045869903ba179201ac05f0a1a10cc0418567106e09cc5c18b8505c6143429d85fd16e2017c2868433170a0b8c19e8083052e03641a780d50d3201fc05583b70382067430d80350312080a139c05f0a1a10cc5c282e3067a2e243eb8b0108ea14a42a786fb16e210cc14b80d90d321c2c16680ab03ba067423e8029050e04443be8116840b159c5c488370a5221245bc407d8d0a34b40ea850d16f60ccc2b38b89106e1f5c215805f01061c641498da30bf6383c1fe80db1c1238742f0800b0a4a14a471d87db04ce3eec4c08463055628d441d8f8912f63c941bd8fe505962dc468b80d9028a1cdc3aa82cd0b7610547648f130ec616dc325879b1da2081477687690a623cb418d85570e423e642e4807d04e6017c21581c101ca077423e886716f109ce42d849305d6249c23682731f560d4c4bb81a9070517262e486d08e43017c215850d05c607cc2e4c84b0c62172238cc05f08560dec2868b850bfa0b8c29d833d16e20d3e02f842b01b20a5c2b2856308421a643c680ab069e0672342c567171220dc2b7884916f10cce2b38b8906f6260462387d7106e14345c1883b170a0b8c19986550d0a1d545b846858da22aa42db884b0e310cce1998a310e3a1a12376cb8315521bb451882c68723214471d879b1da2081477683830a62096c2a843839e8e1aa42af83b1049e0bec13d8fb31f46)) (q (ReplayFast.packedGroup 6 0x19321a3c58717110d163e58b0309050ce604e83f2860f30d440383ba83e72dfc21581f282ab05540b484a0812f025c5bc43058e6211342a041b983721d245be43039b722ddc5ba8da3089a1f02178c6f90949050e0a1842902690aee15d8209004a0bd2175cb8505c61bea172c7dd05410b865be87cb0b050b660b2879a858b2e140ce838b0f1d0ad679e830a856319c45bc422d87ca08b2092c311024904de09e8136852b18bc0d985a316ed0a36286829284f71f2c0cd85870dde171a13ac609092509665be886110fe1302129c723170508ae283863e84432de4589847b0b0d07de0278031078d03961fe8b771b76370c42b40b19c06196c70f85e080f301842e881f280af152c1e6404b88560b8c38f4043906e25ec1bd8c470fae2e1c5f58221170a141c0728edf1dba10ac171800516ea21740d98b8316e202c431f84470086232c304897b05c610ac283837b1302311c3eb871f0e3a161c47d81f68087010c00c801f0096232c304842b06f626042c388fb03ed012e38e825280872e1c1108b850a0e039476e800516ea2fac058863f0ade25ec42e8b83119606cc223860916e20b8c2158edf0aca158c41b837b188e1f5c29c80430c122dd41bd897f1302311c3eb859d110a036423e82550e7a0a1c0998307009603342c387f4808708ac112871d090e18341b5861b0df6131c316818900ae010c19e80790cd1094e048836a8457232c304842b06f626042c388fb03ef036439e8133109624c2058cb8701ca3b740028b7517d62dc42c78221170a25ec171842b106e0dec62387d7086a116c22c871d03320f0405840e581ca2dc20b2c12307fa370c3988e05058a10345bc40e5970e08845c28beb04ea0364115897f130203942ce81650d3a048a0b2c97b06f620dc5c38fbb0ace3f941108b851f3607dc2b78e3b04a61e6c1158da50bb2036c5ba85f1130225fc072859d1b76370c3988e091c0a387c0b287db0d0e3bac005852504ce14c412c842e84eb2dfc21582e30a25098e22d84590b59035e06b8b7484b33d1c39e855908223c4c764831b07a63b4477f8ee70ed21f342654253845626044bf80e50b3a2dd42f88da50bb236ec6e187310fa21a74091424d970a0b8422c86e481cb25ec5c3822b1b4a176406d800b16ea17c40fb82211f362e142b78e3b0ace3f947dd88371e8e093411581f7106e1f5c6d285d901b6002c5ba85f10246106c3988e090a4a2e1c5c1897f0ade197c518822512f6260405c86e91c76159c7f28fbb1e8e3c945bc823f0dde1ab440788010d3a383c70287631c3a05943cd82530d0e099c775853101ca0f744cd89930c1e3b4c7898f37088a14b2126cd2d085e09240a281d50ab23b2420d8f1307a61cc4704852505d214dc18d824d1c0a387c0b287db0c963bac77f876909961f347738ed10fa21e6a126cda516ea07f468b42478c120b1a115c1f7170e03645c1837b0492021409988cb15521bb417585b70ca907de5c38221170a141c2b78e3b0ace3f942b28beb0ac620dc4bf898110ba2dd46d1859b03ee21245bc41f792f62e1c1bd80d90842176406d8b850a0e11242fe82f31f363eec7a38f251a5a10bc124808503aa156402c8ec9026617ec789808b07a60f5c0c7818d1c1e07dc4c083391552195431885b7104507de7c482751e6a3cdc3b8877307ca0a5c029878d023613a40fb844684432e1c2b78e3b0ace3f942b28beb0ac63eec41b8f4712f63c941bd897f13021f5c231883b086a0aac51a8b831f1208ac5318a650a0e0a4c5ba8da30b3600142ec865f16fe3b7406d8b711a2e34b4005825901b210bc12481450b7606fc3b384210ab23b247028e091e260f4c3188e1f02ca14943ed82e90c9614dc775831b1dfe1da479685570d52091c068829112b2256c1268f351e6e06a41f280530f1a0884178424d8f3e1f443cd42478cf22de2115cf9916f220dc5c3856710763e245c18463146a2604155856f1c763f945f58fbb1e8e25ec792837b12fe1f5c09183fd01b6002c5b88d170456166c00288490cf21994433827d16fe3b7469680cd01ce36ec23e8085085e05146e1876103ba222443f8133081e104402c88571c0a3c4c76482d51c12387c0b281cb07a614943ed83cf05d2192c29b8eeb06363bfc2a887690d523cb43cf8f3f0f361acc3b1868f016a3e8c366824684930dec06c84110109091e2b686d504633ecc0b1c27b02c508ae41b8b870ade048c213856708c620ec7c48b83086a38ec7f2856517d6158c7dd8b7509e206cc14984fd07da08ac1fe80db0016369420d8b750be21cc47048525036613c47a3897b1e4a0dec3eb8887110a34b46dd869d085e051406c8e05059a021470f8165058a3c4c20887db1c5e3b24133879b0c961f14303422b87fa036c0058da508362dd42f887311c1214942868edd16fe0a8c0d9883b170613c47c4898108c60aac71d8fe51e8e25ec792837b188e1f5c21780d9059a021478984111d920f4c41c82e90a6e0c6c2a886a9045615d4329869d030e38142c6882f1c3e059442287db0c96181c3e8879a84570514217850d1dba17c47c48b831a5a07f47028e1f02ca1f6c3258eeb1dfe1e7c3cd87631c5e0a6c3c582c503fe36ea112c5710ace0e62109cb770412022429c404396ea084c02187f484472e1c2838457088d001e0038f34843b0fe41244059827a) (q (ReplayFast.packedGroup 6 0x17ee5c3841106f620522fac56f170d17265c3856f16f90e565ba8867072907066dd824101ca171c71d81c10bc9138e6dd8b771a5a05143b042299c7636ec1208b7b1c1e08a409181d301ca138a13ecdbb048207442e38e3b03a61f6c13e84be88bb10bc22e45418bea2df43e585410e76048c1fe80db1c76345c41b84530cca13842e483050bd115062fa8e3b1b4a176406d800b1bf2381c29281d30fb602c42a081228beb15bc5c342338a4a08ca2f4c1d30bc21f6a2f2c7db03a508ce11981d289c7138c3ed45e19c12196a2eec1d507f912fe7048e05070d04e60c6813887cb2dec7078427097d0abe0bc83e50e020aba0cfc7bd017a1cfc375819e8b93002c2928df91c0d171e0058e090a49138e7048e1d0bc113866968145037d08a67078b7b0016149c29284271bf6381a113c7bf044e08a43f4438d890e152c1c644158ace2e1a140c28705021052159cb770e8a0aca245c745066d0ace5bb888b091508361fc820c825313845ba411396e2106408940ed96ee2b045bb82b30e1e138c07681288b8b0a8c560858f16ed0836414820c842f052c0d982170ebe13c40f445bb8ace2e1a2d6c5810d8916a65bb8ac10db50ca602983288b4f10340cd45a18ace20dc03f428f83ba0a3c2d045a396261dda2ccc42b0ab1163e27881b3088d125678a8b810b0212522c6cb7f07a63b74764864b1dd63bfc12d8f251da23b9c3e688370f2913267d58fad153a13246e68dcf07ca123c3b28b750f5e162e2f88b7686870d0c2ee87cc8afb159c5c4426f8a0e09ba2bcc749088d025e397809688831f3422087590af1113e5c18b01089d15b61558b8883232e140c284b9032112265ba80bb015e2aa42db84888ad310bc09a45579e6a278479b454d971225ec35f45499dbe2dfc29685370f06192a11ac23507c508c634782308a7b0a345c1402d9b9a006c016453396ee36e42268528846702c43ed411b896e12e414b842f023608cc3b5430386061472105c20b16ed004e0098b828a6313bc5c3452d8a6214cc3ac8eea84e3048c138452b8a82048a26ec4dd0f3514a66e18730883b10745c1447f8a9e0dec295847e85eb009417a82088a27092c35545118e761d243918b748a0315c42b7825489ff1a0c5c2838f0322063c24b44fd8ba2283c56382ce89db06f439144c58516193a0a8cb7f1416071c46a81510985125e1518505092e2dfa25fce1d1c6512f60138090878f2dfc76e83d30fd900de01b8065078d1276048849c896737346e787ab0f622e521e2c3c51705123e38084ec878b052c1e28c4d091d121e2a785450901082e0c0820f041510762438c1f091d0abe3a1841d055d125e3588b76812f2de4433809680db1acc185827900d9092e12584bf098a169a20fcdcf1b9a38947138179107a107a1cac6f709110d9e0c28496858b000c29042bb9bf2146c13ec1230d39000e0bc8002810302045be426f8892111a118cfa30ac208c20e0cdbb0482039470483870cb63814323869c82672ddc5c2818d0a0e093405681c1057503ee5c284fb09660e3a035c50101f60e52019cb8712f625fc1bd89810dee0b1451385710ace15bc5be87cb10ce166c231827d044a105425e847d16f6153c0ee806b016a10bc042812f026a0f1c099804f033a09bc12f818f0c2e1b6407380cd16e21044019426f84de1442162c97f13021bdc58185710ade2df43e588670b3609f425e808502662dc41248aa9058a28c42c380e709f90b164c0897f16fa166c20a897b085e11f40ee8233170a0dec38e82c7058a2ddc34b8b7b016a03e41b3851089fb16dc0194003884e0abc5bd80030e860672105cb7704122ebc10544ed8bea1a9403b44e589ca2e22274c5870eb50da61b4846a89cf2e244bf81de89cb161c5818438858b2e1422485070bfa0db41628297063b014c08d41b1863a06c20f7c92b187624ba0bdc20f02f607ba26fcb7f08660b8c28944cf83ae1c9a250cb850892133a24ac32d1e7512265ba859b091112462a585f289172ddc2e88ac10565120e2108b7088db2ddc283863c88cf2dd40bd820f03d107ce5c486550d71062e5c282e3031505660ac81f28607048c18141fd8b7607f45ba42418482373406d85d91b4a368c5ec8dce88bf2e142a68b3286e32e0c1b88ab28703038c32b421d843a2de2132c381170505961328164833f02e40cf42d984ca0b6219cc6250671091e2788246825f2c94097422b84562e1a146c28d170d02161bd808488ab141c42e429385262e1a229c84916f9114641a8b70821f043c5b8444f90162e0a192c30906490f861f08b8084af095c5be444585462b2a21ccb8909023124235442989ca2dea1b5c36b16f90b963a282e481ab2abc06a4315862a163a13ec83704f910562cc8b7c881b25fc26f43fb8632184a1f9c8370fd50fc64be857c860b0c1407243ed8ace2e1a1f2c019002a01da00dc01f003601da1eec54b07850f5e48c8ec887772e142a5836c876f152429f86ce86771b8c5be433185b6061414b40278676009c198406b816a1b32034c06b00d10c0e3b783028723211c5c4438f970a126c5e9849486a70c4c1a9403980ca00e412f415d8f962c0c240415986262dfa0abc15902ba055c1c5409f877a027a0e7c38b170500961048025039d0dae2338c2f04a90d4e2078736869f0d3c5c440e581ca15021a7c6bd189a) (ReplayFast.packedGroup 6 0xaac23142bb8b1e0abc39542b988361e92156cb89144e057214bc5bb1fc9006600c8017052e0364194429f945e28cc5c18b87170a14c404a826e8507105441d42658f9637e4701824316ee36ec2f8873107fa370a121c88b0b06369409140839b722ddc02b8405010508ee20a8398846f1dfc3a1817900f108d676487ac84631ecc31c85f4845f3cb4105c69302c5081670c858e83c73e6c2f083611e5a0cb40f141f79e5a078e2a98f3f0d521acc11840e99f122e0c074858106163d047c687f2839310947928f28837738ec5bb8b750be207443db82bb0b1d06e62dd839083332dd42788466830b13a45c441499b9a373c37e823500ed04e65bf8505037504c61f28dfb0161045e76885a2822310bc11d40fb9da6101a074c5ad0929032e002831516e902ce2258b88815b2dfc560874c8133141c3884095823a07245ba81b916ed01e6065869e80cb2dfc18984de80b7048c2998da480af36e42c540558f6617d4026c7591dcd00ae218867c804702d40114029830a12c2010c56f0afa2e1417184490a72015c1c585050a7603ec0148b8505c61124282853b01f60c4c02d8b71004200ac5be8b850a0a0c4c2a5813916ee14442b8845316f100ae5ba87230506110c2b28483040900a62198055016a0c4c19e802b069604c4145829f040900865c282e3089214e402b838b0a9604e430d818f16ee2df444583130a0a1444215850900420134014857101d10136215831316fa016c5b880e3059a2e141718505089214e402b838b0042152c09c8b770a2211bc23988370aca158c0ab8111022e0fdc04e8065170a11241998505088e2e04189818b09c601341d683cb016625ec32e84a880cb03a45ba405b970a14141898b7d0a9604e45bb85110ae215ec5bc402996ea13c40f140218052008202bc0ad170a152c28282e3089214ec0c580fb0856016c5c283130a96112409c8b770a0a062c2b78b7d0a2215c42b38b890292159c5c485630aca15c45c2854b0892186c0c7813908560c4c5bb80790a0a02642b78b7d0a22191405682e301f60de402b804f00ca0f8c0748b75045e2dc41bc80d9050607dc04a414982922e142a5813916ee2df4445851107aa2e0421580ad001a0ccc1ba897b059617ac5bc8b070f962dc41ab83f30832100a0a4c19909c62dd42298b7880b71594105842b07b605241e6805b0405082e102814701b22dc2102c563172507de12182ac81d3114c5bc40998ade2e1428283130892062c056842b05c6152c02383cd0406138c5ba8377171204e45bb8b7d0a222de42b8845280b703a402d40838f6e187420d40698e8a1c9202fc13f0639012e2b38b890ade2df423f8b81009625ec04c8b810ace2e240258c4712f615bc5be85710626024c231820b046e2dec05a829b0ace2e24286847f00be10cc2a7812f001a01a404181f7040a060414b8b70846f12043e58b788417159c5c48b81009611fc2b78b7d0ae20c4c049846316f60a6c623897f130206cc286805f0866124c14686091706232c11b8ae7025e2de41328b71109a175414b8575041508de0ae8b7881332e140f2804316f5024e21a8a270a79012e0258b78811b11dc23582370b65012e2b78b7d170200142b38b890aca15c40d9850d062611fc02f8433160e168435c86bf170a10d42a782e306b20c1424982f109360ae45c18609011a1a2c02580911196024c04c87930cf600a45b88389078a0a0c0f6447f86ee0d941ba837906f62e245c08b8706262de430a8b750c2e168430887cb170e2e0441b85a108fd185e30b8b7c8c2b2e1c002874a88ff2e141828b83170e11fc2c98615031204945b846178ade2e1a091c1230e621d9c36e827086c33c4c5c08f9b06c1163e6fc8b790e56163c21386139c221ed227ccb7509f2198a306c7bd0cc90fb651383ed1711102e398862903a909a613487910c810c062158301081513f63da862909f9175614d80b501b204ea16fc45905be185229ccb850a0a0e3a1efcaa90ba90f6629c88030a720f641ef86ce895b2e0458984ac8c0f2dd4554860683770b8c21981ba8a931f6c2a443118a3a196a0ddcb7f062206ec0cc46078b6e0e5209cc139170917ee3e58567106e13920eac1d50e621d9c36e87fe8b1717746e187670a6636943ff426d88361edc6d2844d0b16368a119c26d0465179628d851d0a4a0f942f241bf8bba06fa2facf010ed117a678087a084b73c0412d45e19dfe1e82296c6870a5917263438eec8b8f192c29645a38c963bb22c7ce310f3509061208e068a830904704400b8482002a06dc0db1c0d147606d8e088a37036c00541fd83fa146a27ec1fd0a39106e0fe8e048247048c20d43fd82460ff20eac1d5083508763d38b84826702cc099406f96f62e14037836682cb059410e448b89162df2276c5a31701139e2c78b8684df09bc5c344978a0e125a271c4ed170d05760ae8b88897f2c3c34440bf817e139a241c0e309050d161a28b8888ab13f45bf430588aa2e1a0e0ce3b02460ff406d8d2d09c2051418285c70382074c3de87db097e138c0fe86651b4907062e385e881cb15042fa8e3b1b76090430385410bea20dc13e85fb1c7617243e58b871b7609045bb8453023a1d0439f812301ca07042e386510da6074c2b387db0a2e17845c1825109de09bc5c246079a5a075407285c71c12074c3ed8df90161))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c026806d00ca2e1c0028edd1d9238ec5b8814516fe027c68b8b7b106e18346dd83fd1b86101c0da8d2d07121e947688ee70ace036421783d3045214dc28e83e50fb61ccc4168fbb05063f9402f84331e8e156478984a480db12242c3860b0b5e1fdc41285471e8e156440a858d00da3c4c7c38f19011617e204fc83716f601943068229170e001476e8b7f07a614dc6dd84df0ace3f94583805f1c762e0c7c4844905e603ac6d185d9013e060c23784531f763d1c7cd8081024609c44bf88f90a3a1afc38283e50a9e2c743ed836d0b1a1e940cf87b6813f01945c3800516fe0f4c41b8b7b0c1a08a476e85371d9238ec0758da30bb234b40ea851d07ca1f6c399882d16e2051402f8b8308923e2426f80d50ace3f9443385070f963c945f5842f01b2027c3048aa30cd63eec03c847d11120f3c2a88f470ab21aa478987b31e5a3cfc359868f0bfe3e341858f3b1e523c641e38d1705723b4204fcb7101b201945c3800516fe0f4c41b8b7b0c1a08a476e85371d9238ec0758da30bb234b40ea851d07ca1f6c399882d028a017c5c182f31f12137c06a85671fca219c3e58f251f76345c20d87a51da20f1c7a381e3164e16841ea8463010a1d042db88fb14b2106403c847d125216d416a8889131e255404f419f9b9a373c31a848f0ea21eec1df87fa81d72e0c5c384f1036609bc02f40cf88de1f2c2ba80690b0e07ca032cb8716ea06cc5b8806509ee012406b8e3b1b4a176441b84df0f96085c0e8851d07ca1f6c2f28b7b0ace3f940cf8f9b00be3c9418485650ac6033c5c08f15065a0d947dd84c104562e0c7c3843504c605740758df91c061e941808f4703ed03ae3e586a3067e06ac241835f04b221ac16940cf80ca2e1c184883716ea017c5bd84df0f9608ac021859280cb2e1c5b880651702103c1b2881480cb2e1c5f58b7b042e137c2b3883716ea06cc02f85070f962c1c23784331706010c35c86bf0b26145c38281df14622c7413a86d3035e0d7c12c80eb019e21ac2da82d100c9085e5c38b7500be2dc410b803f0612124c1bc831c842f38ec6d285d91a5a075428e83e50fb617945b88145170e159c7f28837033e3e6c5ba805f1d92171c7a38beb085e036403282cd07a62e04789831b042e2e1c02f8b75036613c413742179f76012c68b8edd08361ccc3d287b31da20f1c265419f96f62e1c0cf8b83106e159c20a419f96ea10cc02f4183833e11bc0028b7f00f6169a049c2170f2d017e5b8805f170e1044184809300be2e145c38b710b420922049cb8106ca1cd202fcb7b106e017c5c284df0f962e1c2b38b7117d6024c0cf86470ca2194c194825117020dec207873481272e1c5f58b71030638ec5bd84271c1e20dc02f83fd0a36149c76482e909be1f2c0e8851d07ca1f6c2e38b8716ea06cc2f88da517d63d1c5c28567082a3e245c18fe5164e3e645b885a1044a0f547dd897f086a28d404986530aea06bc14982431b7603ac151883104e21fbc3db87a50b19060e5c0840f06ca1cd202fcb85106e2e1c5b883491c7634b42ee8b7b106e060c3068dbb1b86102c28e83e50fb608a45b88145170a2e1c26f8567082a3e245c18fe51f321f2c76485c71e8e017c21780d91f7615645c080050b1a1e9468b81b50711060e41b8b8516e22e1c0c183498612124c1b28376830738ec69685dd1b4a075428e83e50fb617945ba85f116e205145c2883716f62e1c26f8567082a3e245c18fe51f321f2c76485c71e8e017c21780d90ab23eec025858d0f4a100c68b408b80b23cd4313877107520eac04586ab030612c2195cd1703690bfe76e8ed11dce3c4c79285c700aa0c6c23f87cd002a03043b9832b03ed017e21780d900b22dec7d58fad0daa0d2426a84d700be209408881dd05fd138e76883c689bf2e242b38b8684871ef4443818683a3090c0e844c189de09ba02ec54b16fe0564171842b00ba17ca1a5c3fd1b86101c202838906950136792804c862b10ac18a85f2809b16140268f2c89773c942aa85511e5a0cb47898054809b178402685e888ef0e6c2ab847683ef14b4220831b03ed1296220820b9e4a3cb42aa8f9b170a3e1c35484cb0f9a3e1c5c1801501821d941054495858a05f2249c4110e6911fe7928f2d0aaa1aa47898729170111de3d18602841706a410544419dba2dfc404844086ef2e0411cc37706f601fa088c0d9022102360c68239107e0dec046437388560b321b4c37306d10d561aa86ce88e70ddc1bd847688df260430f43439da63b9c1a143d187a6190a03cc86110a5007e1b2842f07a1007600f801d00f1030606080c30dc1032606380c90dc1005600a801700f10b1e5548b8507be0b1c25d84490d05119e5c28b8908ea164c2a7808888972e244c284e488830f4c3d943b3894a0ecc2894433970e141c22484e6882b2e2459382ac880f2154091415b8f6a056c20244038f6e106c2028da51b76219c3bd43e38c1625f425443db97122c9438d43d5860a0bc21e6c2050b190d6e1ad858e8797110478c43c58f962e22102ce1104090e2620d86290f6d0d8641b856f09810d2e70c82ae8463202411842af8e560abc2c742bb9c220aec5bd40559da2015219ec5cd038d08163db820486671edc1ad40558b92015215dcdf90b720aea194cb890caa01fa18ecb870d7608aa105c55f04150c164c0807e85e3) (ReplayFast.packedGroup 6 0x14941748537016a05147dd886700ce3e24792811101b210bc00d87431bf202c470187db0e6620b47a385590ace3c4c7f28d171066017c1ad8f2d1da212ec1e386a91e3203a40be820d0a4236ec3da877b1c21012e0258b8280cf11242a582db096e0262025cb750866006641b804b00322dc45c38b8106ca0c24249401980ce137c00c84530e821cfc5c28b870ace0ca2033c83709be1f2c0338b03170a289c0368b8106d22dc40258417170e2052036c04b16e22e145c385a10491019e0258b871706137c3e58b7100ce2e1c5b88b8500961684124406796ea2e04164832506ca10440d984f70092035c2b2856300ce0bdc1cf827f013a14d427c83550b21019e095835d01e1012e0258b8116e2103c5c383651029012e0258019170a137c5c38005106e0132032c00b0a4a37e4120404d96fe103404085670609012e41b8b8700962e041b28b71081e2052025cb8500ce0dfc71d8ec91b4a176428d84df0f9600640e8851d0a4a0ba47a38b750be23e6414183110fb6171c0268f8700962dfc2068065052e1b4c17c8fbb1b7603aa032c4df170a012c5bf840d00ce01347c38e3b1d9236942ec851b0f9600640e8851d0a4a0ba414183110fb6171c1bf8f4716ea17c47cc8fbb00ca3f94182858d00e608146dd827080cb159c5c3404b970e2dd40258b85170e08e45b88352809b38ec7648da50bb2146c26f87cb0032074428e852505d2019c5c2828306221f6c2e3823916063d1c5c38b750be23e645b88f2500ca2dfc76e809f07a610343998fe500fe20b47dd808b0126154436982f91b7601b41028ed1078e0134359827904d20c2c79d8f291e323c4c207881481272e1c5b884df0f96019c5818b8500ca2dfc04f807f011600647dd83d31c763b246d285d90a36074428e852505d20a0c18887db0b8e3b74399882d060a3f9420682391e8e2dd42f88f991e4a01cc6dd806d040a3b4425d83c7009a1acc13c826906163cec7948f191e26103c40a408b96ea06cc0cc8f370bde1dc433a89930bda1bd43794065970e2dd45b88065009501b66d2827080cf2e1c5b8806717020d94207881480cf2e1c5ba8b8316e206cc0cc8f891c763b246d285d90a36137c3e5801903a2147429282e91e8e17c47cc8b850116027c7f283051f76024c15585751b7603540658e3b1d9236942ec851b09be1f2c00c81d10a3a1494174806d07a6022c76e853701aa3c4c18d8b851706027c1828093055615d46dd8a350c6210343698b8716ea10d42e28fbb1fca2dc40d981991f123d1c2f88f991e4a090c41882710ee61fbc3db806681970c443ed80ca81ab2e145c3823916e2103c40a409389be2e1400c806d01162e0c04f8fbb060a3f942068b8716e22dd40d981991f1238ec7648da50bb2146c3e581d10a3a14941748f470be23e64231823b06221f6c06a8c190da603e40498b87170a08e45b8840f1029024e17f820504e236ec2e8859d05421c3c04940f98bb20c443ed8ec90a36147429282e907a63b7429b8f99170a2b0452d8dbb1f5a03ae13883cc81ab38ec6d285d909be1f2c00c81d1170a2e0c036808b013e118c18887db1f760c147f2840d170e2dd45b881b303323e24764851b0a3a14941748f470be23e640398dbb01962e1411c8b8716e2103c40a40cb85fe0814138409f8ace2e1a045cb8716e22dd45c18065009501ce2ce833680db2e1c5b88b8316fe01945ba804a80cb0c4c0658b750b32037414e828c80b3017c2e04053816a04fc02980d9085e04ea00ccb8516e22e1c06c842f0ab22e0402c84df16e203645c3842f0ab22e040328b8500323e2401985a0803320dc00c40598492168200ccb8716e2137c01f80b5053603642b48b85109a2dfc032842f0ab22e0401a85671fca006402c86d51f760f4c583845d1e8e3b7469685dd028a3e643e58e3b0472205408080fd1a2e07042708537081601b469685dd16e200fc05a80d9170e10bc2ac8b81170a08e440a8d1709c2102c28e8f13109a2dfc1e98edd038214dc18d84df0f960194433840d006a159c182859b08fa10647f2801900b21b547dd80d51e8e05147cc8e3b1e4a0f543bd8079111216dc47d8dbb05aa10141e7838900cd01b670883110fb616341a58dbb0dba07ec0ff82051066368c27884e702f610d424380f880cf15441c386a90fb6157c02f822e80cb2e14032883716e203645c3842f0ab22e0401f80b5053615a426f8b0316ea06cc3e5838d050608e407c88150302083c08080fd04be01cc0f64065970e2dd45c184f116e206cc01f845d036201941bc8203053a05d4033844703ea07a2032c29b016a03640a1856916ea06cc0cc8815107e104c08080fd076e169202fcec916fe3b741e98702807f2e1c01f8b8116e2103c1b28814807f01945bd84df170e20dc2b3806d007e11bc32384530102194c39f829f03e500fe0368b8709be159c41b805f0a0e1f2c5b8803f049216842c986bf0a9e0c242b28563085e0364249820303120ecc0f8406d970e137c2b3883700ca2dec3e5809f0066145c036846f010101b60328b87000a2dfc1e9883716f618341148edd0a6e3b2471d809f1a2e0ff46dd8dc3080e14741f287db0e6620b426f87cb0ace00cc35c85630aca1afc2a78fbb00be164c1418f9b0dee3f9458388670a0e2dc47928d2d036a051421780d9071201643d28ed10976)) (q (ReplayFast.packedGroup 6 0x145bf8edd008615bc41b85671c762e2402e809b08a63b2439d83d31b760194174812304e214dc188831b0fb6017c2a986a90abe00fc7d987530d661f3c78c83c7011a3b42021cb87004a2e0c5c285070892010c07840f39dba2dfc1e98536808717f402140f181d62e045c3801916f620dc2b3805c813710cc5ba8b87013615bc08e845281d72e1c40b40e98d1e1582070c68f1f49035e7978f4081ab3cb42aa40cf9e5a3d02065c51b0a49002e0058524817f3f941d840af9fca0b02054cfe505f501ce0398b7c813f0bc45c440798f7a01e204dc4c1170d02660e88b7c81270f8c5c0408d85762de2045c0af0c0d022616f8b8480f718345be407580a607f2036c0bb017d019e118844080a7048c20d404d8fc61f941d34043816a0eec0884025804a2e1a020c1bf0e6100e618d8552806f3b2427140258032159c5c487cb0ae22c0c21c83ed086a019c23080670032159c5c487cb0ae22c0c21c83ed170a06342838a2f146210d42b78beb16fe00942a6897b0a9e119c34180370da60cf450583f1038e070c2238073010218242388b75119608ac2668043034e013201bc0190ace2e243e58571160610e421a83ed00ce00942a6854f0d062e142b18565006d00965c08041004a00642b38b890f9615c4581843907da2e142838435146228bc36981c3081e019c0c6856f01b20a6c0368039130a1884234811480732e143e58073022a026c2a58212804b00642b38b890f9615c4581843907da2e142838beb086a28c451780410da6070c13a84471702103c033818d0ade2dd403d88670dee0ce432382d7051e26143028209004a11d423380530a9e1a0c23880750b56067423c803905960d941d140418032159c5c487cb0ae22c0c21c83ed170a10d4033804100ce00642b38b890f9615c4581843907da2e1421a85630aca2dd443386f70912112c23a854f006e1a0a03dcb750f9617ec1ca80cd0cf101be09480f3100901b60d98b850a0e111c27a84eb0aca09cc04640678ace15c400c8b7b00ba2e04207834f06f62052021cb7f11f60af4154804280bb2e24594854c80a72dd42de848c809b199c42c819c809720dc2b382ac80332e1c2b78018808716c4496403f8ace3f947dd816280332e1c5b8801917020d942078814806f0a6c05a80d900a5006601b803f170e012c00c854b09be2c1c021843508922e0c37b82c68087137c01b804d0dee012c01f8b870032152c0218b0710ce122411082c680a710bc1258134809b00dc26f8b71007e00640258b870a961a0c5c180d9009a3eec1798f890086368c2ec851b000a3b745bf8b0710ce3e6c3e58e3b106e159c2298fe5023a1cfc3a0873b098219546dd8ec908ea0f4c7a38df901b614941748537024609c40588e030fb6163415d835b060e1d3c6e7404389be2c1c01b804b007e00642a58b87008610d42248b830dee0b1a021cb87036600dc0028b7f09be219c025803f0032141c5b8804308660062021cb830dee111c020824700f6088201bc837006d01062a5829b016a03640468568806f2e1c01b8b8116e2103c1b28814806f2dd45c38b7100da137c3e58093008600fc00c804b01162dfc2e88575160600dc21a84570b2612040f9837b09161d1411f8785016a10bc3488589059d00de5ba8b870032141c0d9806d16e200fc025804309be111c27a818d0a96022434180930ace1594067829b016a014c06c842f049601bc324819d006e01041fb81148087137c3e58b8716e20064033859306f6010c5c0840f1029010e5c38b7109be1f2c00c80670b260dec131842108ae3f942248f8704fa00fc0258b7501163b745bf83d30a6e024c0e88f471b4a17647cd8e3b0aca158c0218fbb06221f6c02e809902f2027c7088e3b0e56099470c409f8b1a092204ccb87007e00645ba84df0f96019c2c9837b0aca158c0d98507031a152c1ec820680bb3eac7d683af098e0172033c03f05362dd45c38019036600fc23682150a0e152c2b282110096063417a856316e2137c3e5806717d604cc04c8fe50126022c5bf827d1dba0f4c29b8dbb1b4a17640e8851d1e8e17c471d8fbb088e08ac0ec81db1d92027c20787e107fe00ea04fcb811e260c6c13887b7070e1f6c02f820b1dce06ec76840998ace2e1a049ce3b1b4a176469681d50a3a2dc401f80b5085e2e1c00c8b751bf202c43ed8e030466063414d80530096141c06c80a909423e1c03687d50ad2022c76e8b7f1e8e137c2f88f9b0a961f2c1e98fbb0a6e02342b385931fca09242c6883306b502362b281b30a0e1a0c22384f50495022e126854b05c6118422d831480db2e0c00c843316e9019e2198b7480bb06cc14486cf08d9013614d811a8097012c02686f709be289c581801916e22e1c06c842f0ab22e0401983df0ace29841a2404d970e01345b88b81081e0d9440a404d906e2dd45c38b710096232c02681b309be289c581803f0032152c28387cb04760a0c5308a6914ce134420e814b0dde18240f4820f011a111c111845b08b212640f9805d062a06842e68491086e0b3a026cb7508660062025c83700962e045c38b71081e0d9440a404b809600645c38b830892141c26f8b71009a13bc58388670f961044184866b01c202140dc404d80962e1c0028b7f07a63b7471d8ec916e2137c01f804d1a5a177428d8019170610cc6d181d50a3a) (q (ReplayFast.packedGroup 6 0x2e0c7c388cb0d520614171808d170e2e044658f131e8e12cc26489ed0abe1cb405f80c9015207b43a986b301ea013c02a408d841a079412d80f50d66083c3a986610ad63ca405f81e301923b240548249082211440f68047028202320c2c44101ea1acc10787530cc215ac79480bf006e032410680a9099207b2027cec9049210440274179841a059401b80211c1d04ee23b821f079d049e5c3844100aa05e47648443092500b6594842f16fa22145bc8c3504ae2c9c5b8883700f20c8c25783f31bf200646dc800b1c761f6c13383d3084e07ec7cd8b851646153c2e885750ca219fc348802d0ba22ca42178b7d110a2de461a8257164e2dc41918e3b0fb63d1c6fc80191b7209040fd8f251f362e145918b1d062e18c41668b870e1a01a41d08b810846125c5c18f89127e0efc16982f30e4603cc28c84a703ee110c12e8242805b2e1c267860117d615645c08f13027610bc7a38e3b16fa3c94016837b08860614129402d8926145436f871f07823b2470781270b8e16e418f872b00aa03d43598279041e198479487a903c617dc2908edd0f6a00b40dd41f797023c4c09d8441063e07da03acda500e908ee6dc8241016214aa0fdc567170d0066126801916f902660f681fb03e9015e02b80991a59087e10f8abb0475096e03387590f65096631b87a8849f1ef434a42479c1e035a10acf350ee60ea40c84211828e044a0f3cb7503ce1fa20d4cb77042a06a455f85d2841720dc2b38414830702fc0c1415b9e2601545c0815b017e044c10580c883ef1aa407a855f0d6602fc3a981838422032641b824e803b1ffc06085f70f5207dc00e80c90dfd044e2fb8f250305013e0b0876c808f188c1e183e7008e013c08983568233078c3c187a88063175c148402f87ce0f0c018802f023108ae5c08247045508ee23b87070a16172c1be413d827a08ea128cb8509720d9a126c56f170d092e03085d10bbd091e4f684b28337091c38b8660812f2dd417c808b012d004e2c380130335091e33082b51e6a3cdc3b8857f13ca1252122c5db045508fe11f872a830708dc0618014819f3c9407a80cf0bde1dc479480770305088651882b681af37e47928edd1e262e0410680371e52035c0018220812f025c0cd407580ea1caa111ce1116f636e45ba8da304461ffc1574075828a01d2121c75703fd08fe7078798802b3c947898b8101ea033c00a81a884772e141c5844909420cc41c742379e2601542fb80419e262e0407a80cf00820df2118c7ff03fd05ee6dc8b77046205ea0c4cd2d00ae36e45bb81b5031218743cc423186060512117cb850a0a0a62115c5e3054a14ba114cf25065a1e720fbc7a903ee078a111c0571b722ddc5ba8da3089a1ffc3cc42218d66083a10cc6b303931f3c0e480d6842f15bc5c3421596ee3cd479b839b0aae0f3c4f589e515721652109c98112fe16a20afcdf91c2216e476e8b7b16f213742fb815e841f1fc42b580bf041e093a0afc7a9069a1a6c064826b02bd08460f680a882bf00dc3d4815f0a41083e054811183da07d408885e684171acc09480a8800737e40018b7884131acc094c75303d9000e3308129000504460888f888017090400542078a82002a0ffc3330b1d071629081c481b737e406d41b383662e220f1c0fb0795060e0c187a88387070c38b81e280073c9433082b51e6a3cdc3b8857f13ca000c08d41fd8966279c29740379dba00da0fdc2f31f32179a0fbc01d01920b120e2c66101f60f2c79441bf87a606fa0b2c165041a3b4c0e240bd971202e405e405d87fa017402d41f59f6a213a057cfb3015d07b67d9884e83cb3b4c2e440bf9f7602fa06ac82d01a9078e12d80d483b70c6c06a41d9905a15420e8c82d0aa5070e12d855280a7014c1c341c18f6e0e1a0dfc7cd1e35046e122811a83331d1c0cc40c1837e030205dc4fd060501e603c8b7c811702ec04541bf804a09b2079c23301e506ee2158358829f08640a741b99dba07ac11b811a82b72e2458387c301f1053e7088b7b0eea06740ad85208107020c202814e836726043e44025804a016a0d8c2e3085612420cfc6e705c905367018271029d051e792832d01e904d617381470516053409a41998e8a06641948b8483331414288418d97022c04216418980a638620c1c2050bed060644282a682f7148420f81ea81830d6c226841f1b4a03020a7ce1909b904460888f86802b3ca400a87a8829b3eac7d683b90daa134c0a6814e82f305e45c340db81b6032a0bcc5050e4505d66e686b3044e03d205ec0bd0fb209420b1c37b12f607920a7c14f172504a62f7812882bf0074365414396ee04ee1e784771576142a01bc0371e3104ce2a78545073104ae2c3823a82531dc403b411d9646143a08dcedd07a22dfa08aca43061d044617986a682032ddc2e5851e80b70ff402d40f997122ca407c40fd8a82196a07cc97b08e903c6789805e81d71f0c593823a81c334b40a28074806f0d0c01b40c180ea1caa04dc7e9035a0f3a02ec05d024502363ea815f067d01965c48b1b0a9900ae06c802a80bb18a429440419e5203043d4402583aa18a4020401980322e1c012805d00ca25ec2d04065970e159c5c4405d97022e1c40b40438ad603a41798f98807f3e340704025970e3d1c0128f89170600645c28f9b05e610cc5ba8da30bb203ac5c08f13084a) (ReplayFast.packedGroup 6 0xf4c76e8ec91e4a1ccc0ec80d5065a03c2018c031011a278c259408d806207f203ec16b02ce11e203cc1090681011e5c48b010caa1ad2013cb87086203642ac401980322dc200fc1d516ee36e42268230800f2e1c03e854f16522c9c5c2800716fe0b8c03c842b008e14141898393004e1aec00f849b170212f441b8473160e2de203ec54f16522c9c5c2800716fe0b8c03c8b870a0a0bac18983930d75011e0238b8680f30de43dc4047849a001c5bf831316e2011c00c8b78808f153c5938c351652001c5708ae316fa01e456e8b2316ee22145bb8b7d16fe10d411782eb170a1414171842b004e12f40ce836517020fdc03e8b7f086a08bc1758b850a0a0b8c21584bd0c3605641fb8365170201845bb8b7d031e038c04681a5008e14440698b830b0e03dc3e984a8808f11f41b78509050e05bc0238445117a232c5668397058502361bc8375027101f61b0840104aa0a1c2888b831196011a03cc435164e001c5bf854f00f208bc5c34079964e2e140038b7f05c6023c5c385050626064a003c24d000d013e79281bf1e5207243598279041e0ad4114882a800f2dc40038b7700322de2018c9dd13be14ba016cb8517060bcc7c48f9b1d92171c18f86a90abe02fc06480a903da1d4c35980f500be0154010823e800f2de4003883700f5001e5b88b87000e0d942078814800f2df40168b870e8e1d143a48b2716e22de400c8885170a30d45c08b070caa001c5a189f310d612142c984650c1215e4151803101ee11ec14284f30242052c400810103d100c65938b7116f200646dc8c35170a2ca45be802d17021d143a38655000e21ac0fd8b4303e62c1c21e8465170e164c4f984850c1215e4151850500622e1c3a28b79110a174430f86d30c6204b425182fd02161c52018cd2d1bf2090402b80b11c7603cc76e84bf17060bcc3ed8f8902fe3c4c7a384271e4a3e6c591859d0c6204b468b838100ea1964220832f03b615dc35482ed0abe0f5c0ad400796fa00b43a28747170219545bc8b87164e2e1461a8007106e164a003cb71028a00c40278df91c762c9c5b88b79003236e41208da516fa00b43a2814500622e0c091823301621f6c5c38b75000e00b45c38b71170205140188b8311963e1c7a3804f09b237e45938b7116f200646dc82411b4a2df43a28d17024602c471d8b85170e141407982a30fb609c43a38b810caa2c1c7898749110a07ec5948f251f362c8c58e8c3509520e144f684b303fe11040ed86a900f2210c42081df0c3e0c9c6968811048d01e65bc8b0716e200645918c35087a13cc158855b1002170c0a58aa103d204043d8812102d6136a003c57909ee3b242e382711702232c7c387470caa2c1c7898f4707a6109c0fd8b291e4a3e6c5c28b23163a30d42a7843f070a165c40a89ed06ea0de425981ff022e015406a86a9000e0b8c37d8125106e19d40c580f51c1e1acc3da81c5041d001e7c38f4716523c9471d8df9164e2dc45bc80191b7209046d28b83024602c43ed8b8716ea13dc7648f1300aa08cc2e383d3022e035435484eb09ea2e040fd8f9b16463b7408985f70d661ea43a98f290ad602fc06480a903da07d435185e70aca001c330404f96f22df4016874517061d1c5c0865503f6182c41b807c8063345c5938b8516fa00b45c3844916ea13c42bc850505461d143a38b810caa36945b88b79003236e42138df91c762c8c58e812304e200c439581ff01c212cc2e8861f12aa281c318849e80632c9c5c28b7d005a2e1c2248b7509e215e42828df916e22de400c8db9048236940918e3b016203cc3ed82a305e61d143a38b810caa2c1c7898f4707a6109c44281fb16523c947cd8b23163a153c22081db009e34b42e8861f0c6201e45c08f3508ee1e4c21d870705521c24018407981ea1acc13c855f017e032405481ed0ea63e2441b807c809f3c4c5c28b7d170e11245ba84f10af214145b880191b7209046d281231c7602c407987db0882076c28184fb05e61d143a38b810caa2c1c3a48f471f36013c2ab84b3041a0fe401b8f2903921acc13c855f017e032405481ed0fe2066c024856303cd013e5c282f31e262e045c38f9b01ea1acc13c855f017e032405481ed0ea61fc47c486611e521ea40bc84b313da040c1f4852e805b36945ba8f471bf22c9c5b88b79003236e400583d3084e2df44428e3b03f62ca47928f9b170a2c8c58e8c3504ae08ec3ed8267106e0fcc02b84af00f2345c1388145085e00b469680750a5a013c18b82cd170e2e04789813b063e0234179812701ea1acc13c820f0abe198405f8f2901921ea4054817903da12cc3a989ed1f1201a4073863101ee1db2046cb2716e22de45c38c3516fa221468b84af003236e46fc8e3b03f62ca47928f9b170a153c5c18f8700d21aa407381850b2624fc4a0875d0c35013e61a8b791bf22c9c5b88019047636e40058e3b0fb6099c2138b7d110a20dc68b80571b4a09c45ba802d1a5a01d42968b29085e051423e828704ae01e419183f31e8e0f4c0fd8f251f362e145918b1d0a9e2e1c5f585650ac615645c08f13160e04ec046842f16e22e1c2ac8f13170205146d28b751e8e00646dc8f9b170a0bcc224812703b603d43598279041e157c33080bf1e5203243d480a903da1d4c7c488cb02f212cc37e81ab13da12d4396822f1dba013c2fb408d863e)))) (q (q (ReplayFast.packedGroup 6 0xfcc5b8883703ca2dd40c2804908220a040b087f900763c94357854d137612a201dcb71170e2dfc1198b81106e09345be85670ac6011c5c1856502862e1400c8b77111607945ba83c507e60614208806302ae07a40ef82f308920f4c76e8db900ba081c072853700b23e247cd8f470ba2150471d808f106e00645bb8b7f170e08cc5c0824d16fa159c5b8888b03ca2dd40c2804908220f1414083f3007607a40ef8143170a011c5c182f307a63b746dc805d040e039429b80591f123e6c6d282711e8e17442a08e3b03ae0b6c22a807703821f6c0fb408f811e2dec098811d0fb607da047cb850a9613fa023cb7100322ddc1268b7d106e2e1c1198b810ace06141e2806d035e08cc5c0883716fe2e1c1268b7d0ace011c5bd83c500da00645bb888b03ca2dd40c284f716e201240a18b8517d615942b185750ff202543a2859d03e605ac0e386d30c160c3421a84a9030e023c0b780b70c7601c44848917054608b4251842f03ae0f720d7c1fb037e09220c2cb7f07a63b7400c8db904662e0402e8207170e09345be856701ca14dc41b81431f362e145bb888b03ca36941388f470aca158c5ba83c50aea3c4c71d8ec9044e01b40e985f70f52011c70880fd0fb6017c39981c903861acc291820f030a1d142ce816b038e18147928f290cc2066c2f787571bf21ed20c2c24d16fa2dfc1198b81170e159c7a38f1307a63b74764883700ba158c2b28143170a089c0e985f70f523e6c00c8b771b72081c07285371c76011c07e87db00be1ccc0e181c90d66148c1078e11078a222c0f28da504e215d40ec865103563c947948661033617bc3b880771bf21ed2023c24d16fa0f14036801916ee011c0c281ae844f00646dc824d00ba150471d82270fb637e4058422796fe2e1c1198b810ace006441b8f1307a63b747648db900ba081c0728537028601642fb87a91f123d1c02f87330392070c3598261044103961268e3b05d2039476441d3803236e45bb824d16fa222c0f28da504e204145ba83c5170238ec03681d3003236e46d2827116ea1fe41268b7d078a38ec5bb8069021606fc5bd82050a860dec04381490669074e0fd80471c2213746fc85b8828700645bb824d16fa0f142ba82b306510166119883700ba2e1c1268b7d0ace00646dc8b77111607946d28271020a150471d80590fb637e405840599f1209345be8b7f04662e045c385671e8e20dc2b2856300322ddc44581e516ea01747898e3b1e4a050c6e6841f044e1cac18f86a9020609345be823317022e1c2b38f47106e3c4c5b880070d7e092402c82208287093471d80191b72081c0e98b7716fa222c0f28da504e23d1c1e285d116e208140038427023a1afc08b8127049216740ef81e9028600b2082cb810ff209345be83c51c761abc2a6806501f20f8409280a30409040e7088df90b71017600c8db900b9011e1268b7d00322ddc3a2874702d60f14003861f008d02ae15483bd104d01f61268b7d00322ddc081888d03c901be5c087f9049a2df41e28b7510ce00645bb873b170602ac04588cb00662aa437b83470c1612b43fb807d020a01ba120c0191b7208746d282708107093471d80191b72020c5bb40a380322ddc2ed80a284571acc1154181849a2df41e2801916ee2dec00381808457148c11040a3970200645bb822b13e6028a11fc2d1015908ee00c8db916e206d468b4233970e2dc440b4231863e1104114c0f50d521acc11042238f3a083a110cf8917062e147cd82f3025105ee2af817a843f368c138421d803201ec5bb42138032093c5bb420996ee1c4c10e4087816a10bc043420180422e0a0ffcedd1d92023410886a903fd04a62af812883ff157c0ff4129825202fa0ffc209017d05ee0f680be827b00640bd8b7081c3092c5b840a5827e04f2051c2451701028605180a10149025e04b8b78815f16bc5b84057849a006402b40a98152038405740bf8152038405f40d785b2035a016c02d170d04ee09d8b76805f00bc5b840c181822de2009cb8300262e2203cc07916f507f62a2838d171106be12681ae83f709343c4416182c22dc2028c31900a102ae0558b8883eb006411141e9849a0cea0f2c24d05c22e220f1c24d08a62e220efc24d04ae2e220ecc24d0af5075612685828233046401b407b849a01ea0bec24d06d503965b880e5171103ce0be803701e5032605882330a91007e6d1801e815302a4064400b9bf22de400c8db9001507166fc8b79003236e412040a981c202a2069c0d3171104ae0958b88800f001c5c441bf84422e220ddc2131711067e0cf8b88831b06345c4411d823a2e220b1c163171101a60348b88835717ec5c4419d889e2e220c2c725171100ce0198b88825f04bc5c4418384f62e220bfc66f171105e62068b8882df1db45c4416b8caa2e220b3c3eb1711056e1008b8882972c645c44141945e2e2209cca33171104b65708b88824f26045c4412596422e22090cb1f1711045e4bf8b888227289c5c4410b94622e22084cb031711040e5a28b88820328d45c440f797121f7c4c0839081e7160436381c904ee083c01f8f9900860bcc0c140298a0a0b8c1c5802881e3080c39a40e18ace2e1a069cb7d0fae221412a40a7827e19ca028c1bd00a1029605380a50989023e14a8464804707744458022804b34b40a28024802b051c00a408d96fe) (ReplayFast.packedGroup 6 0x2ddc465803106f6049c12488150832011c563888d02fa345c0248b851f36012c5c3804700923e6c5c28d17000e00da025c12b090223ec2e780cd006e0434411892f147e02aa024c24d16fa04840254047849a2df441b8b71170e08cc5c0803106f6205420c84bf024e0f1400c8b77000607a45bf8047049a2df441b8b71170e00ec1198b8100620dec40a8419097e00cc6d28f470492049c5bf801916ee008c79283c5000607a41e98edd1b72017410380e50a6e1fe40a28d2d0a823c4c71d8049049a2df441b8b71170e00ec1198b8100620dec40a8419097e34b400c8db9006636943ff856507ea104c1248ec916ea3d1c09383c500da2dfc5bb80231e4a000c0f483d31dba017410380e50a6e3c4c71d854f000e2dec07e80b5066a021c3ed80a10b12052402f808d0136081407a85f70d661ea42918f290cc2083c7cd86c905f2052c0c18631047d0126156812b09023e6c47d8d1700a61f6c02f808d006e2214069813b019a03d408a88230d663e1c51d85230ea63eb40bd4047970a012c10583ed05f2052c2a78b7b03e618c4168880d015900de0118b7f07a63b7400c8db904662e0402e820701ca14dc5c38b71007600c4124824d1c76051469680331b4a150402987db011a3c4c02f87ff0aca0dec40a84131d922dd47a3883716f63844067854b066a021c35981490a46035a018c24d16fa0f1441b82331702008c792801916ee000c0f48b7f07a63b746dc805d040e039429b87f900762e1c7898e3b16e2168423586bf085e2e147cd80071a2e158c2b28b7b01fa06d405a87db014200dc1a3860b095205bc7a3817113e627b4018803b049a2df441b823317021afc0038b7b016a2e1c2d08b850046153c5bf842f0ff20f142358037068e182c25483631e8e38ec00c8db900ba03f43ed8e1116e201b40df80d91a2e3e6c5bb8f2507a63b7410380e50a6e05146968f13158e223403e81731b4a011c404844101aa01240308137064201dc09f8df90eea059408d804e8093008c0018019059e0554086823d06dd00c622f83bf00620b4404d8b37035a081418f85730fce11042bb83dd01ea133c35989090a4608d41074037849a2df441b823317021afc0038b7b016a2e1c2d08b8516fe0f1403681bf085e008c00c8b77000607a43fc88fb0b9e00dc01d801916ee2dfc0bb8195032e255c55d845f093e2cdc2b98576806f01240118f2504663c4c1268e3b003236e45bf8b8100ba2df441b86bf000e03f43ed8d1716e200ec0a28d2d1c22022c041844107a63b7410380e50a6e202406a81b5170e16846fc80bb1e8e3e6c1cd839d01ea148435980370a46088a024c049158e22340b984c3021a0dbc0a980c7047901265c088cb049a2df400c8b77077e0d5c25f82d1172a27840b684cf07b9008e1268b7d078a20dc00c8b77000607a41198b810ff22e1c5bf86af0a9a019409289bb0126008c0df818d035618c41df85cf03f1008e5bf83d304662e042128f13049a38ec00c8db900ba20dc5be83c50ff203e407e87db16e200ec3578d17036a04142208edd040e039429b880903a22e1c2d08f471f1201645c38b83009213c4119883716fe2e0402e8b71003236e401d86af0ff209345be854d137612a468b81b5020a02742d08b8500ca0f8409280a3078a03e47088b7b0a9e10e421a842f01b22fac0a28d2d1e2638ec1e98b771dba1ea401b85f703d63b246d28493021e07541da8df903c2008c0c8814e80932dfc1e9823317021094789824d1c7600646dc805d106e2df41e287f901f203f43ed8b7100761abc2a68d17036a04142208edd040e039429b880903a22e1c7a38f890d5201941f08125014638442d081451a5a368c0f5803700910166354804984320882001c24d1c7600646dc8b7f04662e0402e8b7d106e2ddc3a3874502d61afc00380fd0fb6384401d873b07a63b7410380e50a6e2e1c7a38d2d1b4a1ffc3fc8b71028a3c4c001842500ca04141f08125138e26ec4e588090882028c04981d1035616743188d1717063e2445e82ed03d61aa41ab891701e5000e01d824d16fa20dc1198b8100322ddc3a3874502d61afc003873b16ea0ca45bf83d31dba36e402e820701ca14dc5c38f471c7603f43ed8e110aca158c7cd8d2d1b4a1ffc5b881451e263c9402388090882035402c80491d92033c0af86b31e52148c10780031a2d016679282331e26093471d80191b722dfc5c0805d16fa20dc5bb87470e8a05ac35f800701fa1f6c5c3803b1a5a1cec1948b7507a63b7410380e50a6e3d1c0238441101203547088f9b1b4a2dc40a2805909e213dc5c18f8703fe1aa468b84c901ad01661198f1316fe0f4c76e80191b722e0402e820701ca14dc7928b87007609345be8b770e762dd43a3874502d620dc1948b851e8e159404a856316e207cc21a857909f6079c18f86bf000e38ec07e87db1c223e6c6d281451a5a110407a86b30a46083c3308f291a2e00dc6fc813c808f00646dc8da50ffe2dd41268e3b16ee040c26e403b970e00646dc8b7f04662e0402e8541040e20dc789824d1c762df41e98b7716e23b742e8888b0ace0f140f2857516ea158c2b28beb1e8e050c5c280e50a6e061402484f7008e2e0c7c48059007602543a2851103e60a8c27d8df902a202c479287db03ce08c201dc01916ee09345be888b170e08cc5c08567078a)) (q (ReplayFast.packedGroup 6 0x39c066892f05fa05a45c2804d07dd01a600c8b771e8e038c014806881c7040411540c396f6221400386d30d1a01e2040c03f1b4a048c71d8df90b7d00fe5bc8b7b106e087201dcb71081e0d9440a4015802a030c01d40178d6600fc00b866080fb00a45c38565106e3d1c10b8b710032000c1e287f900fa219c0e585a116ee10ac23280f7022e1cec071811f049a02045c4411f83d21664789817f02320284794809b0cc10126014804881cb00a4072411d8052050a080c0290201046e0148180801300a4004406f805201ba003c029000d00b6014802c802700a40094115805206ea089c029036504460148198817b00a405e410f8052058a086c02907b5042e0148414821300a4194409f8052027a082c029055902ce01480b2820700a40ce40fd8052153207cc02902b903ce01481f2806700a4019406d805201b2075c029087103a6014812e81c300a408f8b8881af00a40f240d58052060a069c0290d7d033e01481e280ff00a403f40bb80520e42057c02903bd02b6014816a815700a423140a980520d1a052c02902cd028e014815a813b00a40a540998052050204ac0290271024e014812c811f00a42b6408d80521fe2045c029024d021e0148120810700a415f407b80521aba03bc029022d0196014811280c700a4085405f80521ada02ec0290211016e014847480b300a41e2403d807a2dc200fc32b16e100165ba8005003d013e3f8856b022202fa025c79d007d011e359803e808b384404140438cb62de400c805a8053159c5c3401f803e2dd200bcf351e6e17bc33a89eb002e19b407480bf03da1d4c7cc84490a9600a201fcf89170600fc0218099017d0106792877301e900e602a803880773c940a38040806f182c057403183b61c5c01c402381ea3e1c35982611f322e145c18f8706fe04a2001cb870ace00ec5c380191b722dfc1198b8100ba081c41b8f13049a38ec5be83d316ee2dc476e80e50a6e008c0188b831f1200dc41b823317022dfc001800916f62dfc1198b81106e000c004854b04662e041268b7d00062e1c2d0837b004600ec0438b7104923b2400c8b7702fe10bc1e485650ac63d1c5bf823b00622e0c1798f891e4a0f4c76e8db900ba081c07285371a5a3c4c71d8e1101fa1f6c02f808d019e1aa435980e9017e07b401f80451e521ea42fb81f502920812022c003004609345be8b8704662e042d0837b00762dc42a5808704923d1c11d8f131c7619840cd85ef00ee37e43da4037970a3e642d0817f047600247a3837b04922dec07e85630aca036421784211d921f6c09a805f011a033c35486b30abe1d4c0f680a880131fe41268b7d01ee05e400c804701d62e22001c0090062008c792824d16fa0f1441b801916ee000c0f48b7f07a63b746dc82331702017410380e50a6e00ec5c385411e2638ec5b880371f3600c45c182f31f12008c5bf83d31dba00646dc82331702017410380e50a6e2dc401d8145170e150441b8f13049a38ec5be8f47008a00ec05a854b170e3d1c004803100463c941268b7d078a20dc00c8b77000607a46dc82331702017410380e516e2051469685411e2638ec2b18565085e02840258007084e2214120807b0d7e077c68b8da506f6092404d8053010e0cd43ed81490059012e01d8b71016a10bc0508b870aca158c0188f471f12008c7928b7f07a63b7400c8db90466017410380e50a6e09340a28d2d1e2638ec70880fd0fb6012c27d87e9063e1aa411086b301ea11040418d168097093471d80191b722dfc119805d01fa1f6c708803b16e203645c38beb016a152c7a38f9b001200c45c182f308923e240118f2516fa0f1441b8b77000607a41e98edd040e039429b81451a5a1c8c0528251088615a407081dd03be07dc68b8082808b2dec7078131000e109c3ed86bf1a2e09240c4805f0e5607fa01bcb75043e113410e81cb038208145bd87db1012110406a80b51f123c942b18565085e02847a3809b045100260188f89170e01f45ba8f4700463c941198f13049a38ec5b8803b028a34b46d280191b722dfc02e8541106e000c5be83c516ee223468b80530fb600240038e11010611041e98edd040e039429b880901aa1aa40908f9b16f6153c23e828717060bcc22481ff04421acc07a8beb0822011410a84928013093471d8b7100760514696807d1b4a00646dc8b7f04662e0402e8541106e2df45bb8d1700a61f6c5c38b751e8e09c4004803117060bcc7c4802307a63b7410380e50a6e3c4c35f837b0492158c764805f011a1aa40258233170209345be88370d7e049c08b83c50ff2120400c8b7f006e011c7cd403780623e245c3807d16ea3d1c0118b7f07a63b7400c8db904662e0402e820701ca14dc1268e3b16e200ec0a28d2d1b4a150441b8b7d078a2ddc68b80530fb61afc124808d0d523c4c02f8563024e1fe4240800917060bcc792804f0b9e15b401b404f80623e245c3807d16ea3d1c0118b7f07a63b7400c8db904662e0402e820701ca14dc1268e3b16e200ec0a28d2d1b4a150441b800316fa2ddc4468d1700a61f6c35f8249011a1aa4789805f0ac600245c182f31e4a167c01b404b96f63844067854b010e1acc19a80e9029237e40af81b90d8e00fc0f680a8808f04042d4403783fe08840ba82d88063000c5bf801904662e043fc824d16fa0f145b88b87106e) (q (ReplayFast.packedGroup 6 0x10ac007837b00f601dc04580ad006620dc06a80130b3a00fc17c81330502063c3048b8500e21414171849c801f2dc45c3800900022de403781a117022e0c465821716fa016402f8005000e2ddc445801500c6026401f800f0da6182c0498187002212b200ac00117062de410b8b7d00b220dc059401196e2009c215800900022de4037803d01be06845c08b87042e2df40028b83086a01940318099007e2e140e38037061a0b8c2a5802f016e0bac40c400d970a141435d800c801f20dc02d400b96e2009c21580df170a141413182e30a9600341758091045d00265b88b870b320362000c027000200845c34001800209345be400196f22e1c0008b8116e2036440d40019bf2001c5bb80051116002402c80011b4a2dd400a8059000e2ddc5c380051116002c04a81010da60044280400b800e2ddc002888b00b200045c38011001603940e2824d1c76010c3ed852d001d0056708824d1c7636e45bb8123029900060008713104a0382008c00716ee0c4c41b8110801f2dc402c810d1e4a00140038b7711162e1c1f985991e26003c5b88005000e2ddc02c888b015e2e1c41b822507e607a408e8239010e02742ae8edf103a0962007cf2916e2009c7a38f2500b200140038b7711162e1c41b85a107e6140408e823900ee16643698edf103a0be40078029033d003e0338ec91f1208dc01886a9002d0026002800716ee1cec5bc8837019d001e00c8b78800b2de40138b71000a2e0c0038b87062603640048b8508b616645c0806f021e0fec0074009804e2dc400c8b77000a2e0c17c824d1c7601640038435170e34b42ee8d17004a147406c81450b322e04789806f021a20dc4658f2500fe042c08480f9010a043c12480450e8e021c4fb8ec903d212fc004400596e2001c5c380d908922e147cc8599106e0012007c02716e202d4101800e80133d1c2ee80cb01ca00d40818da500a61f6c2968055079e00c40114007906e009c0048b8316f200645bb8059170e001c5b88b8701b21662003cb8100de01b4008808b021e16745c28f9903d20dfc0034011804e2dc41fd8b8300ba0c4c05d8b850a0a02d40c5800d001f197405280f0801b009c0c58202801300345c28f99106e2dc45c3800501b21662002cb71004e3d1c68b80251a5a177428e8df901622de41268e3b0fb600646dc801f16ee032c0728059170e0c4c21880d9028a00ac5c08f13022201fc0f4807b00ee02141248f250812104c7648565016a171c09a800716ea368c0028097089a083402a8f8901f600c400486a900fa011a003cb71004e3d1c0158b791bf200646dc801f1a2e009469685dd0a3a02c41268e3b0fb62e0403f807b170e09247648b77028a030478980550012032c07285c700621acc13c855f086202d405080d90aca021420989f71e4a0dec0468059009e02fc0f687531f1212fc0858105006607f40248e1101d236941d2809b0eea04f40a480068013009c1268e3b00820054108801b0e8603ec76f85210012184a006c837004e2de45c3800d16e22e1c06c8598801b2e04087807f0041001e3ce8b71028a34b47898db90232059468b400180022e045c3803a800309345be8b870106001c0008b8300ca0892000c001049a2df45c385a116f1000600680010546012c5bb824d16fa2e1c0418007011601dc2ce81cd00c2003c03b824d16fa012c5bb808b0b3a00340008b87000e045408080110a0a0132008c0ed1709003e5bf815904121404068803e801b09345be8b870106001c032822480032dc40138f471f12012c6dc8b77049a2df45c380831c76001c000800f002203741bc8b791bf20714001842706260e0c1b988371d923c4c2d0821d00ae04440f480fd001201e45ba8da5016203240578f251dbe345c696802b0fb601d40a281a900ce00e4108801d0d5200b2000c04b16ee09345be806b000201e441b8080800301a41268001001a2de2040cb7d010602ac2ba80bd012a1a8203ccb7d0106022c41b8575013d01ae5c387450e8e02b42d08b78801b20dc10e400196e2009c21580b501422df45c383130106001c5ba84f107f60a742238837036e110c1d685630aca089428080f10eaa000416e810113ee0b2c5bc807f0012042407e80e703260334006892f0a7e0d42034c00316f101360018b78809700645bc403f804e023c0548200805b1acc0254027849a009c6dc801916f1009e5bc8b8716e2000c0168b81004d00b601f8da504e22dc45be8b7b000e0364016840f106e0214069402d96e23c4c5be80d91c7600fc6d285d90246147409887db01b6099c040852d16f600645bb88850106001c41b822501a603f40458077010a0924792859d13ee3b240be821300aa00c4061804d005a02e403c8107070201ac1778658805b2dc45be801916ee2dec00380d300ee2214045859d02fa030c06c808513ee03f47928249086a3c4c0018431084e046c01f8da50bb2036c71d851d02621f6c1338083015a039c066802d16fa2dec00c8b77110a001c069808b00ee16740be80ad01a203340738083015e03f408d803f07de1c4c0518105039a209407784ab157218ac10d8370805b2e14282802d034e183c412806b0852063c05b80ff03e2029c27681ce805b2e147a38e3b0a5e0bf449781ef131e3cdc016404d80322ddc08d8b7b0106001c06280c7118a0df407a8069015a) (ReplayFast.packedGroup 3 0x16f2000c41b824d16e203640138b710856001c5bb800900562df44458b7901ae2dd402c8575170e00045c180510b322e04002806500c602a405681a3006e003439e4009842e2e1c0048b8116f2003c0058837000b009c5be805900022e0c02f8005000e2ddc07580f9022615d4036854f01aa03cc0c781a505f202240d88b848017003c10b8b7d16f20164004800117022e1c0028b83000e2ddc032806301321b4c41b857500e602b40e381a3006e002c006842b0e79003e0138b71001200045bc806f007a2e1c0de81a117022e0c465821716fa0164002800716ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004002000000000001000000008000000088000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004002000000000001000000008000000088000000010000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004002000000000001000000008000000088000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 91, 123, 156, 205, 218, 234] 0x40004002000000000001000000008000000088000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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

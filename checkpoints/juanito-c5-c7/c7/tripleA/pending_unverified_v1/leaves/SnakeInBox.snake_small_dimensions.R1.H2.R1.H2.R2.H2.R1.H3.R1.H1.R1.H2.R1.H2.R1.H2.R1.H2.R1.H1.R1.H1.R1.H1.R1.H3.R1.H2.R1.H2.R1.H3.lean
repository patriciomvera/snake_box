import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x60040)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x131832))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xced96242)) (.fork (leaf 0x1822fc5d83f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xb355f2bc)) (.fork (leaf 0x16a2a452825) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1298a2)) (.fork (leaf 0x1f23c4748c9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xf21dc1c837)) (.fork (leaf 0x16a2644a885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdc5b1360)) (.fork (leaf 0x1e234464851) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbf57723a)) (.fork (leaf 0x1e2304588a9) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xf7de825a)) (leaf 0x1fe3e47b8e7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(filled h 31 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 116 [120, 124, 100] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 104 [100, 120, 40] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 20 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x10a20c02803)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd5da4246)) (.fork (leaf 0x19a32462845) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb956b2d4)) (.fork (leaf 0x1762b45582b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf0dda256)) (.fork (leaf 0x1fe3c4778eb) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023c4608b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12789e)) (.fork (leaf 0x1fe37c6d85f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc6d8630a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xfcdf225c)) (leaf 0x4007f8fa1dc3785f07e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 18 4 (by decide))⟩,⟨(up h 119 [120, 117, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 111 [109, 127, 47] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 4 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x7e07c)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd2d9e244)) (.fork (leaf 0x1822f450841) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb65652c8)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xecdd2254)) (.fork (leaf 0x1f63ac718ab) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1422644a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b724c)) (.fork (leaf 0x1f236464859) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc2d7e23c)) (.fork (leaf 0x16a2cc52895) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12e8ac)) (leaf 0x4007c8f41d03605c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 9 7 (by decide))⟩,⟨(up h 96 [94, 80, 32] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 117 [113, 125, 85] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 108 [100, 124, 44] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a2344280d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd95ab248)) (.fork (leaf 0x1b63346584b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbc571238)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf45e1258)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x119802)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250)) (.fork (leaf 0x1ee3a4738e3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xcad8e240)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1005f925e)) (leaf 0x2023e4788c1)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 101 [102, 109, 37] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 3 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 115 [116, 113, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 22 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xd159b244)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xb45612c0)) (.fork (leaf 0x16e2a453827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xeadce252)) (.fork (leaf 0x1f23a4648a9) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xf21a42c849)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdd5b3364)) (.fork (leaf 0x1f23646b899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc157b2f4)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xf8dea25a)) (leaf 0x1f23dc738b7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 116 [124, 100, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 108 [107, 124, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 20 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11e21c07807)) (.fork (leaf 0x1922a444885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd214424845) (leaf 0x124818)) (.fork (leaf 0x1ca33462845) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11c888)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf1ddc3b6)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1422744c821) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe3dc024e)) (.fork (leaf 0x400708de1b8360680a0) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x120810)) (.fork (leaf 0x17e2ec5989b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xfe5f525e)) (leaf 0x2023fc7c8c1)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 18 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 14 6 (by decide))⟩,⟨(low h 112 [111, 110, 108, 104, 128, 80] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 22 3 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd45a1246)) (.fork (leaf 0x400608be1782e058040) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb7d68236)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b494))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xeedd63aa)) (.fork (leaf 0x1e23b4728cd) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15229444885)) (.fork (leaf 0x1422744d895) (leaf 0x13783e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe05b9370)) (.fork (leaf 0x1ba3344e85d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc458123c)) (.fork (leaf 0x1ea2d452895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xfbdf025c)) (leaf 0x4007c8f61e83a06c0b8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 10 3 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 118 [120, 114, 102] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 5 6 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 21 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xdb5af24a)) (.fork (leaf 0x1e2344678cd) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbdd742e6)) (.fork (leaf 0x1e22c4568a9) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0xf5de4258)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2b4528a3) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe75c738c)) (.fork (leaf 0x1e23a4738c9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x121892)) (.fork (leaf 0x17a2d45689d) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1025fd260)) (leaf 0x4e01c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 104 [103, 102, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 19 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 116 [115, 120, 100] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 23 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x105603262))) (.fork (.fork (leaf 0x18210418821) (leaf 0x122814)) (.fork (leaf 0x1822fc5b83f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11a884)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xe9dcc252)) (.fork (leaf 0x1e23a4648a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19231c24847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdcdb2362)) (.fork (leaf 0x1b235c698c7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xc057923a)) (.fork (leaf 0x1e22c454831) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0xf85e925a)) (leaf 0x1fe3e47b8b7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 116 [120, 100, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 107 [108, 105, 99] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 4 5 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11221404805)) (.fork (leaf 0x15226444887) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xd65a5246)) (.fork (leaf 0x1aa33462885) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba56d2d8)) (.fork (leaf 0x1762ac5182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256)) (.fork (leaf 0x1fe3c4778e7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc608bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xe2dbe24e)) (.fork (leaf 0x1c234450861) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc7d8830e)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x140850))) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x12f82e)) (leaf 0x4007f8fa1ec3b86f07e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 10 7 (by decide))⟩,⟨(up h 98 [102, 106, 66] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,⟨(up h 119 [120, 115, 127] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 112 [104, 80, 48] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca12422805) (leaf 0x123816)) (.fork (leaf 0x400608be1702c050040) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11b806)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xeddd4254)) (.fork (leaf 0x1e23b4758cd) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce38c33863)) (.fork (leaf 0x1b22644a889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xdfdb836e)) (.fork (leaf 0x1f23644c859) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xc3d8023c)) (.fork (leaf 0x1ea2f45a895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xfb5ef25c)) (leaf 0x4007c8f61e83605c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(low h 96 [95, 92, 88, 80, 128, 32] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 118 [117, 120, 102] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 108 [124, 76, 44] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 5 5 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 21 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1a624c29813)) (.fork (leaf 0x15a2344280d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12581a)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xbcd722e2)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf4de23c2)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb0559232)) (.fork (leaf 0x16a2a4528a3) (leaf 0x139842))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xe6dc6250)) (.fork (leaf 0x1de39c718a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xcbd90240)) (.fork (leaf 0x1822f45a8ad) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1308b0)) (leaf 0x42004)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 19 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 115 [113, 119, 83] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 7 7 (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 23 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xf3)) (.fork (leaf 0xfa1ec3685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd1d9c336)) (.fork (leaf 0x1822fc5e8a1) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb55632c4)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x126e46274))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12a824)) (.fork (leaf 0x1da3ac718ab) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1422644b895) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (.fork (leaf 0x1f23846c899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (.fork (leaf 0x1762d459833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xf95eb3d4)) (leaf 0x1f23dc5b877)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 96 [95, 94, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 117 [118, 113, 85] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 108 [112, 124, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 20 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x12223c0880f)) (.fork (leaf 0x1922a44c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd85a9248)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbbd70238)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12c828)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822844c821) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x128820)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0xff5f725e)) (leaf 0x2023fc788c1)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 4 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 3 3 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x133836))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xd4da2342)) (.fork (leaf 0x400608be1782e0580a0) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb85692d0)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12b8a6)) (.fork (leaf 0x1e23b4668ad) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe0dba372)) (.fork (leaf 0x1fe3846f8d7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc4d82302)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xfc5f125c)) (leaf 0x1fe3dc778bf)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 10 4 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 118 [120, 102, 86] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 111 [112, 107, 127] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c628c31823)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (.fork (leaf 0x1e2384688cd) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0x11d88a)) (.fork (leaf 0x1e2304588ad) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x10316d) (leaf 0x12d8aa)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2a452885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe7dc838e)) (.fork (leaf 0x1f23c4748e5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcdd94242)) (.fork (leaf 0x1822fc5d89f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1035ff260)) (leaf 0x5b036)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 104 [102, 112, 120] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 116 [114, 120, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 23 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x43)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xcf597242)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x11a804)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe95cb252)) (.fork (leaf 0x1f23c4748a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x13225442815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdcdb224a)) (.fork (leaf 0x1ba35469895) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xbfd7823a)) (.fork (leaf 0x1822c454831) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xf7de83ce)) (leaf 0x1fe3e47b8d7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 116 [120, 124, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 106 [105, 110, 74] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 4 4 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 20 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x9211404805)) (.fork (leaf 0x12e23c44887) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xd5da4346)) (.fork (leaf 0x19231442845) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1d62b45582b) (leaf 0x13c848))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf0dda3b2)) (.fork (leaf 0x1e23bc7586f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (.fork (leaf 0x1fe37c6b85f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758730c)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xfcdf23e2)) (leaf 0x4007f8fa1ec3b85f07e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 18 4 (by decide))⟩,⟨(up h 119 [120, 117, 55] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 111 [107, 127, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 21 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x7f07e)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x10960b264))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xd2d9e33a)) (.fork (leaf 0x400608bc1702c050040) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xb6d662ca)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xed5d3254)) (.fork (leaf 0x1d638c658ab) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ca38c32863)) (.fork (leaf 0x1b22844c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdfdb824c)) (.fork (leaf 0x1b23244c859) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc357f2fc)) (.fork (leaf 0x17a2d452895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xfadee25c)) (leaf 0x3e47b0f41d03605c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 9 7 (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 117 [113, 101, 85] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 108 [100, 76, 44] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 21 3 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2b446885) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd9dac248)) (.fork (leaf 0x1d63346584b) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xbc5712e0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x119882)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xe65c5250)) (.fork (leaf 0x1ee3bc738e3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xcb58f240)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x130830)) (leaf 0x2023c4708c1)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 101 [102, 117, 37] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 115 [113, 119, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x73)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd1d9c244)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xb4d622c2)) (.fork (leaf 0x1d22a453889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xeb5cf252)) (.fork (leaf 0x1de3b4758e3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2644b817) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12681c)) (.fork (leaf 0x1c236464899) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11e80c)) (.fork (leaf 0x16e2d459833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xf8dea3d2)) (leaf 0x1f23dc6b8b7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 117 [118, 119, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 108 [112, 100, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 20 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11e22c0780b)) (.fork (leaf 0x15226448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd7da8248)) (.fork (leaf 0x19a31442845) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xbb56f238)) (.fork (leaf 0x17a2b4558a5) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf25dd3b8)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2023e4788e9)) (.fork (leaf 0x1c230450899) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c124e)) (.fork (leaf 0x1d639471863) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120890)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21d42c839) (leaf 0xfedf625e)) (leaf 0x2023fc788e1)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 18 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 113 [114, 117, 49] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 22 4 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a15422805) (leaf 0xd4da2246)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb8569236)) (.fork (leaf 0x15a2ac5182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b826)) (.fork (leaf 0x1e23b4728ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822f45089d)) (.fork (leaf 0x1422744d88d) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (.fork (leaf 0x1fe3846f8db) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc4581300)) (.fork (leaf 0x16a2944a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xfbdf03de)) (leaf 0x1fe3ec5d87b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(inc h 10 4 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 118 [120, 114, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 111 [112, 109, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1422741081d)) (.fork (leaf 0x16a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdbdb024a)) (.fork (leaf 0x1e2344668c9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (.fork (leaf 0x1622b454831) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12d82a)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe7dc8250)) (.fork (leaf 0x1e23a4738a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xcd593242)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x102dfe260)) (leaf 0x5602c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 116 [115, 120, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 23 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x64048)) (.fork (leaf 0x104a07) (leaf 0x105e04262))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd0d9a244)) (.fork (leaf 0x1fe3045f89f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xb4561234)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x125643274))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xea5cd252)) (.fork (leaf 0x1e23a454869) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc216428849)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdd5b324a)) (.fork (leaf 0x1ee37c6b8d3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xf85e93d0)) (leaf 0x1fe3e47b877)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(filled h 35 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 95 [96, 79, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 116 [120, 84, 52] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 107 [105, 111, 123] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 20 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x5a09406805)) (.fork (leaf 0x15226444885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212423845) (leaf 0xd65a5348)) (.fork (leaf 0x1aa33462845) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11c808)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf15db3b4)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1822844e899) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe35bf24e)) (.fork (leaf 0x20238450861) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc8589310)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21d434839) (leaf 0x12f8ae)) (leaf 0x2023fc7c8f1)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 18 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 112 [128, 80, 48] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x670ae13c24045086)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x123896)) (.fork (leaf 0x400608be1782e050040) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11b886)) (.fork (leaf 0x1762bc568ab) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xee5d5254)) (.fork (leaf 0x1da3ac668ad) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1d638c35863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe05b924c)) (.fork (leaf 0x1c23746d8cd) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xc3d802fe)) (.fork (leaf 0x17a2d44a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xfb5ef3dc)) (leaf 0x4007c8f61e83a05c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(low h 96 [95, 94, 92, 80, 128, 32] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 118 [117, 102, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 110 [109, 112, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12589a)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbd5732e4)) (.fork (leaf 0x1822c4568a9) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf55e3258)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x15229451885) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xe75c7250)) (.fork (leaf 0x1f23c4748e7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x121812)) (.fork (leaf 0x1822f45a89d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x101dfc260)) (leaf 0x4c018)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 116 [115, 120, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 23 3 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x7c078)) (.fork (leaf 0xfa1d43685d) (leaf 0x132834))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd259d338)) (.fork (leaf 0x1822f4588a1) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb5d642c6)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13b846))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12a8a4)) (.fork (leaf 0x1de3ac718ab) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13225c4a889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xdedb624c)) (.fork (leaf 0x1f236464899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc257d23c)) (.fork (leaf 0x17a2d459895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12e82c)) (leaf 0x1fe3dc5b877)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 96 [94, 88, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 117 [119, 113, 85] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 108 [100, 124, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 2 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd8daa248)) (.fork (leaf 0x3a0680c918c31044048) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf3de0258)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1c629c528a3) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1288a0)) (.fork (leaf 0x1de3a4738e3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xca58d240)) (.fork (leaf 0x1822f45d8b5) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xffdf825e)) (leaf 0x2023e4788e1)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,⟨(low h 100 [99, 98, 104, 116, 68, 36] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 115 [116, 113, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 22 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd55a3344)) (.fork (leaf 0x19a32462885) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf05d9256)) (.fork (leaf 0x1e23b45686d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4588a9)) (.fork (leaf 0x17a2844e895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12781e)) (.fork (leaf 0x1fe3846f85f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc6585308)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xfc5f13e0)) (leaf 0x1fe3bc5f87f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 5 (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 18 3 (by decide))⟩,⟨(up h 118 [120, 86, 54] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 111 [112, 127, 47] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 6 3 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 21 6 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x820fc1c837)) (.fork (leaf 0x13a2644a815) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdc5b124a)) (.fork (leaf 0x1e234466851) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xbed7623a)) (.fork (leaf 0x1e22c456831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xf75e725a)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x129822)) (.fork (leaf 0x1e23a4728a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xce595242)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x103e00260)) (leaf 0x5d03a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 104 [102, 120, 40] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 4 2 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 20 3 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 116 [114, 120, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x84a401c88d07a2200c1be8818918f085420848c587f60ac422e82ae91870a2404683fc905f1c5c4178718918309ac189489b854a226a404c3d5081d20161d983b1100a202440c48bf8532206245ec859048208f403188bb80660fd245cc3d308de0f4245bc1c9042122d603a826907f122ce1ad881491630a1c40c48af81da03fc43048ad879a0f1c1fe81e1082522ae116828c915305b40b483f9046e1022453c28304f22062452c3fb0112027a451c1fd07b6104a450c3fb014a227e0488095102d227610f841291370a9c04988191066205a44cc14f0296204a44bc21d082522560dc839f07f5218e20088630625224e039807711230c4c200488f87e201cc200488d881e0f5423583d2911704b420348898f2a1e92412c8250dc5221e41286e0910b209436f4883904a1b72411c8230be1220641185ee90ff208c2f6487d904617aa43dc8230bd1215642a85988fe31fc42c448798fe2161a43bc7f10b0921d63f88582904320842b448739042159a438c8210ac921be410856290a7214c2ac486d90a6155a427c84f0a8121ae427853e9097212c28e48699096146a42dc85b0a0d1eb63d684fa903f207c2764847908e137a428c851099d207640e84be9037206c24c484390861222433c843090d21963cb84748ff31fe41ab881490c709b41fb48618632100242fc227045e217600d83f490af03341fe47cf831a1f3c0c847a9867a0e741d848258db2209436d48238bca208c2f34853909e151442987a8909f212c427885690a7213c42985229097216c4258508909f212c427850c90b7141442cc85907f208fc1fb4859809a0fd412183f690af147c294852e9097212c3d684fc9097212c40f84ee9097211c42584e0908f214442384d090a3132c266884990920fe4118823907ea00ec1fd4849806e00fc1fa823507f521563f888550b151fc62bf88290b01215642a88530af615bc29487f10a62148428b824d07ed1fc64108855108e212c40f884f0f5a15ec294857d0ad221342ab85430fe21344270884909de13f4286484d8ade15b42a5843b0a992126423884b103e1eb42b7856d0a86151429a85370a5e147c3f884d109c213bc27e85090a0a017412c83f88fe314dc29a856f0ada132c266805f04b60fe242ac82110aa15aa410c55f1042158242ac855109e214c2ad855d0a9615343f8850b0a461ea42a188458a6a10e429b47a98a5214c23f8c54d0a9610dc2824853909e214c287484f909e1eb427f484f909e207c278484f9096213c2714855908e2152425c8471096134a423c847103a1302423c8471036210c25684af094e12a424c848709061094242485590aa212c42788530f5a207c2a485290a62151c29b853509a6138c27884ff0a1e148c285850d0a0a13f427784e109a2132c266806104ba0fe2429c8530f5a1402429c853103e13ca429c84f10a61392427c84b109e135a425c84b103a130a425c847109612ca423c81b108e126a40dc4951036125a42ac8550a5214ca42ac855109e214c3d6881f103a211c29285270a2a145c3f884c309ae139427985010a1e13fc27884e309a613043d4849b095a12a412783f68f5312543d484968fe3212c42384b1096612a424d87f1092d215642a87ad103e214c427881d1096211c42185110a26141428084f309ca135426b84cb098612c425984a7093a00442418486909f207442784c4903b12ec40e84bc90ab1eb442a85028f5b13dc41384f890ab207c42a84f4903f13a440f84ea90ab214c42a84e690a7214c42784d909b6132c26284bb0f5a12f242ac85510a6137242ac855108a132242ac855109212e242ac855109a129242ac85510a2124a42ac7a30f421202429c845109e131a422c849108a12da424c84d1092128a426c851109a1242428c7a10f3e11fa427c845109612d2422c849108a1282424c84d1092123a426c79f0f3a11f2425c845108e127a422c849108a1232424c79d0f3611ea423c8451086122a422c79b0f3211e2421c7990f2e11da420c76f08161db241bc8370cfd20fe41b867c907b20dc33d483b906e19e241cc677106f100c33a48358012115c00548338012115400548318012114c005482f800a1144003482d800a113c003482b800a11340034829801210f40054827800a10d40034825800210cc0014823800210c40014821800210bc001481f800210b4001481d800210ac001481b800210a40014819881a101420f48178816100c20e4815880a103420d48138806102c20c48118726002a407c391001520361c7800a90170e3400548098716002a403c375001520161b9800a90070dc4005480186de002a3ffc00b06d600223fec347000d1fee1a280068ff30d0c00347f784e6002a3fac27100151fce137800a8fe3088c00147ef835a00223f6c1ab00111fae0d180088fd3068400447e7833e00223f2c19d00111f8e0cc80088fc3065c00447df82ba00123eec15b00091f6e0ac80048fb3055c00247d7828e00123eac14500091f4e0a180048fa3050400247cf827e00123e6c13b00091f2e09880008f9302ac00047c7815200023e2c07f00111f0e03e80088f8301ec00447bf80da00023dec06b00011eee02480048f73011c00247b7808a00123dac04300091ece02080048f6300ac00047af805200023d6c02700011eae01280008f53007c00047a7803a) (ReplayFast.packedGroup 6 0x213607c830b07f9207615683fa90a30fec14c82b2904314a4296485590aa1fc63f888211096216c3d6881f108e214440e881b095612a4253822f07ed2086410884f0a5214b2410c8210af221cc2bb884d0aa5206e40d884310ca11cc23888670906108424248219042214c43585370a6a21b42a584390a9926064c083fb0bea0aec2f949818be625742fa497f92fe0ffc4c084010cb603d432c497f92fe104c32d83090cb1260632d89390cb125fe32d89350cb120ae37c882b0df525f64be83f90e4605bc390497d8e46233c390497b8e8a20c43a349798ea60e1c3a848358eae20d43ac47fd8ffa0ffc208878311461e023fec783124a1e024b6c96d082125463bb877912a2247e48f841292a325443fe840e92ef1a04190868292eb09ec14648e983ee11040f74827904e0fea3d9c27b055a0adc15d894b82121002413c2b712151f6616580bb07f91ff63bb81d90ef124663c6878e9017202c4068913076a117c1dd49518eee22b43bc496d8ee223f43b9496581d20ffa407c80b101a203c48983b508be0eea489c1371225256e1da845f0775203e407880d1016256c4b2829f05ca0bbc17983f912da01dc0c683fb12a224641c1840e9233054c1c2840692a31004208819107720eec4ae8109020e10fc1fe895111fa23fc10a81b704321024209893f06760f14203895f081d2546208818d12a2101c48c833b03d610240db88fe92a3257c0aa891692e30e0c1dc49598a2a092c28b49298432104a4b2c95b1016203440783ff12ca01e4188892905520fec4ae895908be0eec19d8341081210441fd8169036e0424083818d12e2103c0f5821092b324a415483fb12b225944a8895b10162034408880f106a1ff4203496b8b360a242ce47fd87f62574188807907fe042407980f101ea03bc4b88413127e103c3fe891f02a6117c1dd8139031a063c4b5896d0fb205fc1b083f904c60984208816902ca10244098335104e2054192832707ea252c0da820d041e07dc0d38817010202fc00780a701c600c401687b3082a0084474494b87f6252c0524973870e0ee24b4c16102ce204a4b5c17d12d524a6405880d076a24a41dc896912b6259403c84070706103c0a9818d12da097c1fc497181e603b407a841307fa0f1449f496f81ae0e0c20749658802116c1fc896d12c9222e09584231115251e40e88508f6b047c40b49658802116c1fc8077061e256c4b2496387f200cc4b1493f87c6104a4afc15303192596405880d1252101c3e6818d02a6103c1c183b88f9f1a04195868292a71a3c348811d024a10524a8c3ff12b6202c406880f12a2100403c89530216042416287cf07f625644b28969077224a41c38383080e103c06a815307fa06340c7841102ca257c49f894912ad257e20781fb0416104c4af891f03ed25b60b684108f9f0b14407880d07fe254c40582a305560be420887cf12d20ed23e7c3f902da06343e7896d080e1ed40a7840f128e0fda3dac3f907fe25143da496d87f205b41ff814d12c21ed603380e501d608043da881292d705240c747cd92d20ed24a8c95b08b60c3c18683f900ee254417a83fa92a3203c406895107fe1f340fd84108f9b25643e6880f101a25441fc83ff1016039449f83b5125225a42038961031e06340b389488f9b203440583b50f9a0bd41fd47cd901a202c4b4880f12a20ffc22183f912b210440b68215032206343e787cd1292251403387b501c525a609c8929080d259e1238249102925962008953021225741da4963809623da4b0c149029a25124afc3e50825257605882c30801256e1b28367101620344ad845f0775256e1b28367101620341da4959854e025c1ff495788260f8423183e492ab0cdc204495381e603d44a8c3e10825253e47b804b07e924ce20882130432064249cc939126525360e5841092970fec21380a2929305dc0bd8812928f08b41c4828c928b015402c88129287103c1a688ad07a925061ce833d076924fe1ff80e50f7603a249ec2af055a2034453493b8426104249cc0ff06020ffa49bc26702da23da49ac0fb02021004499c30507f924c601e8062925f057c0bb8194925b0bbc17f8316923f247c1e783fc92570fe401a806492530ee423383b4924f023c40b4905912a06dc48283b0924b24941028412924b0f6c208820307fd248e2078383115a0f5a48ec91d08462172490c3d7081d247e45681df081d24761fa87b30f72005248dc7b30f72217c1fb4919881e0d4447c491787a2103a48ac8f511da2272489c33f0811244606583fc921f0e1c1c1890d83e2103a485c27b0559242607383fe916f22dc2084907909200d44758408920b0cf42044903810602141fa82270519240620983e9078a0c0c1f148ff82da084247ec1cd077e103a47dc409026a043c09748f9881e0e041e848f780c60fe247ac3a507422062458c285116123ce20083f311e30af418948ef81e6042a476c3a707462062475c3fb073a0af415648e9802e0fd2471c8e30e0d239e471870891cb238c38548e191c21d3a471c703105a1c12470c74b10661d32417c82f0e35237e417871c91bb20bc38f48db8e56060c39648d9905a204a46bc83103352356208813d042a1f7c40948d385820ec2468c0cf07f9233e1ac841102e61022466c82b039204f245fc3fb055a0ad440588be9197084420848c983f6)) (q (ReplayFast.packedGroup 6 0x28b62de80970b7528ae4ae83fa917b22f411e83f894530a9c15288189117222c2034a27926a104a512c5bd133616ea4f6c105112122ee11e824111760fe23ecc6010fb2180a432c2fd060e2192500c3ff012202dc50048b386ba22ca3f5c051009e204a493c9130761230e46189268fcb023c3f287eb051e08bc4f64a2381161052510c53700b614d250fc69102461a3a3e0c7c1124d2406209840f07e20f1448083af124120ce1d48832942f285c1dc48eb929e23aa3edc18d03221f6c44c4a15942a099c1fc8a1f04820fd44838859126d287e136826707f205b417a88bd07f528761c288aa940f1cac503872c927f206447a893e91a3103c1a788f8927f0f0449f4a0786c6281a3ebc7d711a1286e113898894331d941d48762942f11a41d9495f92be101a50ac26704da0fe40b6827b117a0fea507c961141d284e0c984470321284619d8408941f1f340c64a0d87da23d41da48d991b22052402c805124127fe3dd87b713fd282e1cb829f1189279e1ff89251302279a504c1131025281e1b088148f5f1ebc0068414940b1f6c409481f8d6e0cc435a49bd8d3a1a6441789bc908f25240c947ad86ee0f041ec49bd8d5a1aa435f86bb11be237437686eb137a267439d88e693030bec1818864938f07e40ff841305fe0ffa4f3c2c713cd26ee0ee898e9373252444c819290731a1434a49c1938220e24e1c6111385271630889c490f721ec302499f8b5e16fa4bfc5af0b85216e2c8859e90eb16442d1486f90de21d240dc81b10b521a640d88689097206c42549a9903626a2427c2070379212e425884e9353212c29d486990d226a242dc85b0a7126a642d853c8ffb1ff43c449518ece254241ac8350ec1239e4738760934b26944d449bd934a1cd2472c8e50e6920963628824905f1b0c41749ab8d421ac2410c69f0d6126b635086b2906f20dc34649b3936626b24d0c9a1135921ce306861a9047173441148e18b9a238242ac8550b7121ae4358872909f213c410485b90b614aa471c78b0f1d269e4d388e29353269c39b499d934e1cc2415c82b0e5d238e415873290b7216c28c484b90b6212a3fec77f0ff925463b58950906b1d0441a48e78e7e20d24d2c6f11349239637789a4904b1b5c412482f8daa2092443c6d3110d237e3688886910b1b3c44248dd8d9a2212441c6cb110520de3398836907f19c441f483d8cde20f241dc66d107520e63358838935b192c4d649af8c9226ba4d8c647136125f632289b0937f190c4df49a38c8226fa4e0c63f138126ce31689b2934318ac4d949b58c5226d24dbc627136d270e31289c292f7188c4e149c58c422712411c5e1104523862f188229103177c44049798bba220243fc5db10fd25b62ec887e90fb175c43e49478baa21f243dc5d310f521e62ba887890ef15cc43b48758ae221d2439c55510e520862a9887290e31544438486f8a9e21ba425c84b104121a643488209037206c4a348898f222222420c793111125464a8884112d920d641a897911c21d0c4bd49a5934a26824d3c9a7134520ae415897c934b269446e49a7934e237a415c82b105d26964d28714934f269c389482b90561c424d2c9a511c9269e4d388e6905720ac47149a58dee26924d3c6f5134d20ae379882a935b26b44ce49af935e26a24d8c9b1135526fe4df89bc938327044bf48239046267a440c881137121fe43f89ba90fb21f44e3487b90f6260242dc85b0f5a211c40f498d82aa26342034a0391fa10423d9c7b307f524de1368936927b24f41fd48039006103a3fbc7f707f5253e11b894e91ff23fc20849078066241a496c92d08012306460840091d323a42074a0181d60ffa4ffc0c907f927f610d841293f70c5c20049f985660fea4fbc2af07f527d618d840093e70c5420049f185d60ffa4f7c0a107f527b6095840693d707bc20749e9802a0fd24f3c2ed07fd279617183fc93c70b841fe49e18442104a418c83106d9277e05283fa93bb07dc20749db83ea103a45cc8b9081d27661e9840e93af041c20049d5821610024e9c2b507f5274603383f8939f01941fc49cd80320fd24e5c01307e927261978406923f0cb42034807901a201a44dc09911351fde041809e9147103c1de837d1241249649288a307fd201e40387f6915b22b448f48339066069240dc81b095526064c085f6938f26042fc49c58c5e18c24e1c62f0c652706326864e937f1934328497f92fe19724dec97f0cbd20ae41586fc92fb25f439249bb930217ea4dcc9810bf926de3178634936b18bc31b49b38c5e18e24d8c64d0ca526be3268654935b193432b49ab92fe19824d4c97f0cc5269e41586fe934b20ac38049a392fa1c9a4d0c97d0e5125ee4bd874892f325e43aa4835906a1d6a4cfc9810bfd26764bf86648ffb1ff43c247f18fe2165a4b6c96d0ee925464a8877a90ab21542d5499b85460a6c40c48ad83b222b42074999837e070440b499787f600f40db809e932b2514073499391fa072c1e8499187f2058c02c8066914b09f413d83f507f600cc452498f83e6103a3f9c28f0fe60a324c6c35307ed234e1c188d2931725741c183b093130e0c4c3c2c10519253e1fc88490466253a4c2c0a307f51fde3fb8818930707fc40b486d84fa09ec14083f507f600cc050485380660fea433c8b10529219620981fb07fd210e204803911f5) (q (ReplayFast.packedGroup 6 0x248c3d888af07fe0c041608383063a218413383f902da2534473818c915f0b044574923839623f44f680c30182248c48849ed93da101c0e588fd11a20fda3dfc3f902da27443ee819293db27b43df81cb11fa24244904a35912a24ea484c40f05820e0c48b83f704d6099c4c683f902da0634493893a926b05b40c6492185820b5c18e892113da24d418187bf05f6030448483ff0396103c47e8a3507ee0d341c18916946b0fdc2098a3514b6284a51ac1d102f6251411e83f894b705b452d492185ae22424f6c1cb05ae1efc47e840f13da0f141c1892093db103c3d888b513da0b044918383063a227449082df052628d413d827504fe0fd41fd88ed1052285c3fb84088fbb1f743e987b68f7f1efc20381cb11fa103c51788f88f7f072c20782d70f7e27b43d888b50416082406180c1018a073c47e8847144e24041fe82c1063a271c17f83ff11d60e0c49189171242215c51783c107ba230c1fb8293146a09ec13a827f07ea0fec450881910861f941ca87fa920324944c089010639289e42381cb081e0b5c3df89ed116a082406288fd03f6289c1ff8981078a279c18e88a312420af41bb8a28908f0b5c3df88b50826289c4c082c1063927b645a8a2b13d9289e1fe81f90396103c16b87bf0f62030c06081cf11fa0b041c1892310ae230c16d82928f6321e43d88a2691d7072c20788fd131a0e0c48b47bf87ee082c45e83fb0396103c47e820b11a2101c16b827b0f7e23ac1a6898d08121fbe09a818c8f7f103c47e8383122d257e489833d0676257a3d8c103116a0fa4496887907fe0c2c07f83fc90f322d408189fa93c70e045084a318826238c50c8a30940b054c203822d07ed284644a8a1092d323cc1fd48cf919e25a41fc47d18fa2281252bc6a514ae1a8a473c91307611fce3dd8910949b10440db8169119529061468a1d1481247e15e83fa9377103c0a589ba91530fec454881c916b22d41fb49cd912a2732515c2bf1455266e4cd891e910b0cf44c54a419482101a4e6c33d11a5284650883b08fe31fc42db484b909627324b4c175082122d613688b5080123ae47583fa94b708f41fc48ef91de1002404c809081d260e4c1840090d721ac1fc4a5994b2103a493c895124d1eb61f387ac9417282c1fd4a3d857e28f24adc76912b625441f38a5a923f0ffc07981fb12c91fee19f83b6939327243fd891e91231004160889092ef29544bb8408929f253c4b4818d032205dc44c4887910e269437588dd110a293435c480987860d24404498387e223c23dbc7b710251f9e2d685b08fd31fa43f3889c94030ffc409894501722424500898290ef21dc3f9499d8b7a0a842dd49a58dda26944ce88e6945f0d3c1fb4a5594aa28bc1fa48e78e76239a3ecc6010c061f6416683fe93cb0ff44f2846313c521d6461859a942306dc508494f829605ec0c748a99152253a40dc16b11ed208e17d82ff07fa075c209485385ee0bd442983f8934f0854208484d92260cf40c6495d92ba21344d349bd909a25744de485590aa208a470c85511c1292e525881a90d3292c43448ff91fe21d2425c84b10f126a652589a8934b25744d2485b91fe216a473c84d11cd23964ae88e4933b25744ce47f391fe164a4e6c8ff0b291fc63f885a88f871f0c4e6492987de0fc41f381931252275252fc407063e297a414c1b907712016207834907962232481c29d052e105a435c03502e223da422c6b706661ad242ac7f10b5a2152425ca4b109615342a5884510d529363638a4d0d912576386898d0e1d21363af88950eb91fc63f888ff8b1a0a042c74a4b87ee12a411784a690d726a44354a2f945e292c2034a459092291249fc44913b5253642c83f7112a25341ce8411081224fc0e588fd081e234420388ff0706245a47fc34d06aa277a4a6c94d112a23fa4a6c3f7129a21341fd80af12ba02b444a840f14060e0c4688923122e240c203834d06aa277c20484690732285c2088805039e07440b688290fe624ec509818d045e089c09983f5006601a44f789cb10be246c3d887bf0fde049c0948847082a205c20987a71065269e4d388350e761cf439c8a3f10551fae28a87eb0a2d265e400881892df1a0408b8682932b26541ff47ab91ee1eac4e8493f882205c446549938c7a038431d4a41845e089c1fa810f1395213644a8411109a072c520484d87ee103c2088895109a29044c98383081d2906208816d1195225644a8410909b2134207834d06aa0d3c20389df08120e741ca83991482104447f83f502da23f449d8193124a24fc4b780d112420ff411388b10792265c148493f94820fd44eb810d126a086449f82771435277e09a816b031928a651489de909b10440e588fe927f24fc2094997850209dc4cb8819072a102249ac9351099297e114891e94bb0bbc1ff493182e224c23fbc3fb00721fda52dc77d0ff929660d381d3121928ce1ff80b71465295e34884450d1d295634081190d05294e07b89d494a3181c3094a4f870e27aa526c6b708961ad2525c68106461a0a524c37b06fe2062523c69102421a3a522c26511ed290e14a828d06fe22c2520c3fb00661fda51fc72b06be1cb251ec849013a2072426c84d082528ee395872d02f205f44094a398eca26643b14a37882603cc1ff4a35852611641474a3381222592518c9510ff928be34081110d05) (ReplayFast.packedGroup 6 0x1b1c2e4881f12f2182c30c889f0e72212c47087d912ce25dc333892d0c7a183c43989b3106e26a443888770b4e0ffc51685ad058216cc4f98a1d0b8a0c0c20386a507fa187c5238a330fd621d44da8821102e292c2d089af023e21bc2d8883f1116216c34587cd14a20f7c518489f905a0ffc1fa8859067a22cc0c587f906d20d2c203888b023e227c40b896501021f1442e4a57909222ec41349bd84820fd411e8859137a10440b68a5700e6221447b885302da28d4424882690030ed440083b094af10440b689bd04820fd411e8859146a295c1f6846107e2231c20781c90fba212442988bb104d1f76209816d126e273c4a683ff05de266c4fa889705f625243ee87f294af295c208816d146a26f412083f5047a21644d2840f141a212442988bb120e0fec13c82d9057a260c4688863118a094c20389d1100620345058a0f07fd28364d28411137a216449b889105a60b5446749a594ae10440b68a35137a09041fa823d10b2269442488531176241c1fd828304f20af44318861118a257c506894f07fe208c48a83b4929f104c0b689d1132201544a68899129e0724466880b042e044c453892706f2101a506c16d12be0af413c82831419269620889bd10b224dc44888e10fe2212c4b387d912ee295c42c823d082205b429489cf137a24dc51a86670e72153412083f5048a08ec17782d705ea0ffc31e860f07f617443c3893b118e1f8c510805900aa21cc45f8a2d036e07244d4889914761724363894d102621c44bc882d10ee182c40a85a70c32207c4d98837058227cc18183fd0c3e28cc0ee87eb136a205c52589af10de20fc47f87e70d1616d42e389f70b8218244a386170c0e26dc309897d12f620f44d1868910761a7434389ad134a25cc0f489e3080e047c445891311a525ce3b488890efa243451883df12e5233e20789890706245e12a8916929b104c02a894c94af26f412083f5047a08ec42c83f314ae233c3fc841112d201cc4428a35148a043447b83fb1456214c3d489411003200449e4969905a10441f9826b047a21644b488f7139e061c4d38a0313f6250c404889693f707244a283ff05de24b44fd8823112d295e4de83f3067a09041fa823d10b2295c208807302da2214086886b146a23dc1fd8a2b1092214c4838955118a207414188110f52265c4a04a57937a0fcc135833d047a091411d885912d210440b688f7031606240c38a57081e0d341b488b3112e250c50188c694af25a442c823d139e09ac1f9824107ea091411d8a5705de0b4c1ff89a7039225144c38369116624a42094987869a0d2c12a898703c61f544454987921a0e1c4c34a5784d60fcc44848f385ea23ca4b4c26b04820fd442988bb12d126f6200807313a91f8e46387e312751ffe1fa87ff04fe20c45218a1d0652101c01189ca900b20b440281c9128924ae0b8892a934b23f434e86990d5e1afc46f8825134a26f43758a5713d91f0614087c105820a4a3ebc7d710ad21d643a859c910f23f44434a25945a28941fd49c19096259c3ec897711fa16942d985c512da182430b89b710d221c443b85a10b6217044a386070c2625ec4d8883d0d120ffc31e8a211346292c41d886f0d0e216c34c899f0d5221ec36089c5104a270441c86a7110f1af44434a5592b21fac1fe48e18fe2238452a83ff10aa26742e84a558fe2238442a8a2d0b9d1fc642585ad0fe125de4bb840714aa1f3c20448e18b9223824c6c3fb131a06dc208498d82d6232646484109097212c4b3c56f116a15b2422c37f103e21144b38a491162263248dc023123628244e547bf91fa1a9434e86ad080e1f64307882f137a1a1c35f883b11be268c4d2897b0dd6184c46e86070d76251c35485c10d2e16f42dd8a1f0f7d28e63b28763147207140e180810f5e217a528c8fd0fb2183c2e0887f0c12185c4db897d107a1a244de86871076268c4cf897b10fa29423e7c7cf12de0fd24c6c2c913c92216039816d117927de4b6887f0b9e28b42e047f58fea27da4a6c0591292204c494c1d5112d236602b88d893ef0fe420883f711560fec039816d11791fd611e83f691570e1415c827b1155207640e87f513ed23f637389130dc9266e200882313e9275e51582bd13ad27b634988dd0d561aea529ca5307f227b4200807314a627b40e580c3018e266c47e8929081e28ac4ea8401129a0fe4442898d02da0fdc0c687ef122610241ce827b070622a41d882f107ce28da442c34d07ed24a60e589290801253620083fb12530fe44988409081e24a44a688851316244c4c6893492530fe44c6816d125223dc04d893a91fb266c52983f913da072c20780c30182031c47e888d07f624c42048383122e22e41f7841302da275447b896301360fd4499893b122608645098a5e911b09ec1fc8401081e22341c187ad1172104c477816d07fe23dc178809d07f628ac1fc816d11ee212451e839b13a5266e4f680c313ad1fbe1a6898d069e101c0b487ee94a708f41fb47ad88021eb41e48a53082522fe0d881ff1275274e1fd89d3117e266a529ca5307f927b60e5840f07e227b23dfc093102d27a61fe885711860a4a42ec85d084627a24f6c1cb081e23f44f68383122d27b616b81cb03a2031c1fb89ed0f7e0b04449823d07f11efe20783f7069a26343df823d07ed27b60e5840f069a26344f683fd05ae)))) (q (q (ReplayFast.packedGroup 6 0x1cc20088b503f60ffc17789f51302266c4e783fd03f607e43ef816d04820fd4122823b14b20b4443688cb131e276c0da8a0511320e1c14788c313fd21b61ff87df124a072443689f104ae236252cc3fd143a101c0a98a59127e235c48788171406072c4f480bd05b924b612083f5125a212445d83fb073a224c208816d12be275c4208251142a10044a580d514560ff446287b304f6203c521484191c2212c3f889670fb225dc12083f514a624b445d83fb073a224c208816d12be275c42c823d13a2264c49285cf109221042a68245047623d4200866912961fd406a80d7145614a42d684070d4a0ff430e860f0f6609ec0a9895912d621cc16782d505e221a42d289a10f0e0ffc43885b3106e28840fd80df10ee172c52584130b7616844bc886f140e17142d8860b10b625b42e08619133e18244a389b510f6185c30389af0c2a27144e189b7107e26fc4d8868b107620f44d586870d121a6434e86af11661ce44e08a318ed20ec451883830ef922ce209805507fa216445989570742290c127825513ca0da414588b10ff220c44168805022e235247ac8bb07f609041fa88f510a623c24ebc3fb109227544eb8853100124b65298411125a27bc39c88e10fe2259c42587d912ee216411e816d11ee224c2e883fb0a5201cc3338401139e264c3ef88b51082153412083f5048a08ec44882c105ae0b4c16a82ef13e6183c3c383ff1302271c4398a21145a07ec02a83fd0c3e26844d485c908262264220883710e225e450385ad143a21dc30584070d4a169c30c88d70b6626d443a85c5135e25b441f86090d16185c4d589b712fa20f4344869d0d5a22dc44a82090ed227741c1897113120f7412a83d893bb16b43be89dd14620e1c4e0828d049e145a45bc6a507fe0fec51687870ba2232c45b81ed14aa1df44e08769146127be4968859047a10440b688f7112601cc529818b03120fec2008859047a23dc45a89cf04820fd444882c105a60bbc4f983ff1302271c06f83fd143a101c46b89ef041224141c389cd11d127be20383fb119622dc4f781e7128a02043da888a925b1044529892d10b208f40b688f711260fec0398401116a224417787d6912701cc20082f5057a224a3ebc859047a05b44e787df07fe015444c80df01ba07fc47b8073080222d412083f5048a224416082f505a627cc4c083fd0fae08240da89eb0706278c49389e9080e06540ee87d1022623524f5c1b507fe015444c816d131e27ac4dd81db070e280446a8a110226101a3ebc3fd119622dc4f781c7128a1f5c0ee890f0f8124b642c823d082205b447b8073080222d4529818b031224b420981fb07fe0bbc448492d90b208f447b88b5139e24b41ff823b048a22cc20088f307f609041fa889105820b4c4c389cd149d261e19e88cb116e261c4a24a4f8412293c4824987905a261c3fc83689413282446a499987ea07140e1899901021ebc42e47ff87ea0a4c1db8285133223b404087fe90db104450181cb04120b7413f8411119621b40e3889a919b0544466490387f60bc4112822b04f6240c4fc493f927e263a529c24107ea08f442c8a53080224740398907005e22ec01a83fb073a26f420783e708d610440b6894b118e24ec3f18a2b140625d412a89d9115a22743f687c7037602cc42780b4937b238442587f112ce1f644bb8859048208ec122823d137a294c48e890711760fec1ce83f5006a1b1c2e78849080201cc334854d0fea035406b85291112252c2d684070d4a0ff430e860f14561ecc0a9895912d621cc16a82f110d21694208878707fe18f443885b302da28844c889a110ee172c46389d1149620dc2d0897903da07244028055128a21bc2d8860b0efa253440a87691476291c42d85c70c320fac236881f104226d439c818d13721fec4d78a3106f60dfc41f8a250d162942483c40100e623dc0b68410922f1da44a8486783a6069c4ee48d7838e06a408a81b5010e235a48eca53080208f442c8073123a103c4a58a2b0706219c47b88bd146a21241fd87b312ea0b5448b486782da104248eca53080201cc4de823d10b203544a583fd1456247442488bb07f60e7413d87b3118a0b3c178841107fe05b44e8895f118e07244a683b1076a0dfc1d0880710ce093c4f2491d94a61004039823d10b223dc0b684108f730fd43dc891c919b044c4664a5384820fd411e8859082205b45298073110a23dc1fd885304f6241a529ca53082209041fa8859112e295c45d890704f60fea52bc40f07e224dc448489794a6103c1f882d305aa233a529c9bd04820fd411e885914a60fb4230841102da23d451a893b118e1f8c0e481e5113a1fb444b885314ad225e20988970302252444e87cb02da24dc47b89cf00e2253402983ff05de27d417d83fd13fe1fa43e48a23102d294e12083f5047a2164208816d146a23d4529889f1092214c45d8826913f05b449b89cf118e07244a683ff05de224247ac16d04820fd411e885900e6221447b83fb10a609ec4834a53882205b451a824107ea294c42988bb120e22441fd828304f222d415e88f512be0ed2529c7f10fb210440b689bd146a231c529860f03da1df40f381eb03921f8c49d8787048a08ec5038889047a153412083f510b224dc47b89cf125a22441ff82f505a614a4510894500b20fec2e8882d117e06dc51688150ed2) (ReplayFast.packedGroup 6 0x224c1fd8931126e100416089f514a60bec209898d07fd224e20888a5145a102412083f5047a216420082bd006a05c4449892b126e27d44c082fb118e25341ff48a5945a10242088171080209041fa8035047a21644528a2b11560b4c17a83fb036e23ec50e840691572164120823d145a10444528a2b08120fd4455841314a621aa455c859048208ec122823d145a10444528a2b081205c41fa803511560fec0db892b11f6101c50e8885149a24ec168886c915722ac1fe4a53880222d45298862914b0ff4204817108020fd401a82c1114a0fec449841305ea22ae20082c111560fcc46048a5881205c401a81b7114a23ec43c48ab83ae1004160840902e20fd401a88ab04f6101c47d8153021e04d446681b3035e06dc4ef892f032a22d40bd89f5112a0e1c0d3828d1482205c01187c2912b225448688e901a6280c10489f91329224e20083ed112623da4cac3ff132a02e4409488582da2322529c46513e925360e4894c93f327e417382dc945b08f442c8a2d14a601cc208816d110a23dc1fd8849073a242a43cca1d080d294e5168a53080224e4208816d10f2118450a89f490f3100449c887910c222f448f4a2d84820fd442c823d0476091452982d705a60b545168073082205b447b88530cd222141fd82f10c7a0ffc076861d0c1e173c4e880d90b761fc44bc88450c3226d44d7883f0fb60ff406d88c7100a205440f88e1134220dc2a68a21135221c44b380f30826281c44488e301de1e1c1ce87bd005e21ac36387ab0b5a22ac15c84070d4a25844a9884d12d6257c2d085b30b6220842e289f70b8220bc42d89470c2e266c4db861312fa25ec41e89a30d361fec41d86ad0d2e294435f86a90d26237c35d86a713aa237435c88fd0fea220c4d5895d14622864236895a94631e1c5188888945b183c470854d07ea1004333893910a60bd417784110f0e0fec2e883ff0c7a05b449b8a21145a23dc4e789a90fe2016406d805510e225e42948967108a212c30c89b3106e0b044f9888f07e60fb4207877d0e72104c44c88db01fa232444488bf146a269c3f183fd0c3a06dc48c81c9100a25644da86c70ffa25144a48815149626bc0ea819513c2207c437883f122623fc3ed85b50b8a25b442d8617136e25f441e87fb0d3a26b43b485ad0ffe28742d883ad0eca25dc4a8490b92160fea529c23d10b2294c496840f082205b446883e7111e104c47b88bd03f621241fd83ff073a0bc43d948d1882205b411e885911a21f7c1fd839d112623dc42487b28fbf2344208816d110a22f420082c110c52346208816d125a103c11e885905aa234420387df07f60e7444982f505e227441ff896112962134515838307611f7e16a82d3110a233c200490b8572242a496c92d0fbe212445d83fb073a1efc039882708011efe49687df109222ec1fd839d0f6525de4bb87be92cf259c43b486f92ce21ba47ec8fd11c920de4bb883691c323843ec887293371f643034a5192ee1a1a4d5c8fd0dd11fc63f885c89097212c2d3485b8fb21822422c7d90c151fee4bb86888fb725dc34547f591fa1baa4eac8fd0dd9257e42585a4925b23843f8884b0fb2259c4bb892d0fbe22ec1fd839d082222240b6878704820fd401a86c70b9e294c11e854d048a08ec42c82d705ea0bc430784010cd20ffc31e887300e628840fd895f13a227544a589a90826238c02a80df0fea0354515887114320fac503846d0fb616ec29485ad0d4a0ff430e88770e721fec2e4895912d626842d385a112b621144bc8a4b106e16cc2d8860b10de171430c885b136a26bc41f868b135629423efc92d14a609041fa823d048a2164208816d11ee273c45a8073111e1f7c20083ed08c2104c0fc81fb07fe0bbc4cd89f5130221941fe8a5907f60e74455827b080e27e44288153053e0b9c5248a05051a0a4c46588e912061f8419c88c3076e27fc1d58a0902f627f252cc859047a10440b688f700e61004529892d08c222d41f6841303f60ffc17789f513020ff452c899b03f2236c1f985290cce273c3ef888f00de01c44928245047609044c988cb112a06d4433828104ea0b4413f87b9030a054c4fe840711da0cec1c283b68f73232c44a83fd07fe104c1fa88e9070e1ee4203833b045a0edc14788ed1186201c4fe89ff13e205ec4a4825711aa205408d89c88f73232c44a841307ea1ee4504817b032a27f44cc87fa90cf0fd450e840702a6219c4748817070e020414680231236272c0bd81290329264e470884b0fe2259c3ec89770c3e216411e89cf13260ff4069860f10e6268441b85ad082607ec1ff88f70f0e223c3be888912321ff40fc87390fbe153412083f5048a08ec0e381c910da21d452a82d105ce0ba42d28869143a16f429b85b310e2101c35285c91496171443b886f1102168442d87e70c1625fc4cf861910fe21f44da86090c0e26bc30b8613107e26dc4bd868b12fa268c4d5883d10761a24343869d0d321ab435486c1104a28e444386a70d26287c5238817102602043dc4a3994720eb43b289169473104c1468a390ed2254252cc859047a10440b688f700e61004529892d08c222d41f6841303f60ffc17789f51302266c0fc89cf0fbe223c52c83fb073a0fec13d89f910a20a7c1738a49140a232c4c789db0fc222643dd89e8940b280c0e582dc94b3216411e816d11ee)) (q (ReplayFast.packedGroup 3 0x28b42048035047a21641f684610822104c0b8893707f606dc45a88c914ba27d249bc401082228b42048461114a24e412083f5006a216417a893713e9229612083f5145a102401a823d10b2206c5168409082205c4452824107ea00d411e8859080222d444882d305ea0fec0db82c1143a23ec203489188020fc444848b5916a23da40dc073103523de0b588f6914b229412083f5145a102401a823d10b210440b8807311ed229612083f5145a102401a823d10b210042088171114a224c17782f5125624dc1ff83fb036e24ec0fd898101be104c4c28a2b07da27ca449c8a5145a1024208840104820fd401a823d10b2) (q (ReplayFast.packedGroup 2 0xfd45168409006a22d440d8400916b22d416a82d3114a103c1f888ce916b09041fa8a2d081200d411e885910362294207824107ea28b42048035047a216445a8890914b09041fa8a2d081200d411e88591036229412083f5145a102401a823d10b2100449c8937116a0b044f94937914a100449c824107ea) (ReplayFast.packedGroup 0 0x1fb823d07f20fdc42c8241047a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000000000000012002000020000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000000000000012002000020000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000000000000012002000020000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 149, 169, 181, 184, 241, 252] 0x1002000000000000012002000020000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ false
    have hv : Q7.OrbitH7.ext p d 74 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c22844e891) (leaf 0x2b3))) (.fork (.fork (leaf 0x10915f) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14968b514)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc9d8c240)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x1005f93f0)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c868)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xb9d6c236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x125643484)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xf25dd256)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1566a5290)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd8daa248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13f677282)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10c611266)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x151872)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 22 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11de34270)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea5cd252)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14ee9628c)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd1d9c244)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x106605262)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x1696cb594)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc2d7e23c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12d653278)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12e8ac)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15deb4294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdedb624c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x144e82286)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11161b268)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1816fb2a8)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3946a8c5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1378be)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe6dc638a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14c69128a)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcdd94242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13766727e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1035ff260)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x165ec4586)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11d88a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12d82a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x159eac556)) (leaf 0x2023fc7d8ef)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdc5b124a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x141e7c4f6)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10e615428)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1be2fc5089f) (leaf 0x17a6ed2a4)) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 79 [80, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xb5d64234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x121e3c272)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d53a8)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15269d28e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd55a3246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be704de)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x109e0c264)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x16f6d729e)) (leaf 0x7e0ec1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13e84c)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12f82e)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1606b9296)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x144858)) (leaf 0x1f63cc718d3))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1e635c69853)) (.fork (.fork (leaf 0x1822844f899) (leaf 0x1568fc)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1c629451883) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe5dc4250)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1458da)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xcbd9031e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13f8ce)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0x1025fd260)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2582)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbcd722e2)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13b846)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf45e1258)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x16228448889) (leaf 0x149862)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12589a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x140e7a284)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10d613424)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x14227c4b88f) (leaf 0x1776e72a2)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(prev h 51 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 79 [80, 75, 71] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11a804)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11fe38270)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12a8a4)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x15069928c)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x123816)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x1328b4)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x16c6d129c)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc4581300)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb6294)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdfdb836e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x145e84286)) (leaf 0x1f63dc798d3))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13583a)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x14227c4e891) (leaf 0x184f022aa)) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 80 [79, 78, 72] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728e3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11be3026e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x129822)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14d69328a)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x122814)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13866927e)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x1318b2)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x1686c9590)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xc0d7a2f2)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13c8c8)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14a864)) (leaf 0x2023fc7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b324a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x142e7e4fa)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x110619268)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1be2fc4f88f) (leaf 0x17def42a6)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 41 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 79 [71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb7d68236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13a844)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x11318f) (leaf 0x1546a128e)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x124818)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de74282)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10ae0e264)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1508f0)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13365f4bc)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfedf63ea)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x161ebc296)) (leaf 0x6b056)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x148689510)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x114e22442)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1822844e899) (leaf 0x1578fe)) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(bitC h 6 1 3 (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 42 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x15629451883) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11762726c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x128820)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xcad8e240)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x134e624c2)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1308b0)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1646c1580)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xbbd702de)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x126645274)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x12c8a8)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1576a7290)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd9dac248)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x142854)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 4 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb2d5e2ba)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xeb5cf252)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14f69752c)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd259d338)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x107607262)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x14e8ec)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xc357f2fc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d84a)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xfb5ef25c)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5294)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x145683286)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x111e1c268)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15587a)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 45 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c6a8d3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11ae2e26e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe7dc8250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xced96242)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x137e6827e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x103e003fe)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x14d8ea)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xbfd782ee)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12a64d276)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf75e725a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x15aeae292)) (leaf 0x2023fc7d8bf)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdcdb224a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14267d4f8)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1348b8)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1be27c4d88f) (leaf 0x153876)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xb6d66234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x122e3e272)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b826)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x10d18f) (leaf 0x15369f28e)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd5da4346)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1418d2)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10a60d264)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x13a2544681d) (leaf 0x1706d929e)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x132e5e27c)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfe5f525e)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x160eba572)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x147e88288)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114621440)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x14227c4c821) (leaf 0x188f0a2ac)) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 78 [74, 70, 14] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 4 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 80 [79, 76, 16] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c629c51883) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xe65c5388)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14be9028a)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x121892)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x136e6627e)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe260)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x1656c3584)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xbdd742e6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x128649276)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xf55e3258)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1596ab292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdbdb024a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14167b4f4)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10de14426)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x17e2844f88f) (leaf 0x152874)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 3 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb4d62234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1398c2)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xed5d3254)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14785e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd45a1246)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x10960b264)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x14f86e)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130e5a27a)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14b866)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x108133) (leaf 0xe05b9370)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685286)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11361f26a)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x1c22844f89d) (leaf 0x185703604)) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 80 [79, 78, 112] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x138840)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe95cb252)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14685c)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd0d9a244)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x140850)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x105e04262)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x168eca592)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11e80c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12c651278)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xf95eb25a)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x15d6b3294)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12681c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1438d6)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110e1a268)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x154878)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xb8d6a236)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x124e42274)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1488e0)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xd7da8248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13e675282)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x133836)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1736df2a0)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120810)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xff5f73ec)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd296)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x15224444809) (leaf 0x148e8a512)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x115623444)) (leaf 0x1ba3646a855)) (.fork (.fork (leaf 0x1422744c821) (leaf 0x18c7112ae)) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨⟨(up h 80 [78, 76, 16] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec568ab)) (.fork (leaf 0x14227448821) (leaf 0x2b5))) (.fork (.fork (leaf 0x10aa13) (leaf 0x116e2626c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe45c124e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xca58d240)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x130830)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x14c8e8)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xba56d236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x125e44274)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x12c828)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x14224446889) (leaf 0x156ea6290)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd95ab248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13f6774ec)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ce12266)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1518f2)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e635270)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x14f69728c)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd1d9c336)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x106e06262)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x14e86c)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc357f23c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12de54278)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x15deb4566)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdf5b724c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x144e82502)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11161b434)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x3785009f1342584701e) (leaf 0x181efc2a8)) (leaf 0x17e2bc4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11a62d26e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe75c738c)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14c691520)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1376674cc)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1035ff3fc)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14d86a)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbf57723a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12d8aa)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15a6ad292)) (leaf 0x2023fc7d8df)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdc5b1360)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14267d284)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134838)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x17aeee2a4)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 4 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb6565234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12263d272)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeedd63aa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x152e9e28e)) (leaf 0x1ee3cc6b877)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xd5da4246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141852)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x109e0c416)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x16fed829e)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc6d8623e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12f8ae)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x160eba296)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1448d8)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x1c22844f899) (leaf 0x1887092ac)) (leaf 0x17e2ec4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 80 [79, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x15629c51883) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xe65c5250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19623445883) (leaf 0x14b68f28a)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x121812)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13666527e)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x1656c3298)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbd5732e4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13b8c6)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1498e2)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdb5af24a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x108175) (leaf 0x14167b284)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10de14266)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x17e2844f897) (leaf 0x1776e75cc)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 3 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 79 [80, 75, 95] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x139842)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xecdd2254)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x150e9a28c)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x123896)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x108e0a264)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x16ced229c)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc4d82302)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13065927a)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xfbdf03de)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x15eeb656a)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xe05b924c)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x145e84506)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1358ba)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0x1822844f89d) (leaf 0x1857032aa)) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(up h 80 [79, 78, 96] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11c63126e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1298a2)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14d693524)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x122894)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1386694d0)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105603262)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x168eca29a)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc157b2f4)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12be50278)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xf8dea25a)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x15ceb2294)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdd5b3364)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x143856)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x110619430)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17e6f52a6)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 49 3 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb8569236)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13a8c4)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xf0dda256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x148860)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x124898)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de744e6)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x172ede2a0)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc8589310)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xff5f725e)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x161ebc576)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148e8a288)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11562326a)) (leaf 0x1aa34c4a855)) (.fork (.fork (leaf 0x1c22844e899) (leaf 0x18bf102ae)) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨⟨(up h 80 [78, 76, 112] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16629451883) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14585a)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xcb58f240)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13f84e)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x101dfc260)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x164ec2298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xbc5712e0)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x126e46274)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf3de0258)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x157ea8290)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x12581a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x1428d4)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10d613266)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1be2844f89b) (leaf 0x176ee65ca)) (leaf 0xba16c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 79 [80, 77, 111] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb355f2bc)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x11f637270)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12a824)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x10f18d) (leaf 0x14fe9828c)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd2d9e33a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x132834)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x16bed029c)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc3d802fe)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x15e6b5568)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdfdb824c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x111e1c436)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x14227c4e899) (leaf 0x1558fa)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11b62f26e)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe7dc838e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14ce92522)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xcf597242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x137e684ce)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x131832)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1686c929a)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xc05792f0)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13c848)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf7de825a)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x15b6af292)) (leaf 0x2023fc7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdcdb2362)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x17e27c4b88f) (leaf 0x1538f6)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x11b806)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12363f272)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x11018f) (leaf 0x153ea028e)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd65a5348)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d673282)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x10a60d418)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1ba2744a81d) (leaf 0x150870)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc758730c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfedf625e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x1616bb296)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x148689288)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e2226a)) (leaf 0x1aa34c62895)) (.fork (.fork (leaf 0x14227c48821) (leaf 0x15787e)) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da394668c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x63e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x13783e)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe6dc6250)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14be9051e)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x136e664ca)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x102dfe3fa)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x165ec4298)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11d80a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x128e4a276)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xf5de4258)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x159eac292)) (leaf 0x2023fc7d8f7)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdbdb035e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x141e7c284)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1be2844f88f) (leaf 0x1528f4)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 4 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb5563234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12163b272)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1478de)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd4da2246)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13be70280)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x10960b414)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x14f8ee)) (leaf 0xee19c1b827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x11f88e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13165b27a)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xda1342280d) (leaf 0xfcdf225c)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x14b8e6)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe0dba24c)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x146685508)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x113e2026a)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x14227c4e821) (leaf 0x15687c)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 21 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb155b2b4)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1388c0)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe9dcc252)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1468dc)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd159b244)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1408d0)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x105e04406)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb29a)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11e88c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12ce52278)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x12e82c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3564)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12689c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x144681286)) (leaf 0x1f63d4798d3))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x110e1a432)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1548f8)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xb956b236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x125643274)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xf1ddc256)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16224447889) (leaf 0x155ea4290)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xd85a9248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13ee76282)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1338b6)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x173ee02a0)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x120890)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xffdf83ee)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1626bd578)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14968b288)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x13683c)) (leaf 0x1aa3144a855)) (.fork (.fork (leaf 0x1822844e891) (leaf 0x18ff1862e)) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 3 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨⟨(up h 80 [78, 72, 96] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c68786069baf0b1c26f4dd58ef637446e9c1a9034a34b26e8cd8d0ef5373e0d781ad1a5937360c981991a61372e5ff8c0e9af735ec51b4dc99af628d26e3cd7b146537166bd8a309b8735ec5174d699ad2253a6e0cd69129936fe6b4894a9b7b35a44a44dbb9ad2251a6aecd5d128136e66ae893e9b6f357449e4db59aba24ea6d9cd5d127135866b089249b6335844914daf9ac224826d6cd61123d36ae6b0891c9b5335d448a4da79abe230a6d2cd5f1181368e6af88be9b43357c45e4d9f9ad622826b2cd65112136766b2888e9acf359c4414d5b9ace22026b8c8731ae2356c4324d9b9ae221826ccc7630665365e3b183309b2b1d7c1924d938ec200d26c8c1eb0ef5363e38a837309d136360f281d49b171d9401680769b131dac14382910efa361e21684929b0b125c20e84749b071634357867c9b03163435785ba9aff29245258d7d8b4a1de26bdca2b1a7628b26bcc927084a24a26bbc0c10ed530c63b98175186205f264cc76908ea1f742394d579132226c6a8c3750ed9354e1c587789ac3246469c891a9abb24d449b8d599ab210e421d876f01461df26acc76b013e02843b7843d0ef935564a889531ac702bc3b4845b0ed535a64a18d41128935be483890511ba1ea446f4d759aea23cc4814d759aea35bc6af88c51ada22dc6b488a71aca225c6b18d551ab235746b08d531aa2303460588269aa3354441a4d539aa6210a6b0cd61109935766ae885a9ab335644354d559aaa21ea6b1cd63111135be6af8d6d1ad635946b388d911b6232446188b3116a22ac4518891110635bc6ad8d5710c6219442f8853193221426b7c8731ade21ba6bacd5f1ada35ac47788f111ba237c6b988d5118622d445088990f42226a6b9c8df11ba231c3d388c89ae335c44278d3510a135c66ab88529adf0f4c3b34d5f917234fc45d4d6d9ad635a44524d6b9ad635b46af8d5b1aae21d443b886f10c6219442f8853192e21426b6cd67110935ae6b288929ad335a46b38d63110d35a66b288949acf21f469e887e9acb222c69b888c9ac735546af88789aab35646aa88689ab335746ac88589abb35846ae884a9ac335846b18c0b181220926b1cd51106535866a988409abf35546ad88669aab35646aa88569ab335746ac88489abb35746af8c09180e208a6afcd51106135766a9883e9ab735546ab88549aab35646aa88469ab335646ad8c07180a20826adcd51105d35666a9883c9aaf35544228d571ab2300c600881c9ab335444154d579aa620e26aacd551aae3014601881e9aaf35444164d559076354e3b088369aa31d744144d4f80121f6c0054d4d80121f640054d4b80121f5c0054d4980121f540054d4780121f2c0054d4580121ef40054d43800a1e740034d41800a1e6c0034d3f800a1e640034d3d800a1e5c0034d3b80021e540014d3980021e4c0014d3780021e440014d3580021e3c0014d338ec61d7c3c44d318ec21d743c34d2f8ebe1d8c3c24d2d8eba1d843c14d2b8eb2002a694c7570015349e3aa800a9a4b1d4c0054d238ea2002a690c74f0015347e3a5800a9a3b1d240054d1b8e7a002a68cc6db0015345e2dc80069a2b16dc0034d138b6a001a688c5b3000d343e2d880069a1b16bc0034d0b8b5a001a684c5ab000d341e2d480069a0b169c0034d038afe000a680c57d000533fe2bd800299fb15e40014cfb8aee000a67cc575000533de2b9800299eb11440034cf3889e001a678c44d000d33be225800699db11240034ceb888e001a674c445000d339e221800699cb11040034ce3887e001a670c40f0005337e206800299bb102c0014cdb8812000a66cc4070005335e202800299ab0e740034cd38736001a668c399000d333e1cb8006999b0e540034ccb8726001a664c391000d331e1c78006998b0e340034cc386ba000a660c35b000532fe1ac8002997b0d5c0014cbb86aa000a65cc353000532de1a88002996b0d340034cb38696001a658c349000d32be1a38006995b0d140034cab8686001a654c341000d329e19f8006994b0cf40034ca38676001a650c3110005327e1878002993b0c340014c9b8616000a64cc3090005325e1838002992b001c18280049927001c18180049923001c1808004991f001c17f8004991b001c17e80049917001c17d80049913000c17c8000990f000c17b8000990b000c17a80009907000c17980009903000c178800098ff000c177800098fb0bac0044c7b85d2002263cc2e5001131de171800898eb0b840044c7385460022638c2a1001131be14f800898db0a740044c6b840e0022634c2050011319e0b6800498cb05ac0024c6382d20012630c1450001317e0a1800098bb05040004c5b827e000262cc13d0001315e09d800098ab04e40044c53814a0012628c08d0001313e0458000989b02240004c4b80c20012624c05f0009311e02e8004988b016c0024c4380a20002620c04f000130fe0268000987b012c0004c3b8092000261cc047000130de0228000986b010c0024c3380820012618c03f000930be01e8004985b00ec0024c2b80720012614c0250001309e0028023000d30960028021000d308e002801f000d3086002801d000d307e002801b000d30760028019000d306e00080170005306600080150005305e00080130005305600080110005304e000800f00053046000800d0005) (ReplayFast.packedGroup 6 0x72c31587769aeb0cbc6d2c18f0ee9369e122877c9ac31db427387f909c5357620d84de9ad31dbc21784ff09e935c654e81a3153d3d1e7a38d711ad235746d889331ac2369c6d28d751ad635b46af8915122e35cc6d488c9118e241c4828899113601d41d987649b53228445a8da91192241c45583c50ecd36a646188b11182235c47588f311fd36966d288d11b5235bc4734da79b5235bc6d388eb120235d448b4d719aaa25727a3c95f12dd359e6aa895a9b6336c46b38d6512023d1c6d388ec9acf244c6b288f311f935967a388e911ce35cc7a4cda311993d1e6d18da511a5368e6d18f471e9235946b38f451ae13d266ab889e9e8f3ccc4574f458eea3d143b3886f065e21b27a2c76b10de00cc4364d45943a351450f4f4394ae350c52c4f418ece2cb47378b2e9e7f1da45d186cd17493cf65e78f031799367e5f78d4d17e13cee5fb8d4f17f1369e6d288d71b4e3ccc6b688b29b4b369479d8d571b3d3cee79988b09aaf22643b6889b1aae38443b24d558ed225446aa877108c2254a6bfc775149629246bf81670ef93ce607d876e9e6f1db43898f358846137a799c8a91aa622aa798c905120e100c1fe8d329e5f0c6423b4f2d885a1242795cd0b1a0a19da794c64b0c8a1e32793cf030dba0ae2792cd3b029a051a791c76d08461db4389855709c93c861b684e89e3f13943b64eb98eca07ac0f28eb91bf13c760f481e703de1dcc3bb85eb06d6164c3014f1b87420e8c6974f199702095c5c14f178ed6123c6728cb51a653c5633e88110cfd3c4e30087769e2313743b64ce58ed63b6c672848e9e1f1dfc143826c9e1b0ad43c04f0b8ac20f6a784c4710ed13c1e0f487729ac7358c23087709e0b06d43bd4f038e3e1db2780c76707be331c77fc3e91a653bf6388865f0e0d3bee139827b0f153be61e087649def09441298d309deb018c0338d2c9de708941118d2c9de3176c2ef8d329ddf1ddc30388110c11331e3b383df198e0f6a776cdcd02ed3bae30187769dd30b1410682ba9c3b1de43108e1d0c2d3b9e1ff84010f193b9635886ad0d561abc69983f907f61e32771cb810d662e0a770c63f0c8634ca76fc4a10f193b7613c877e9db7122c3b54ed984ca1dfa76bc24b0f5a091276ac66b1d293b4e4e9810913a93b4625784ab0f193b3e25684b30f193b363b8845d09a214ca765c72d0e621df4707876e9d9310cc6974ebf8ee2152475f4ec789261f8c2484ec58ee2157c26685369d8715242994ec18c7618d46994ebf8ee2115c1d285611c813af63d580c69d77186c3bc4eb986de1dda75bc18d0ee93ad64c4899c9d6711547014eb18b1634ca757c7790e5a17b4756c5a11d5718843f6861a9d531dc422b853a9d4f1dfc10b82871d293a9630587769d471b5c74c4ea18efe085c74fc2891d293a7631087ef0c3d3a4e74985a11a5d3a6e08d87709d331dfc13187cd04cd39763bf82871cb93a5e319878c9b130a3c6c44e9584c61dfa749c77d0e5a37ec3514e91998a33341f04d49976e35245dc4e8f8f6e046a70ecccb1c393a363b881311c6d3a2e2d0869e9d132e045c186b50d6e34ca743cd330b16182a742c70110161c1a741c77b03ae1f1c0e94d539aa61d9a740cac115ad351e59d8d47167939ce5ec8e729cff37b430d4e7d842e0ac273dc7c9056d39e627d876e9cef08341594e758be238b2722ce4517c539ce7228be09c9f393c3bb4e718d5a1aac3c64e6f8cba1de2736c45508663822735c1f90f1539a6352877c99b7340c66d4e619cc20f82733c7731a2234542e74e658eca15241d283bc9cc71dcc6828d070b9d39863f183e29cbf1dbc074876d09fe13ea72ec20904c533ae3b4847119d611ba72cce590ed138866688e211a65338e67187689c6338c43b24e5b87420d7a72cccf319de11b272bc41f1a6539563ba828f031d394e0ea877a9c63388c7188e2a9c431dcc7108d130b9d394625e84109c9f070c3e181c49c4333447104e4d8ed60a3c6fe4e4b893212743c64e49970209545c14e478c6e1e32722cbdd1a962f7a71fce3f0ecd338e6718ce508d9390e26984d11a5d38d62f78e349c8314d4405853a9c7f0f6c3f883dc9c5738ac3b24e3d8eca15241d283ba9c7710c46974e39886e1daa71bc77101ba385271ac5ed1a5d38ce065876a9c63154c3b64e2f891620042464e2d83a61dea715c3bb0fe20ee26becd7d0ef938a60eb877a99ab33546994e278ed211bc400846c99b7336c6974e258e4a1ca43c64e238ef6193432b8777034e0752710cd0f1a65387e3bc861f102e186270ecd171a65386e4e9810313a938662c887110cf1385e08e87709bb337643bb4e1582321dc2709c4cd0f01384602c83770eed383e3b5809d051235da706c6171a121872705c76f0e6213c2704cd39098a105c2084e07813a090a702c4a5095637b2701c76b0866122a700c7790b42185a6ffc61f102618726f3c4551bcd37f6062876a9bf719b43378d2e9bf30efc3b24df7842e37d616b82b09be70b6c39d876e9bdb18946f64df18ef607a40ea8def836206cc6964dd99bb2181c6f6c6291a6537ae1e187649bd31dac2478de50efa085c145826c9bcf10cc33784109bcb1dac24a87fd091d378e16b82d909ed377e10b877d041a089c38e8dde9bc31c8438a82b69bbf163c357867a9bbb17842f28d2e9bb707a43b24dd98eee)) (q (ReplayFast.packedGroup 6 0x42ae5e28f809a932e846a450a9973e35227a2cb9d1e89429e5cd8f449b372e646cd50a5972e366a851cb5b1e8342845a64d5b9656356a6cecb291b39351e5938d471e822cd26a3cd471685428684f90a116423d0459850a19a8e2cfa84fcb0b213b2bd484dcadf21332b2484bcab7212b2a84849ca8b1aff3dbc53a4dad948e36b26daca451b6936de5218db69e8728fc6df4f6f9b863dbc7a18a3d1afe29327a1cf4314b53dbe5328a669af728346bd4dc9941637226e3ca091b8d35165028dc49b8742446e18d4514063dbc5094d459a8a2882848c9ed211f275c846c9c1211726ac844c99b210f261c6d5c9751b6735544b14dbb92163cca6aacf3f1aaa36ec6d9892b121236aa6aacd5512a93cfe47b8d9f919623826d0c85f1b413cee42e8da09b97372c79d8d9f17e93cee79d8bfc9b97372c79f8d9f17e53cfe79d8bfa9a9335245da8f3f175535266a48bbe9e8b3d145d98f3f17513d166a48bbc9b37366c5d88f3f174d366e6a48bba9ab7356c7a08b389ab7351c5a34d9d9b3a3d0459b4d9d9a8e2d126abcd571e822cca6abcd47168136b66d68d571afe29526abcf4314c536b65328a6e9b6b36d46d68d7f14a536b67a18a609b6b29945364db79b6e36d46bf8a509b6b3d0c52f4db794ca29aa6dfcdbf1b6e35fc5274db79e8629726dfca6514d135ee6bd8dbf1ede286a6dfcd45145137266e48dbf1ede28626dfcd45144d371e6e38dbf1ede285a6dfcd45144937166e28dbf1ede28526dfcd45144536f66de8dbf1b5e24bc6db4dbd9aaa2562799cf331b7a36d46d6892c9e6735544ab4da19b423ccc6ab8d9d1ab6366c7a25085864235943b25083843a19943be5081975a3d7c5d7507f8cd2106c2628ff0a0fb2c7c6c88b1c9cdf39bc3b34edf8c4e188c76f8deca0f734e40548097011d3dee0f38f7aa0f3079c3bb87111ef53b9669b836506bd3cb63b584971e593cbe3b4849b1e5d3bf677e87809dcf1aac3568ee71dc93ace759876aa0ef34dc72d50758e5a1df439887331c0e1dba72fc0dd1cbd36166c28768a0e73d342b74d819a863602838c7810e26199c37f4de79a72379a6fbcdf70f0141be131877e9a9f0a346a781fb05d941b63b283bd0fce37aa835c7711d361ec408f50698eda139c3f484e4a0cf0dc469f850b0c820e7a748ce910ecd383670687789cdb19bc7364e419c821dc2832c48f0ed5418e24a876aa0c30adc3c0505f85621e0282ec2b90f01416e121877ca0b313e43b7505789ea1dba82ac4e30ed9414e270876ca0a313dc3b7504f89e61dba826c4930ed5412e23b8768a09306fc3bb50479a761602822c6a10ef9410e354877ca0831a8c3be4d4b9a961cfa81fcd430b7540f634f877ca0771a9c3be4d4d9a9a0b9a81cc0790ec940de0ed877aa06b07643bd503387761d92818c3b90ec940be1de8764a05b14dc3b8502b8a661dc2814cd3f073d409e3048776a04b187c3bc50238c321de2810c6210ef1407e3028776a03b34ec0a3501b8c0e1dda80ccd3d069d405e2eb8772a02b34e4047501383821dda808c1c30eed403e0e38776a01b07143bb500b9a82114a804cd3700a5401e03b8764a00b05d43b950039a6a009a800c0c70ed53ffe125877c9ffb09243be4ffb848e1df27fcc0c30ed53fde135877e9feb09943bf4ff384ce1dfa7f8cd3908213fbe07e876e9fdb03fc3b74feb82021dba7f4c17d0ee53f9e0bd87729fcb05dc3b94fe384da1dfa7f0c4730ed13f7e23687689fbb11d43b44fdb8b9e1dca7ecc46f0ed13f5e2e887729fab35343a64fd38baa1dca7e8c1910ee93f3e0c587749f9b18743bc4fcb8c2e1de27e4c7010f013f1e38287809f8b353c3ad4fc38dfa1e027e0c5390ee13efe26f876c9f7b1c1c3c04fbb8e061e027dcc6ff0f013ede15987809f6b047c3b84fb382421dc27d8c11d0ee13ebe1f087669bff37fc3bc4fad9a6e0d7a7d5c3e50ecd3ea61ed87669f4f0f8c3b34fa587ba1d9a7d1c53b0ee13e861ef87669f3f14d43b84f9d8a621dc27cdcd4f05d93d263648f030cf13596016877306461da26d7cdaf1aca243c4888d6f1e9235944878905120e0fbc3b34f498eca23cc47c88e31e923e6646388c900da1dea6b2c8f31ac93e5e5788ec115e53e5606880d50f153e4e3b2854706e637e27c8c1ef1c513e3e3b580a9012e35da732c765063e39927c6c983093e26127c5c2111a593e266a782ec9b0f1dac24b8d869f0f1dac6f28ce5093634ca7c2c63d0c821e327c1c2690efd3d167a288709acb359447e4f3d9e7a2f4a7c0cf3d17a1355e6ab889c9e673ccc4564f7f8eee164432786029efb174c3b94f7b8eee07a40f787730b22182a7bcca9d03362a7a7bbc9d30a0627527bacaf10c562bca7b9c76b0ac20cac24a4f719a8634c27b7ca111e9a283a7b6c9e113c6274c4ea89c70f7626fa7b5c4f10edd3da63bd81d30f4a076a7b3c1790ee53d96399872d0efa058c1254f638ac214c27b0c5450a653d7e14887749ebb02741244f5b8ee605f43cf81789b17376c3b2806b1b153d663bf821b1eaf0a241314f5581921daa7a9c6270c461e326facdf50f013d463b2807b0f3e01e27a7c77b03be07e40ed4e0b8ede0e247054f4d9e9a15943b34f4d8ee204d43b7856b0ecd3d2e07380e51a5936a60fe87671ae70e241ed4d5f8ed610dc76d4d6d8ee632ac65985ce9ad7) (ReplayFast.packedGroup 6 0x3d248268de50d1a0f4c7e5516188aa1164697515f9362271a8aec4b11fbd440e881877ea2b73df44068fd2a2b31dfc1448c72a2af345c8124cd58ef21d9c1c48fcd1c1a33547d74f2786e2183289fc0dd0ede1ddc89f80dd1e4e1dba89fd1511d0e37b43f490270b1634cc280838120a13c9e39d87ef1e4e44fc743515586ce3eb28a9c67919de1a028a8c76f085613fc82c514f9f561fb47d04de39fae32bc80b4e878eee37646f683711d0d45063bc876f0712450271bc31b07d23be28a6cded1a66162c813506b8ece0f9c1bf8faea27f037489f876e9cbf1ddc2c8871d1dd545268a4877e9d631d94326831f22971d941b98553206531a63b987750ef61dc40358f691ca631a40fd90eb03ce07b48a58eb120be3edc63a8e5f20d604943c5828518e5452e8a5877498e71dfc0568e949cbf1dac3b98eb120be3edc63a87790f0237cc3bb876703f639bc3b8806b0efe31b43b48d631cbe1dac3b38e6f0ef20e246d48faf1f9a3f2c6528ded092e10ac7b5904d1bee1a343be4e5f8ede37dc8a1877d0f160a0c7f186d104e220642c88f031dd63a9480b8fd70cee3a443128caf1cad3ac63bb876703f639bc3b8806b0f021de406e876d0ede0e246d48faf194a450439b873b1e4e1df482e8eb11cbe10ac6ac876b00663b5c14a8c7720b6058c7a580ab1f624004639878a9d631ddc6f68eb09daf1df414a87791dae3ff40b38d59204a397c6f651418ede1de47e6914120a13d267a48271057a1e2a7d8c771024a04b47d84eb19bb23a947488eb0a2971dc43bf914b0efe079c3bb876703da1dcc87581fb18d21dc403587810ef21da463680b7229a1dfc3bb87670ee603747a5876d0ede44f41c48da90efa0cac0b182871aea40747f185970da2405c2ed913f1c6d45363b68fb720be31d43bc877100d61d9c3b4877f03f645343bc87811be61d9c7378df70ede0e246d48de31f9a0cac8a0514d8efa44f48a1878b228a3d228a5c76b229302b48a3c28f1d29451614182711fc53d262c884231e91450e3b8812502563ed28a0c4ff1bd944fe2158e5e9c6f1ddc6998ded06e2409a636c7810ee23fd474a8ea718da1df489e80dd1c6e417c09582cf0f1544f63b7843707121cdc7b551318a9244c2667cfbf199e3c7a89dc76507ce0db46fc5119a216446275cc76908461b3433f510da21a1dba6edcddb03d20f9c75c51398a8a3aa289bc06500d234b289ac59702aa1dda7f6c67f221632ac6588fde9fdf3fbc3d58feca26710bc82c513188ae14f2897cf5f1fe5346e68d878ca25b1c743b6512b88ca118c69751298eca3b9c885831920d9449e3c68e710d8619f2892cea10ed5448e22f845d1a5d44867f287c11fcd447e6648cd31f5d447638e85910cf5446e3b2836f07ce37e288cc6810cfe163488bc4211a65445633f8d110cf1414e2109052a22719843318d2ea22302b43b485451ac63e8a887c277220544361be85011cf21ffc828510b8d5e1ac46994ee586f23b92761c0ad0ed2358c7615109a106085c883c7131f7135466a88764a20b3d34098902c9d7b1dac75e8dfca1df01a487751039fea1ecc7f14f8b841e3e2a880c12f026e1e2a87fc5590a82390287ec14b203943ee07190f981c234b287bc14f203943d62ac853f205943ce04b9014a1e3088410f8d2c9daf3b5c3be50ef805202c480150ed875a3eb2875c1f50c9e1dda874c6670cd234ba67ec4b90ed9340e6818cfd2079439e3b884570a8a3f02872c2770efe08247874d5596ba2dca6abcb4f1646355a844caf7161942465658ae69b872b2c5704dbf95462ae26e2cf6f1519424e53b8a8c9e8729dc5494d459a8a3d0a84bc9d913dd42664ec89f4a137421c4e1509d935a270a850c9ad139136ae6d5899ca13f25944be4dbb9b7625da851c96512ed3d067a08b8521462dc27a0cf4121462dd27a0cf41213e42845a84f419e822d7a84fd0951aae427c5925095a12a42745875095a12a426c57c5095a12a42645715095a12a425c56650959afe425455d4d7f9afe424c5524d7f9ede35fc5474f6f9ede37146df8dc314813dbe7b78a789b8b423c6e29091140d423e846908f13e14236845908d13b5422e843908b1389421e8439089135d421e6d59087133d36ae6d98dab131536ce6dd8db312f136ee6dd8d5512cd3d86056877101663d843b450e39cde07fa728c4630cc634e4219841b1ca1396e2f783671a6e131c1c28e5aa1c31b6419c50df8e8e0cda79ec7450b35367e10182009e7f080c01b4da38532056a6d7cdaf1b453cce6d788f91e663cfc4864dbb9b5e36ec6cf88fa9a93352479e50a9a1523cf2856cd492159437685490aca1b72dfc5c850d996fa2e4286bcb7f171d43565be8b8ea1a72d5c5b550d196ae2da2867cb191ab543365778b04a1972bb458250c995de2c0a863caed160543165608ad8a1872b0c56b50c195322aba85fca9b155d42f654d8ab0a17736b45414d7b93f635ea85cc9fd1af542de4e889e4a16b273c4f250b393a2279a6d8c9a513713d1e7a389949b4723e46dd4daf9b5e368c4674daf919623926e5cbe71b9536e65f28dca9b832f9c5f54d6797ca2faa858d0b112fd3d1e8588f47130136f66de8968a16342c46b38dc11b7236bc6d88930a16336f44b650af9b7a25aa6e5cbe91b9539165ed8e449e7b2f2c79e50ad97923cf27c0cbc71f01))) (q (q (ReplayFast.packedGroup 6 0x32947d451579a16455a71bc76507d20c6c71b87e5205d47761f583ed0f1938de71b8764a3b71f9c7525053a35e1f9482951d18ece0f9c1be8faea0130e0c83b50538eda13fc82951af8eda13fc2108f1ea33b1da436484231c4d3b763b580310ed60a5404e80ab1aed33b67df8ced20a9475e0b1901c9d273a4c32b81f30ee53a4e3298776a2ff1d9c1c48e3e9c5f38bc3b551919a1640f28e7c2bd05753a6e1f983f10f19459e8b3876ea393197c7e451678e5e44ca8d4c77b0ee201ac716877f0ef61dc403591a90ed21de48b38e6f2392450c8b9876b0eea394c0fc81fb03d2079c0f687670ee61ddc8758e9b0eda1c548e791910eda1c54094876922fe472c20e8ce719ea11546b184591f7e39741b58e930ef946468c891d708aa358c22c8ff51dba46746f18cb30b0a46ba74dc77b0ee201ac72981e70eee459c74d87150ed93a6e3b8877f23521dec0358e9b016e1da46b180b51f6a1de43ba8e5303ce07a43b990eb0ece07b40fd81f9239245cc3b591431cde459c3b691cf201247448c851d98e5a46c28ebc76b23a21dfa8eac38909f9474e0ce8d30a3a3126c195906320ca37946ac8f5f0efa3f8c8a082711b4e0b443c550098ef21ddc3b587690efe125c20e91cb1b1215542a78fe31dba09c47f0878b062e40246c38e6d0daa1b4c7a98dff1d5e46ba804c77d22820b446d38fff01e6058c696900900ae3dfa8e7c7770ee61b2421185911efe38647eb836b062e43a28e6c2d70575472e3b48497083a36143f0904aa34709c43c551738ee204c48b951c99cde1dfc3bd877100d61da43bc91670ede47243b587751ca607a40f387670eee0e2489e91a30efa32cc143919d1fc547263b891490ee9471e6648cd31f49471624b8d32a3871de439883891f9533366668cc51f4947065bb8b86a37f260c06b89849e673e344b990a29adf0e0c7b54daf9b5e35bc79951bda3061db28ddcaa7237329ec54851b7930612a44c24d8f883a154c6c751b597021afc5c151b18ef237b47558dff0b3e46c28d9cded1d5546c61bf8d32a35f0e1469751ad8ed610b481d8cf320993aae75587789b4f1df46d387c51ff946ae3b4841d09523f728d2c62906fe3f3278ecb6116ed469e2cf8d32a34739bc8d18766a27f359c6dc51858ed6357c21b9184a33f260c25189849e2f26a44d84ee195e23b845794f65a0a2339c7b54cd19d4a334477551a9a2ce1dec3b8806b0ef21dd472981e903ce1dcc3bb90eb23523d9406e80d901b61db438a8f691cde1d9c3bf91490ed60cac78b91490efe1cb48ca877d050e3a547f180b7233e1da46968cb51ac6058c89f90629e2f3f2478b80b70ed234b424d8d631bca41943be8f5f02c63f8c80e86d1234d3c5e3b3877122921dac195877f191e322c76c8e95233e3d7c1438cb31e2e1df43b4838508b237ea7b2c77b00d6394c0f481e70eee1de43b7877f1ed24524737876b0ece44f41c4877d19660a1c8cf8fe2a3531dec3b8806b0eea394c0f387770ef207a43b991670efe3da48a48e6f0ed61d9c8d180dd0f6e036406d876d0e2a46448d481e70eee1c543bf91490ed607a43b9872d0efa0a1c74a8fe3016e1da469686d1083a125c6b18d3b02c640747b28fe11e3a165c11783171a5e19a433c51a99f9246a405b87691a5a107424b8d631b123f8c3688fe1062e43a478e8385234946a63b687150ee245243b5877f1d2a385c7af8287025245fc3be876919da361c7df845906d637ea8d3c5971bc546968b78fcaa3471de43b791870e620e2463d51a181b2036c696519f8ed246763b9831d0da2456a8cdcac7159d46663be8b6f1c9243545bc8b8b22c5465e51c85951475465639682df0ef9464e58e90eb163d45061279140999740846658fcaa323079c8758e86a31f1644341518d93a614244ea518b824e04943c5518988263fc28c3c7310712382c6739050a30b329c82651338ede13fc899518388461da28c0c36b1a5d45fe3b681291e3e10743b4517d920e241404080871a6145ee7f88d2e99df33bc78f51799ac61da28bbcae915fd45d651c9135147545ce0568e14a2e30a1c7f1516f82ca407276bccab19463e92636c77b00d607a47294c7b9bda3f32634c1e71ca5459e3bd877100d6459c0f48e52a2cf459c3b64cad9fb232b47ee51678ef61dc403587751ca607b40f1877321d6459c82f8c690ef21da47b4914918f61dac3b38c6d09360cac6b18de50efa37d43b783891dad45b63fa8f08a2d72d948b4cb791715459e3bc87810ee203743b7916707121d9a8b3c7810ee2037463487730ef601ac3ba8e5321d63b5c7b451659ad634c28b1d0dd214e39148558d671ce636e2638c4231fbd3b5e73787670ee61de43b88cb30efe45243b5832b227a3e943be876919560a1c7be86d11fc54506126878a996732a46598fa498d331a43ba4fb18a0234ca89fcd5920b531a63bd877100d6394c0f387730ef61dc40358c69227e3ec47378e2ca27f1dec3b8806b0ed244fc7378e2ca27f44fc3bf4fb18eee1dfc3bd877100d6394c0f681e30ef21e04056828f1ed23a347d8826f03f61dbc3b3914107121cdc39d905f20ba3b5c63b8c710f1544fe3b587770ef21e043bd877100d63da472981f903f643ac0f68767227e417c7db8df318ea3c0c8a08e871bea450c24b877d0f1610b4141876b0ef21e046368fe31ac6) (ReplayFast.packedGroup 6 0x35bc3b7515ba2b61dca7f8c4bd082e11747f85313897e0de41b190eca1cb43943bf53119e061b84786530fa26a1d740ac530da26a1d740ab530ba26a1d7c2cc509fa15e427a901d2030edd4c263889114a60f1c547dd53058432086c696530389823ee2980c7811de63eda97fccad23614bf6779901ca5f71c443c052f9882e3efa97bd0e91f914bd610b877c9d3b3a743bc52f38b221dca8e4c7810bc61cb48e452f18e5a1df2977c76d06e6154c79b52ed8efe4bae13b8ff4a5d30c6469952e78432475a972cb151b394b8e0189002a1e343c48eb52e18ef2178c3988fcca5bf01c469652dd863e421480252db8ef607ec81b52d98bc61e0296bd10b084219ea96ac41b1fe14b4e3be86af0b3e4102968d1911a6541de1b49076a39b03748e652cf8426085469652a98eda4aa47df52cda19e4342965cee30ef94af695e87791eea1dda92ed25d065e1daa964cafb258f49345888d469fdf3fbc3b752c58eca37e43ee8ef8a38b126c8e252c385121df2960c4cb099234ba95fccf31a654af657881cf15e54aee6128c2322fa1d949118766a437486c85352b98e323f5295bc3890ef14ace54e92b3153d4ad654f8a9d033e1dd2959c1a10ee942268448d56a5631dc422b855d1f814a3e3b580ad251d4abe82887fb20ad4ab63be8253012a369a955c37f0ef1455625b838722a94aa64028f10a283450403f80851ded4a9e3b789bd1eee4a964e389dca42f1da418f9216a2d7492c8b54ed39da6386c3c5505ba0b6318c7fe52a3883e19e2950c76f23be3d9466a529f835a4a760a591d6a5371c4c9105299805240128d1c27523453db64f18f6d137a271a7d9cfb30f46385294bd10b2075398673087669dfb1cb477e4d7d84b21e2a91bc9d3246e275292dd25b1af93f963b98f670f7e3f9294ac4250ed14a4e57f8b8b162a2de46ce9291a4962d92947c28f1aed40463df9010a51b0dbc699528b8efa0a2482d52898efa0a247fe528784b61acc3be52858a8a3efa941cf5f050e1df43969042a26b44d42ca8772a4f7320c63f927b0ee139362af8f6a986b1df482187fd20813ade3ba876b005e0a3c75b8c351c994a06388865f24ed35462a38373206538467088d50a4ff47b493ecd3d1a6149ee2a29123205549e626087150e1149de33d87f70d013bb60158eed0ee549d638a8fbea08f168482352738e261c22938c5a10b46416a937cccf23d947a669790e923d1499e933876ca4db115c7ee52698e621cb4934526b8cbe1cb438452658cbe4992934c77d248a1dba933c4c11e6d49963968e350e11378e3bd81e70356394a80bd0171bc6344c6995201a402037c3b74eff87ce3bfa7d0c7671f421fac7d352638ee605447f452618ed2108c3668fd8a4bf1b347f94e778f020b1473b525d80661dd292dc1670ee949664798daea4af1dec6e98c68a4ab192432a878ca3b71ddc8ed901ea2c742045bd90db2436458a929c3a51f4546668409198a4a342048b150a9a10242a2867d07d219d355e79d907d1aad429684090a49a8f41f46a350af9af242ba6a2d1751a893dbe6bc91751b423dbc5494db7a2ea36da846cd791b4242344fa4db5a2ea36d285dd175217536f66bc8dbca16335e48584dc59b4235e48ba8dc4a13735e46d0909aa11735e46d0908a9aff36846bc91751afe2ae26ddcda11af236ea847cd791b42423a927cda11af242344f74dab9af236846d54db39af236846d94daf9af236846d750879af2368484389c89b6347e46d850dda10243726a4d0811a9142b684090ac9e8b42047a250a7a102429a869cf3b21a5434679d90d09b3b41f46ce4d5ba0fa2c6c6ad524d9e762d4a925cf3b16a949261d483ab1a5d491e32a8fd4a48b026c80a5243814e02ac6964f639ec61dc28cad1950ef1490604e8feaa47f358c3b4523d816a02dc696523b9eda269c4d852398ece323c1958f009c671da47978319093638ca91bc50d0a1234ca91ac5011ac148ce80f880d203548c62f485eb1a5d48be14480991aed48b639791c98e224722915c769209638ce3fb8f089ff33fe43d98e32a4531dfc14780b11d2944863b980292241489e0b39020a44b1dcc0cc802b1fcd3846708876c9f871e0426687311f85393e3bb81e71c9d488e48383ef12093e6646388c91f320e9c3b24ec58ee213343b88ec50abe200c29852218cbe442c33f521fa1d2465c697521d8ee202b40988fb2a4372e2c5c68ee316de2dda90cc7690626485e2a98fd8a42b2e048f68b82a42736846bc8db31d6a36ac7c68972a4233fd43e88ff2a41f06540cb878aa34b46943bc520d8ed604c4905c09d1ea948263b88f9f1f820ebc721520795121dd45558aad240b3de45488a7114f547ee72290ab1ce647ea901d04f100a3daa6b7c55f099635ba900c4bb0ed947fe359825d0ef9464e2a2876ca32f1c447a3c5890cf147e66bc895f23f23d1a79dc77f1692420c5a54d798ed235e43b65081a1021dfa6d0c7691b42421479d5175a2ea465c3b9507d963e2c748fe907d23261dca8fece930ec947ee5f68dcaa3f336f4858514da29a1dda8fbc28704dd47d6143905aa3e704a48de8fbea3e31dec0358c68a3df343c6829024a3db1afc35e8d32a323464481d51eb83ce07728f4c5870cf1479e6878d0520414796398873b20b9478e6538cb11f49478620b8fd898d331a43bd51df9f5e)) (q (ReplayFast.packedGroup 6 0x36be7cc8dae9d6b4f6c75a5087a7b63e648434db1a7b636c28fcd3db23f226944dd4e45a7d63912739d3eb1ce54ffe9f48abca7fb4f6c4d153fba7b626829fad3e9157d397e3268e5e9f27151c7c993f520d94fe63c0905d0f723eda9fbc77d085a1ac47344fb189fe3ec29fad3c927e73a4c8024d7fa7b64fa47cc8a891afd47ee9f590ad23f533869c58d3f23d9336666c8ce10cf14fc69d29138a7df4f6c7cc895f1b55426684c8dc6a7db08cc11a9048a7d71de49f5877d17aa1ce45eb53eb97aa4c745eb53e98ef62acc9f48ab30ef2179c55a53e98eee06ac55a53e7939a3db29f2cd59263a1a6c6d353e3a256158429e53e19bf21f7c6f553df874a1d9a677ccf519dd4f7628181070edd4f6e4cb9201133148ee3b789bf139648ea9ecc781058a069c7db5369a1064da29ebc77b00d607a47294e778f02069c73b53d58efa324c64787790b3e442c61a53a78f024e9c82f50eba1d61dca807cb7715f6403a9e9c1851fd148262b09208a7a34a445bc53cfa792401294cc1f125314f363578680a797425c6a253c9a10a1da29e3c1531fd14f167c5923d1fe94f0e3579276a783341c68a8c349a2f274c08289d49a13342468b8c34a77f48044059386a77b1df43bc859f186a4eee68b8eaaa7734de47f953b78efe083488753b59e0a38b29d9ce93206d4cfe7cc876711e6488c6d95259a4b23e667cc8766a70326cc4e393809a2334146888c34a403480499f8770a7633a4c6fc53afa49a2a529d6c7770c9a0dcc78953ab858a083473b87b920b94ea64f5852913d14e9e3e78f0ca74b12f425f8d2ea7471ddc7148e2d0c9e4ca475253a1a4023eda99ac77f04ee08347f1503b9bda183c30891de9cd339a4409903a9ecf02a40588dee98671dec0fc81e31c5144f63b78567227930be6178c331ecd37266e389dd13e5314e6298d30a01f4b1c5b04c49a09231248074dc7a162371a6abd0b11aad35ee85890b7139a35ec4f090bb13ee43046e48e81249a431c54a92cd1556435455f933524a135168588d44a73f42c46e450b9a16242e29ced0b11af537168588dc49aff42c46bf539b80e6394a99bc76d06e64cda9ccc771026238529cbc43120fd4e5661d8c3f1e714e4e92e832d1aed4a2e21a8d5908624a2c3b553918eca193418f9032a2d71e0438a85e31f91430e1478e98a71f29ec54b938f217a2afc8618ad3218e2ba49668aff21aa4b948b59250a71f2a5c9034f1793c23db47bb8f16a71b1e0426687430e563eea9c5d28723fe34c2841d0830efd43e682e9061188643e29c4d37904ee3c529c3c771243a1e8c8b95385930612c44c25383a31a1db29c0c9df134e42729bfcb5916c14df622b8768a6f74de413b8676a4ff47fc93f52bf995a4afc7ee537984fa1b2c3b953778efa40f440c9044a6eb159c21b84fca3a73b8c5c34d71953a2a7c6b891d2a4d71c44935504d983630546f7877aa0c7418c826925d1ebe3f3a9b9d04b0fc23f7294ad2950ed94dc63b6836b098e3efa9b7cccf23894a369468776a6db350c699527fa50e49fa9b5c7791bda40841c08dfea6d348fc76c4dd9870a3ea2946d28d1bb136de1968db6a64f1ddc3129326a3eb47d43be5367892e3f829b2cc81190a115420c843126ad4d8e3b880af1d194d8626284c71a5d4d7e54e8ef1153d4d7620e84ff092e402a9adc77d052a381a88dc76b026202b47074ef98eca3be43ee911aa163280498d89fea1a7434c858935912f542c68588990a6b3260c4c289730f6a25c29abd0e922f54d560d38c68a6a7108c2c893518cee4d3e40c8678a69b0fd41fb8d32a6434c8474a534b9ebe0a1c81d53499ab210c494753478712477a9a2c1dd03da078c3c5534382be407273ec4b50982130c3b7878105ae069c73e4e078efa0b5c7035171842e45c29a0c67b101e19fa99fc4c30ed94cf61d683af1a5d4cee1b48faca6731de47e5881520454cde3b687150aa6131497c533595a62e2c5748b7915fe4b949484e8f8ee23a3c70b501ba03648cc999cd910ee536b66d6877aa663157c1d28fae9c031de42f68e00a65f2bec57e8f7515ba370a992c76906324c92723c62f1c8d4cb63b48497083e3f72995ce6f1c51497692e8766a65317c43bc53278b1e476a810c7791bda34cc2cf9020a64b329c9154dad83ca40da77ccef90ec936de3b585671abd3be61b783e71df1492e10c821b25bd42ce1898deaa16f42dc85989d313aa272c4df87bb13793d2638986789a371db43898cce9a5734ac68d51e18ed234d48018d2f1aca478263ccc791e91433e867924a9ab7356c92550d19ab643426e3cdc71b6d434e8588992a497492c8695095a4962d9a6a3cd4715ee2c4a6abcd5722ea36846bc90949b6b36d48ba8dad15094c8e6da8a80a49b36d453f4d479a8e49326cecb171b394b7e03792dea6433d7c3bf531f874e1d9a98ec7790e760b7c3b7531b8ed2155c3b6531987621d9a96bcc8d25ad43c660c90f0a35b46b43be50718f02130483852538ee215849295239991a48e2917c0a9245d48b69168780a0a7414c3b65187a30e1dba892c4571ac6449275cc2771d7144e689c8770a1eb43d43b850ed897e0dac87650ffa1fe1dc2887d10f0efd4c5e7af826ca62b1df416b8f5c9afb3c0c164529f843e4a7a78ccb8117063c646be4fb39f661dc2919d2330eed3fe67fc876a9adf) (ReplayFast.packedGroup 6 0xdc4a0d4cd199a2405c7525239991a48e2a64cafb1b39531e3b892df1d19531636086ab0d01519e3b5856128cd530e9918a94a8b351649af51518ede10ac27f91509e4f18a479354c199e234ca6afc76b0aba11941968d5ea2f744ac8bd54bf8fde39e2a5ec41b268152ee25a8fb120d152e61b98547255152de850945ea96b03846fb54b381c637daa58c4b51f6213a2a57cf030e223edaa56ccf11bd9359e6b38db8a9571dc425a855d1f45454673c87ef22a152a6953942aa69b241c9a689049aa31d9432683151aa1529e3e98fb69abb1db425e85471ab952962a39252a94736bc85154a195564ff2a4fcadb1b85458ea159162a93b37bc6fa516394f62a5455593f5218e2a449fe944115d2458aa4dcb591aa952665389494a92f2bac57f54959e864ffc5449092a04f1fa481354938c52409299dc3a92675403e8078b86a4ff2e0493f8b82a0cb0cac8324db58362475a9b2cc89099e4d9285cd0b91b694e769ce8db4a17742e485d50c5a73a42ea6e0ce451b81359e7228d66a7eb4fd48625491a7ea2b529fed3f515a5434e86993fca73f27e49cf53fb931e4fea9d1ce83274537a69bc8de8a78b4f143bf5487a90e1dea6e3cdc70ef54d569aa877aa8c351843b85415a82a1d926dfcdbf0ee15096a128776a5334a643b9548fa6aa1dea8b8d1710efd5236861877ea6634cc43b352d799224b5a878cc1521e1351690080eaa88b51143b8500986ce402272fce5f0eed4f869f087649cd339a43be522fa45e1daa6ccd25d1b31365e92e8d96a8d751ac6a251b38d2a46caa45c9bf24764e04a1dc9f713e64e7ca1d5489886a3932a2ac907120a51548be5487834e079c7294e4d8ede0e24726548582ba4072a41c55f23bd4ae632892b8a49f493c6a254818a9a150c738547f87a2158c1e58f531bfd3fae79c8c451fd551f64ee9098a8bf517c9c0547ba58e2beca3ccadb15c951966f6910b28ca34ca91cc767191e48e26e3c1a71b1942368468dc69aa335443b252cfa59e3eda870d0e10ae151de3b383890efa1cdc8e88faf23be442c7349043085e167c77f5475993a34baa39c1e71ba6394a780c37f205141de1c290769aaf1d9c77f8d571e0151c657492cd15fe4b94a37cb6d0efa2d6477191689f8b15b47e2546da59e4fe2777ceb5214136466c881f11ddd51ae4d3924ea8d3069c6d65467865a3b6a89fd0a7214a44faa32c59f0b1e40faa31c76f0e6e0e242b3843724054ffe55493fea88b0e942af9444a8c30e946df545fa8ae2772a1fc907120a50fc8be50ed870643b2886d10d226634caa2ec7150f01516e3f58d68a8b335046b854579eee26fa84bd0971a8951566a1934c9b43274c4ea81051b41445e88b8f14a3f7274c4ea9237020e04147b850db96f2436c77191faa8a7274c4ea8107020a3732a28d09516f1425e7399096a89f29cc3b9877515123de4a114df98eca0dcc1f585511bf151365489440a7d349349f4544b810645028b1caff159e4b945728d5b2592458aa24c9f7273d511e5c0938b1705511625a85472059510e4c693faa4c7064c9315441954e4ffaa1fcd41269950f68518eb4a87749346e393e8a01710bc358842109fe402aa1cd0cd15fe4b349729168a5272aac86393f5259a2b4c86a8ae9252550de75a89b29ce73ad484e4f819f0239caa1aca7d152150ce5729431954e4ffc567542f953a067454f5293a5264942798cd431e6150b657292c8a85727cc6e354299d6a26cc4e3542791ba1d943b388f32446426a8fdcb8b214e47ea6c9d25d1b2546ee8dd93fea11f423c6a252d1a35a4b428b4d0d5252245a492854258b221c446684d9f970233845c150e39a5e31ae1c290ec9b7f15847b188071f3d37166e28d7f1b7e31be7bc8a70a29b45343f48e8698fb31f4637818518d60a5c8718d9f0535508e8498dbea8430c5c7ec541f865646c2a0eccc71a65506e3149232a8331dcc0f49004a6071e0438a9302a82f38a4741901aa7571e040d393aa9e6b1db438e8f34a7bb274c9ee89d49f7b1c8c7de541586320fa483654139cde3da2a08cd870ed634cc1958f86a81f167c755540d8ed2125c20e904aa8173bfc83654098b223c4a99dc4cb26753ece7a68fb2a80f1db438e940588464aa2a01c76909360c647844d5d86e61c746ae51bb95121dd43b98a731ef246eaa00ce931ca5366e7a5905ea6770e1c99d4f41874a1d9a72fc3731cbd36869ee8d30a2eb167c3579042a27f35247c0913ea4d7178c9354fc58cb63f1283ecc8d1922108491053cd8b1e4f3279dd327251935e62c48eeaa4733bfc91c832b1aaf1fb47d553db8b124e929bfcca5196241928cccd3f1a6537e683693c927e74f849f98df8a7a74f4c81b51cf859e473a804c4b7201130be48292bb185e34c289fce451ce644fa9c7c3890e6e4ce28e9c77d16da2ddc8e950aba15639ca9f5c781057a0b3c83053e9a7d24fac9c75163a7d642548b1919926fd3e669f48f9927b6355a6bdd3e927d635ea840d3eb22c5484e9ed8f99242549469f59250a1634fa49ed8f99216242046bc8f3b20fa45d46d08f411b3536fe9f48dbe9edf4f6c7cc90b11edd42367cc93db211943169f490c49d034fa47404dc59f324f6c6e2509b9f324f6c84d508b9f324f6c8454dbb9f3236ea847cf9927b6423a927cf9927b6493a6d5cf9927b636aa6d9cf991b65)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c7a98fe302de540438881e90ef2178c89a8e531c52316473794fb1872542ca7c876d084619dc7a48cad0dce469470e8f2b257d3f563258fd4a54350ec3c0877d226a4a8484182090e221b2433c84230ed94a867a981711e1e1df2768c6231bda0c7476853078f0213049835433a58e50cc57d4efd8f02178c77e4f539ea650ec89a828f254234543b352a18ee63d4c3b2864d0a920c7ca1d87810ef2178c89a828f1a8a3f6c6758f091a3232d46f68fd525421d9a68ad0830ee61d9418f864d0a921e043bc85e31cca0e94a7083eb07da3454104877d0e5a3a64056938d0ac60f441e591b11bfe33ac31386cf0d8a1e3268ac773063e193438886c924ee4a8c7ed8d151dfd4a863b98765063e1de473283eb07da3bfc7128e631d553f563a0870d1fa93d4e3b3943b0f021de42f18f532542420c981876ca5433d4ca1d8781254213043b652a1a292539c2a2876c9ea748b43bc943b0f024efc7a99083254208243be872d22d61db27a9c28f1fc608d4a1d8781051e351491691350e223d4c373867908461db27a9c781277e1de438887731a8a178c7e486670cd250843b64cd1837231a2950d083226a1dcc36487810e2219e4211876c9a9f0b7409b8d4ea8431514211942121c53eee3be809d1ff548b69168766a71b15241d28e40a9131de43b784cd0e6239346ac85e31cde470ca44925b1ff548b63b78779071250ec3c084cd0e6239342af91870ef6178c89a828f245a1c443be938d1f763f243a090830cce337ca8091591d2a4cf40548e4121fe15243b292a11ed2316489b94fb1c5234dc0f781e91ef634bc3b98cd11bda3d4c64d85dd1fb54a8673792a099a31dec89a8f6918b206e489b8cd0a69f4d3c9bd4cb1aa021c74a77c42326a150ee3bd943b041a1db42119083226a1c7433c828f24be358c0588f67041a1db42119083226a1c7433c86c90ee6085c3be93c325ae49dc3bc854529de1d9c3b283a506e63bfc6ae8cb120da4b148858ded06263a4c1bf8ddd19e740dc7378dfea95b41a47ee8cad295947063be8b6f1c924702810c779195a3f748108cf319e2129c7a98d4b0f194c366b18e98a5f312f497c51579ac652326a2d3791fc5409e7438ded204d478601891e0a61f4e9487194e719be1bcc9fc905d1be63932a6bc4b50abe4442871cddd21c550eea1d828f046a3f8aa1dc779226a0a3ca80876d08461c7433b867910321df4892854529f232b46f6877b287635741b992191e6a377473e901ea8771dec89a828f2a021db4211871d0cee19e440c877d224a1514a1d876529e6535c3b38c1b18ae31646f8935b27ae4c6460c876ea9af41bca7d80a929ad306625a855f1f4550ee89a828f2a021db4211871d0cee19e440c877d224a1dcc90b8765226a50ec3bd9135051e54043b684230e3a19dc33c88190efa44943bc85451832306c0d88c571ed24d6c3b38e6f0ede501c2af8389096a0dc4987876d0a8a1dbc3bc8389226a0a3ca8084230e3a19dc33c88190efa44943b6876f280e0dc489a84230e3a19dc8a48d45257e32b48ab80ed1a8617ec986530faa2a3f02a1dcc3f0ece1db438e828f2a0244d421186790cee20643be943b0ef60a3c37995091d2a53ec9878f6700ca368c729905f1f6e0b2c0f682cd1af950ee3bd91250a8a53ec0d9914929ce1be425a94b30edd30fe538828f2a021db4211871d0cee19e440c877d224a2dbc5ac87791eea2b6c2a289a72402333c61f8767254f48048a494e6987f2c246d89259215e434c4da90b70eca108c14795010de62f0c5ca914929f627a461f80e312be32b486294870ede26f47999215158a272c4d88f17254e50ea7e0d1491f815456379905f263a4afc6859338a61b368c98654f5816253d2a89cd59090635daa88c4a71ea5543e4af8f329de32e548534cb1863241b4658922a9da33b447844da585a60b3477d4c9f8626444a88fc41f0d6219f28abd1571a66107c95f4cb3883e3bfaa44c77907121cdc7e5855f1eca5224659936a99f707ec714515b9dae478c7f04cb38ee60c7465991df22b633ec99e4fa98bc21dcc1c4855f1bba4cf418b8d731f52447c64f8da51de2456aa77c77b18b60894a77550da2163ae27d4d25d1f51542e98d8549200d54260de81b91f6d541e3b782d7013a3ce2920c76f05ae4902a82c545274a40aa952c9b1254a50aa799d09f28863ccc9fd4d738abe35ca823cdfb208d540e92d8fcaaa031b347f1518988524622a7fc0b11a5953f66b18e94a9f70a3c91494f51d2953e66488c95083e4afc33b54f7a3b64a8c6f654f5815234b2a79c03121dd53c61068fe2a9df44dc6f854ed89821514a7354eb8bc61de26a8c76d0eca35446ae8ddca96f269c4d894b70ed953a67dd881b1f71539e81587f31f8152e6a5c876ca9cb27749cf54898ede1cdca4454e382e6394aa70c76506360fa48174d518eca0eac6a84fd7a4b23f5aa6fc38920a14fa69cf93e89ebf3d7c3bf53ad902a4eb2a6ecaab27e9536ea1394d9a7963ddc3b64fd7a13e510a6dbcdb70ed54bce9798fd6a9af01946f8528d9ae234fc9af4e8b9bf63a2aa69d4d3251951363ba8a891ef25132a6ac4cd1f91534e2c591da99a33e446684dcb86fa39e26e0cdc11b95534690084c120bd533e781871527f145463b7855d096a4542a66c71d2835515e84c94572119532e9cf90b8a837) (ReplayFast.packedGroup 6 0x34dc6348e5303d207bc3b99425202e43fc9798231291202747fe931d1f9219a433394210ed94bce3c090790c46189c3a087430f1a1d9c80b81e90ee616440f792f31ef643a464d8fdb1a3235447844f7b83d21dcc2c8878120f21c4440587430e823f247bd92a30a1e40ea80bc1e90ee61c443a18741075e14448748f7aa5e71dcc2c8871125e6405c18b90e9254530fe3b3876d0a8a108c61f4ed18c4e3b429c7d38f0ef153e6a7c8766a61f4de47f154f9a9f21b8437a86eb0de6202c3a18741051e1de498787650a920e9483b94151aa6085c10682ab0efa398c8968fa90d861fdc92f9129281e19ec0568d630b124e3487f947f20da0c4c697842926ad354e9878765074a1524a7c86e10dea1bac379880b277e0a3ca7e91491fc63a547d193791ece3d342af876f1aa61d942a483a5282a44b4887916f0ee5354e3be8d531b6a0b5c04e8e6f29f64e54716516fa7220c7c1b78ceb281d44b63b28549074a505472b8fa91cc54c3ea7c86e1261e085c1068223044a1df489b8d0b0ee646543b6530fa61e53e437086f50dd61bcc3a18741277e0a3ca7e91491fc63a5487f8f671ed239bc89685450ed944b67208f4d0abe354c7b38f691cde469405493790ef244b489b916f1d56188c81084230ed944b66858e531ef61dca6a9c76f0efa4d6c6da925b29f63f2c0718d532a0d4c3ea7c86e126324c3c10b820d044a1df46858773232a1db2987d3190a2214ac3bc94f90dc21bd437586f30e861d041478fe31d2a4de40548f671a16074c72987731cde46947bdcf7b0b22189c3128ed1083e4afc34154f9a9f2083410b877d044a420c9df828f0ef24c3c3b28549074a50543b68d5d0e3a108c1b98d1d1e223efc89681a71ece37bc92f8d3527b653da896c7650a920e94a0a820d0846377c7589083042e1df473187791bb6442c8968d3327121b1c3618ce70a0e3e4c8ee8d231cd1376e3bc862906fe376c679512da25a395aa07c7791bda503c6994d1d8eca15241d294151bba0c4c83683e72216347493b85f70be638f268ec5f90bea38f2731c7650a920e94a0a87730d921644326831f2722447c77c8e651fb6502c7108e5707d60fb473185d90e2e34742fc878d1a423aaa987d4f9041a085c3be8225044644dc68587730eda545638e91949a1753cc6f84d518a8a1db2a7cd4f9276e35443b283a50ef20a3ca7e93bf2a023a547b3876d1aba108c90c94d721c61dbc2c48cd919621df2a5dc76f258239327d4cddb234a39bc81b4d51a9f24edc3b6854529f253cc0f48d51051e53f49df950108461c747ec8cad210a3ea43b6871d0ef252ec79586251d3a39bc74a8f671ed13ea63b78e9501523d9c66c8df1206e3ea489b4c3f9fb21db438e8f150cf244542c492bf06fe333c1b885170a4e4e947888c9719a63eaaa7cc77329f230fc1478d451aa253f4a468fe31ece342c11993f89a173d9c3b685450ef21dcc3b784b529ae41a498c94871ca607bc2c88423195a409aa7cc765074a3ac43b650698eda10747ee8cf120d130fe3b98c3f0ee616443bc828f1a8a3544a7e93bf0eda151438e842319621df46da8e9529f632b4a7c8f6700ca37b47bd8e52987f1d941d28eb10ed935463b68d51187e35449db8f050ef217846a8828f1a164524a468fe32a2a1db42a2828f29fa535c1d78233261d54563b7823327f1342e782828f0ee635147b48e6f0ef21784a7e8d0a987f1d941d28eb1276e1dca66cd0f1296653d28f0d0f1296a52cc89b8d2d29ea4782685c7790eda15142c894210e3a108c25e8ff1199e1a0c656910b23da4afc3be93e5262a342c3b7838926714d4e1b98f349caf442c33f93cd1cad3546147950129fa1de42f085e50eda108c6a893530eda108c2a2828f29fa54047ec90850e3a3c149df81e91ed2394c03294fb1b6a3ea29a9c7651aba315a6a8c76d08461c742a287790bc20a3ca808f0529fa4efc3b985911aa24d4c33c86771ed21df473790f11d2a53d4a1092172966336461f876f199e0e24a8a4c57a43234ba7d4d01d0efa06048ca8fe699bf483c77d8fe8a0a30e242af90511c9a337c7d4540b8eca1524a054cd18d92108c70c51958d924d4a7d2cfa70fe63e92a1dc6c9083219a470c53bfa77e358ca1d8781226a0a3ca7e930d1fe6420c9bc87110cf2108c3b64c398efa02749445249a4b64ce2916d4f51a5a00c470753bfa77e48b4a1d87810ef2178c924908326061db2924d43b0f021d942a485e3249213043b652498f021c447dc91490cd2199c924902aa543033c6985307a292539a9dfd22d28761e0440592ef0ec93d4e7a68131271948b6916943b0f021de42f18f530e5a4efc983876ca77f1e049df91c89ea71dec3b3922d0efa353c7a994f303d24a84539809d16de50ec3c087791eea2b6c5e09135051e30e48418c5b0412086c5ac8d2d226e1c4493b876d0a8a13048b58423172a1cc48ca8f49161233447298c3324be257c4798ac5187a310c0568dbd1b5e3fbc79c89e921a63ccc09780bd017e47e44db923b20d2260c4b990b72176041c8518c571d6a2e04a454c5784b209749c58efb1dd930e67a98c390f820a3c7f14c39a8761e041478c390eda31cca764c39a8761e04388922d0ef2178c89a828f20de54040548c39226e315c62c90751f763da473791a50eda15142118677195a47b261cd43b0f02)) (q (ReplayFast.packedGroup 6 0x1d941d2876d1d6240749db8772a77f4074a4680a9203a08349df877b1ece3da4685877b0ece1de46b180a922ae4074106828f1a8a1db425e8cd9226e34eca104cd9a2ae1db425a877b1ece40741069201015a1d9c6b194f929da4efc3b78cd90efa39dc25e9071051e35143bc8e5303de1644a1084230bc219847934d0b8ee609dc6858f2503023d6a838c5450ed9455e80e828f22ae3a627c4c1fb05aa3e228abd01d22ae53e483885450ed952e67068fb09e4f1c743418f271d4a189495f5071815a539c3b35307a4b63f3aa89cf4d2a2537ce6f98778a03b40743b34f158d921dca80ec76d0e3a108c2a294f9203a4dc478a930708be1174891923120e14c1e78a876d203a53e4a75930321061db4a7c901d0a8a13049834f158eda151438e8423203a4dc41478f151ac6117c22e925f243d3c563b68545203a499c1b8842329f20a3ca7680ad24be45248418ddf257e3c5280ed01d0ef54a266568e56a03b1e043b6871d08461514147901d06e63cd425f92890eda151480e83731e6a480438e842329721dbc1d28d5d0f021de41478f05235e37746fb83130efa452c68e85f3210632c2944d2892106085c11182251bbe1df46a7876d0e3a46542a283731e6a0e94a7c92b90ef24efc147940b0e3a46546858772a817502c9bc86c324be37e47c980ad28fe3e7a944c76d0a8a0dcc79a8423051e53f4a809289051e1e043b6854506e63cd4900871d084652e43b78df71ece3a52944c77d1962162490c93a4a8170e9438e84230cf230f42c4940b06264e9280ec7810eca40743b992890446089468552898f021d948d78779203a1dcc9df876d18d64a247e0876f1dc629cc4d38db124b242bc86989b5216e257c79989b1139a3db485d94f303d23dd456d8bc30e3a108c2a28b5929f20a3ca7e950119623f646568fdd0b12163c8428fe703364a9c3bc876d051e34fc667837f06e237349d28f110122033c1d78c9719a6376c7d58f671e9a15847aa52a7a8ca47148db8cf1254e25cc5ca94d722923c448518def13d217fc75a8df7158a2db4584948a9a9f358c891925f1e8d3f06a7c828f1f82088c1128d0a9f831db42a294fd2a023f02944d3bf0ee607a491292890f021db438e84230a8a53e4147877d042e4494a808fd9195a3f7484294191fce09ec0ca8d4f0eda15147e04d4f8ede0b5c04e8e071a9e4c540c18ce10cee162495391e120c23d9c63b920f2202034c0664fc19f82501a80ec76d0f021c74211854529f20a3c2c886c9232a19e43be9083224a4a9c7e0876f1bee3d9c74a4fc1a106157c25a8fc0a35f1e043bc876d08461514a7c93bf051e3c142f285e11ed2448c8d781e929e64f5c72994e72632019425a84bd1b7e3e7c779876f1e9a54047ec9421210a3f9c0c381811f1e407468551af8ef21e047828f691cde17842f291230eda1c74211854529f24efc14787730b221b248ca86790efa420c8f092a70ede417c25a91af071237cc9249050a787163c9e153ef9d02431a95cc6c72571354692f921ea51309cc0cb8f5aa9af305c60d94d69a1744dc6854cd5a3be3352a6bc22529f5465e0488d309fab152c7ea5163a26e394aa7cd4f90ef54c261b58f34a17f46dc9c28d32988715142118fdc987b107c3588f14a5470dc4a5854078eda501c211871d06e23c5488a92bea9f353e43c092a310161d949778780a84b061c7f352a3a546420ca7c8781101650943bc872d22d61db261fd2591e6550963be94f90f02509499492a32106202c10487111f924c74630821b226e2e545848bc1051e1de456d8f750e621dbc04e8c3f0ee629cc7bc94f31baa257c6968ac51b7a23cc69b8c3d1886434c6d78f3923f23ccc09889b7247627a485b944921761db492685450846137c85f8371261204c44f487731ef229cc05e80bf130625cc8518a891d6a52dc8b15309a4be4c248cb8f1522464afa61fc6c91c32108c3b652a3a9f21e04951877910164722951c76716de53e43c0828f1d2a202c9518c3f0cd2199c99e94d7251253e43c0828f0ef230fc334866729fa4c3ca10876ca5134a24a7c8781229227a41478e9512be07a44798daf1e6636f486989b72476512453993bf244a47e485b90b917822e54a1294fd1fc648a40548dd3158a1de47ba910f16b219a43338adb261e2c24287856112e6428c6a8876d2916498421190e31d6a42147ee831313063f9c46f80cf032645f49f75289a2221db26a8cb831b3e19c465654d7a9ae1db261fd2a3221e0a3c3bc930f29fa30fa951d4f90f020a3c987877325460a3c3bc94fd0cd2199ca10876ca7cb126c7f052a3a9f21e048a4828f29fa4a8c3b99425261e202c9f28d511c82157c3c09329051e3f8c3be876f013a1df43c0871104623f2498e9288a7cb1e0470c84230ed94a8ea7c8781284a0a3c987880b075a14841d790e925460a3c3c093291fc61de43be87810e2208c47e493e5263a3d7470552a38ee61e0470c84230ed95096a12876529f21e0440592eea84b53e43c0880b277e1de4a129083254608243be872d22d61db2951d0831ed239bc3b387790f0253ac38891c91f921df410d92e7226e394c0f481ef20f21dcc30886c90b224a8c6f6831d1ada3f6c6548fa4a02f1c547435425a9f21e041478e95015245247f1930f29fa3da43b3877929d6202c9df871123921df48eb94fb226e) (ReplayFast.packedGroup 6 0x126c6f24f8982660a347c455418bc6378c3bb4fb3a9f24e1a6fccdf91f66480a809d20101ba44f2808c06700524042636c0e701ca0374900877b18da37bc014806b03621de489e877520261daa8ccd1b7233246faa9fce291cde4e3a6a6c1271a9954f690084c11be954ee3b784310aba3ec4a5f55399f2e34f48b24c5398a6024c6985537a4ee1da2a98d5310f0154d69bc8ed8aa674c743988e7aaa6343a43898fc6aa5f3c0c371905c9e971e047a594a6aa5b1b247a4552b834e40fa803d01f23b6384480355298a5a14947e355278efa0b5c10592acaa4b1da422b876d0a8a4de468d8423238a3f72928d4f90ed1501e5678aeb219a4b3486a940724a1548e6ac8437251d3c36963949fa93e2bf2a53c781294e3c32a90c76922463f62a8fc55d1d5154763b283a51d61546e2608547220954663bf9517a9f21da26bec77f04363a527b3cf671d41368e1b393e0a4171dac144920a9bd74f246f54fad86c60de47d65005a4b250f2909d2130ed14c7698e877d0e721de280dd01b226a40126a5c777191632446f685e3203d416610682170efa1da4a8a876c9f73434c4af8dbca10f1da46b180b89b2b1d946b28d94a5134a243b44ed19da21da28cbd1970ed5515ea2b876ca9a71ddc32694d2a45b48b43b55027a04e1dda846cdab21194fce9f987649b5736ac8435011982a4042953cdab254d517ea2f877ea0d341a43b454fba9f61dfa823cc87208d499e3c081a720bd543ea878768a327464c9335157a2ae1dfaa6bd4d70efd53b6a7687709a170e946854d739ae61d9aa52d4a50ee152cea598780a96b52d43c0541ba8361ddaa66d4cd0eed51a6a34877a98fb3d7c63e4e7b8f0239ec82f4fc78f023f1c40b8fb8a55f4abc3b74f9f9f3e1dc2742ce850f0152fe3b794bf20b13f563678fd4a60f39bc9834fa59f4a1d9aa73d4e70ee136d610f8db4a677179499d4c6b8bca31aa8b2d16515e13cce7998768a0ab308460e91be9847309c61191bea38f1dc4260854729cd331e66391c70a22149c82a4f399e9a157c79c5313a62647b2616cd65200d3f467e88c2d1f9d4a861b092a0a58b480478186e51f6d4dee32f8713223130c613b8c309a2b09dc7f1550b8efe083c8874fbb9b3a2bec57e8f75158e370a74fc5491a3138e63bf8e95229238e49a553c58efe09dc9e254e98f021dfca748fb90efa420c74f4df3a40237cc377905e99e753d475051e7a3ce34ca691cd411f2d47768ef8d3298a73d546158c529b2f48f474a52ed841e4bb2a82c77122465412904d2090ee13e9e77f8fa6a2f7109c20a917aa1c31df47ff87af1ff541ce83990e11b2d4e266498ef6a8eb3374a3a54f7a26a41228b2caf3257a45928cac77b03f640da75ac8df0eca23cc3b38eb52426260c4c291b7232a51527d3c6130c2a3e9a9edcc9b257d3bde3b38eff1a660dfc7d34f0b8ece0cb41d78f0aa89713043898fc6a2834504a25807d1ded3c8e3b4876d084612e498d8f23195a3ec2683cd051a0e3f4a87bc06f00e24b7c7c590f6a0431da420b9216a2df1ddc0f3805520914e3671b8d32a68705249a1512982964b9a7d4d25d1f3b4a3c3ba51979d7a3d540179196a01b44d48064c2b9eaa30ac6bb4f9f9f3e201c7ce512d8d921da2731c36d2215354e6ac8d76a0ef543c3b4503b8ed2152422b8e329a331da422b932c9937108c38991149ef743a43c0548989824bce3898fc899531dfc054822520dd3f6e3bf8277041a440a68dc76d09821db421185451a354bf697e8d2ca9ab1e0439794d4a4cf38449334d6d88461c4c33f4f5d901241462768f1ea78f1dcc13b93c6a4932bac86692cd21aa43746e090ab214e501e5c58b7925224b94880d47916014c26984876ca41f10646f3502f8efe4de47fa503f9e061c4c9fc4d119a2240fa981d3030ef141b68368deb205e38448fe904898ef48fc7fa543d92e21dac3b4895f1f1a50f28f0c6310c721e32670cdf30e62417aa45c77b00d6521a7d5c775050e058c7e74ddb9eea2b1a66cc77d19b234c2873c7710982439a953d0872855421670891931f7d49ce26092729edb39bc7e54fc19c22412293ad2750ed9312ea7c87749e6f3cdc3b652f1a5e21de278ad135029e052c78a86789e93108c7a44c47988e312a79bc4c10a8a3cdaa3fc4c11a5e43a420d917a9f2740046ac8ebd1bf31dbc2af9202a817333c6778d32a5731db438e937121d1404e6969011a4864b8a625c777189640448094f17936248ec4e68f16a80b1db42a99404a027312c6239012a32b127c067876aa8bf53e43b450359cde40d2999c64f2665421e92c90af12f6510c4d9908728be1db26a7c21b043244da658cb8b1e4f429c7934d1d8ed2115c8e5514b863e1b2423c51af88ce3a526aec5591c81460620d9180a8af422ca2b4f25937e493a7fbc77f04120a247fb4f27a15a42ac6b352a186f63eb28fec1ef23f946fe4c189850ed23e343b591bf254133f6900939919fa1dba8b1d1630ef541c63b892df23424e62a10c72f06fa13f2981ce6f20d5526e98c806b1c8147068e0949b1711407618e922a98f71de47b28c7aa77f54543be54f9a9f24efc3c0876d203a420c98185e30ef1336677b81611ffd4c3689194eca0631d94326831f206140763b3828f277e1e043b694f9203a452498694eca2af02b47f94d0b8ac244c29dfc767277e))) (q (q (ReplayFast.packedGroup 6 0x157c947877700d61d9499d9393189e557408b81152632179ca57877f1b121dfc94787770bce313c08a85e30f0233843b3855f00d61d9499d8117021e4c6492e907f189e45243ba507f8ed60cb43ba8ddd1f5241fc9a4932126ee184ca3b4d899aae1dd47d48ed920fe1df49bc93cc9c9b356407c8e4c9ccf399c3b5528f8eea313c94781171f515446a888768a51f413c947877d0ece44f43b58c4f22921dd2947c77b251e36243be865f208a04546279533209e4e4c08b810f263201ac3b287670eea157c1c48eff1aae4104998925d0cb61dfc8a48e392a461daca4084fd24724c8469993770a0a16846a98e710e824f8a6c4cc4f022e3ea43ba50458eea313c08b90450efa3ea63bf82871d294116357928f0cbe04546279533022e38e2947c115189e469c94781170eea1df4a999045086e45243b550458efa167c35790451ebe3a52947c115189e39ec07c9533209e4e4c08793190efe1dec947806b0eca1d9c3b68eff0abe3e1c8a792391f513e1e6998fb1070213f2947c115189e469c3be84370ed613bc9c9810f26321dec03587651aae1dd4947877ea0ff41fc3bf504f896a1db29c9d3930ee93d963b7855f07123d929c9c76727261dbc62781170abe0e248278117189e3e1a827c77d0e6e10bc7b2904f0a4a33c43bf8d891d293e1e3bf82871d29399e14a8d76a7274e4c3b2806b0ef54b463b5842d28cd3e763b4831f1fbd466e7ba919aa3ab157c8ea5393a7261dfa8d3c78105ae39ea672cdd325394a0e785876aa93b52743c05485829252129c9c775189e045c9c98e95050e3a548a48f5f19db4fdc3b55393a7261dd46278117022a33b494187811cf60b5c3be911322921d9c74a876b0ac23d7c232832d19c94a0e32f877d050e3a52676c76d27261dec1b38c7f190e4e942a38c4f0ece396c3c0952b19d94e4e3ba8c4f022e3b649c9876ca0ff045c8a487671d2a3d7c143877d1abe444a9c9c7770a8e4de49288d190ed53a7e74f87689f9f12a43b44e698efa48e42448485221639a264cd37919314a3e92e8d59090a4a3a688c58d1a65452e20f914a9e030dbc78050dfa1be3662aa6c1932a993b9e3ba8a891ae243027d3c7670e5a38d4196914f1aae3e9c77393c11a123442627cc4f0ed941063b383ed0cb23eba6a9c7670b3e34cc77f8d5325414fce981903698bf1a043fc867c9a0729ec6814c5b884611e2627cc4f09821e043bf822504464b7c3bd525f851e497a627cc4f0eca01ac3bd4fa78ece167c7d35043934e515a627d0832aba045c3bd807100de1d9c3bf924b1de61df43c087130e5a3f1ca948fc90a461d043a18c4f07ce0fa477391911fe63d7c82187750b3e0a3c8d68efe989f01bc0388ef30f0217b4841955d0e2654a43b38e5b249601ac08b810f2632313c6a985ed0efa1cb43b38e5b0e26151c8418c5b18be4fcc12f937920fa41043578d5724ba3f3c98193930ece1abc88586851aae0ca483f8e34a7271df482186af22164c946ab5041a6f21d9c340867f20823ae420d8d590ee634bc2c693931aad4fce3be872d1fe64fcc7af836d0eea0a3c3b5923922164a0c8d691a6989f4b7c69c8c4f1a5e453c92e832d1f3946469bc8eb922321dca8a7d14f0ecd354e30a86131f5d4b5696a8e511aa5340ea268acea3c34784579555daaba01bc3bd555daaba1dec0388f8b0efd43de1f4831b20d938f618f8e3c9c43345ca2a4f719a2e3dc491b50f386da4f82675c76922463cc63648423242d4a5694a8c98a3ef09dc8fb52bba57646dc79891be9a1709dc147826ea7e737ac9f954038ede1334726555daaba1ddc08a87690ef601ac9ec87650ece500c3ba91490ed6342c260876ca0431da422e9020a8071dd43b6852d0ef601ac3b287690a92045c81791490ed6500c72e81152aba3a647af92eb0ee601c43bb93d910160c7c6758fd9252a43cc29187670efe4c648108e210dd21bc487b90151ab2519c681919125a234bc77f836327c143de3be876b0ee601ac3b2831f0a921d9c7af931921ee1de492d81891c6a30d49d9832d1cce44ec7c34e218a5a045c81792eb0ee61dec035876520421da42a4831f22921daca018e5d0efa0454aae8e991ebe01c43bb93d9101633ac7ec929521e61d9c3bf8e21252a1d949ec90151ab2519c93487789c4343dc3bc925b03121cb475593b31c4238f2934d0151ab21df49348e8aa1e71d9c3bb93d91ba61de469c901524d2356472690f3248a519c3be876d1d17396c7458d2eaa230c7c7ec4f0187ce18a4780508d9926323c64a87790e6e503a84cd213134e427492c8f33296e1db484c908d27ba48dc6a191bea5f34be43b64e059c0a5442aaed55d022e1d9c3bf8ff504ee1da43b9951d0ed94bae975877eaabb01ac3bd52b78ece39bc95b9330aab74df43b5828f29fa1da2aacc6c90ced555e3b48545233955563b68545261145e68bc8e949deb3bd4747555388465482aa8d13502a6442c32f867aaa9f4f2c698d3dd1a614c3698687709f0708247c14cb196f2435c658554d82a23f9aaa5c8031fbd39e673c8df3209d55263bf80ad29194e9e98e872d274d551e2f18778a0633e2c8874eb18eca3ac42a983730fe240c2a78c77f04ee53c29a7c6cd269d55163b4831f233934c67bb92370ede34f468b8d309e0f323c6458769238a500c7848765063a3c1aaa1c76b0656) (ReplayFast.packedGroup 6 0x1dac3bc933d1d5e37b476f832b1bc93316260876c988b0894a438c450eed3ece3bc85a10ed2197c3bb8fb3278616243b592770d62331424d91ada456328c6f24c4b8eea1dfc98c94870eee545c3b58e01189613043b64c4b8efe1dd43b39319290e1ddca8b876b0ef255041d683af1bf61fccab98c4b1ebe0a1c8d687791d5e18943148f5f28221da28d6d1ad267a380c1ea941e98971da43bf820d0eea1d9c3bd9319290e1ddca8b876b0ef255041d683af1bf61fccab9954318964cf469c91892aee46c47558e6f260e3da46f78c291d29380622b876898971fcc3bc95731d5e37b462583d307aa38026f4c6751c413c967378ebb8ef607a47144c4584460aac82c8c44998b1de42f18d331bda352c6628ebaa9b35364792545f8ee6054c94c55758556394a93cd279075e1d9a93ccc1718224c646f8877324f214ac370877b03661de4aba87770bc61db43ba877f0ef61ddc98c8e5328be1d9c6f4876aaaef4624aa18deca4f334dc6fd87792aea1ddc2f1957324f21db2abad319290d4cbe848932eaae71cb43bc5377a6ee048a7cdc2dd1f3544ae3b8912b2949520e3b3933d2905354e3b5813101ba02b46a954098e3a5022756c7790bc23ab2ab8c78109a634dc3bf84571ac61daca7482890a561474837930521de49743b381e91a9e38a43bc8e6f1bb155be3c085e30e623a12823cc891c6a411aab6ccfb0ef55576aae93191c8138866b28fd89e8f1c747a351a7a34e1e026cdcd9b0f01493e9e5924f27063882a4fcac72122527a96bc7130cbe4dec699880f25ad55ae3b3832d0ac2453a7d3cfa70edd55a6841906eaacf358c22b8e0eaacb358c7f9528797022e0c35e928723321da294bd2970ef93e0e1448f829e7f3cfc05d5563a6521e026c6cc171822374c6c64d979b2e1dfaab0d3a52aa9424e10b82baa7ff4ffc5449092aabf1dfc05b8ea6a0571dc49ef8547205554763b785670862382a8a3c77f1ec2451a9adc77d02c64d6a922c7711d7e53e43b54fe18e5a5222aa5d54b1fc1529e38994a6a1032d645b09080a98b1c44a624e8ba40252943b65269851e53e46548dcf0eed4f8e3b48c8318fe1b2418b95209aa71dac3b7877d0512381aa40d31b0a8a3ed2a91d31d0e5a39ea638d3790ed2154c63853cf8ed23f647a49135279d3d763c0876d09723d747e451a7842e469a71cca890eea42f48608c6f249932c69488cb0a0330cac80c54df8e62537a998c1a50eed41063b589711f1a314aa99cf17289140a61f99028a39315143b45243a4864e629a4c6cd1e1d41163bd91fd1ca551de3b7877d042e381a615d0fb1be9313e71b8c4ea00b401484e4cb38eca1da4a888cb31cc94ee69dc877ea3074c3c8c193509897125c6258de49a47348c8b24c638ed20c4c9154e078ed61df498a8e0718c630aa8f0d1e115e149ce32f9272a0ff1df40b0825121c136260f39162a17b42f45448a94a95f10c4a5d504f8efe0a3c74a50a3a4b2428a733c09d1ccd393698e8e4ca52749348608a951d024a4a681c58d0d5e317a952c76f137e03744d389e92549314e4bd9442988b1dcc898c77b202b07a48b1517b9902321464484d122f54a567af9178a00f1ddc7529333200d33266648cd31cc137a68fe87770ac21da42a294f91a3a3a1c783832b093637a29bbc12b02661e2a7a3c6611e8d4a8622b8768986330c43b951758ee215847544e798ace0e2473c4fa78ace0e249015507939627829aec42b26b9483e9e08778a7d331fc3b68547274a0d9c2108fbea7274e4c3bf4c7d9de645228ccd38523314e4e7799148a51f492c7d44c4f989e1d9275ad0a31d6943ce77f90f2aa4b1da49bc876d19365492920c5490eda4e9421183671f7d3d567e78f54aa1b197c3b68d1b0e265432627d37b07ce43ca9e0d3c1189e45243ba53c1a7821d94035877aa7831dfc627811720de4f041438774a783045c62793c124824a3c3b7955d27261e043be877320de1dac3bf877b034e4df40f2876d206e1da47fa85472a5649842118c7d279236049a75393aaba1df47718b6d12e23ee48fc88f31b5e41dc4db90b7251e48ec9e08a7321764e4c98c876b0ece158491c8f97244649045e18b95137e2d64562877b161201ac46e8adb0ed2257ca1e8f8d2702410c9f44d81a26a3f9a9e0c76d0a8e1dacaa2876c9a131df42cf8d0927823602920d241022e313c8378f5f0ed61dfc294852d0a46144c3a087430ef601ac3b28e33205e483c1438774a4834904a83520f8ed201ac3b2939326321df432f872d241e3e9c8ba877d0ece01ac3b29393189e045c08a93191a66355c950832d1a5e34ec2d092df26ee356423d92952029541e3b593190ed21d94a83913109821db2a83c5610ecd4906035877a98571dbc04e8c2b2482541c6228c52a40f2a249918a95217a481c74093fd15d2433496690d515fe4b949488b791716429c6a48d671f0242945c38b7716c24b1c57d8d0315c943ce2a390f2a51f1dec9478777209e4e4c6278117263201c403587650ece4cec2af8389295e362483f877d0e6e1dd4a3b871d0ed951dea3b90450eee1d943b393491dfe4adc8e4855f1a7237bc81b8e931e7648e48a4876aa08b1d9469785a11d7637b491c91490ed551de3b3832d22921daa9a4d08d0eed41fe08b8c4f1f521dd26c4c7670abe1ddc6ab8775211a3ea43be54af8ece)) (q (ReplayFast.packedGroup 6 0x1dc4aaf9159016a1dac717925d0ece36dc3bc9113202634dca4e8d971ed63eac6618f6c9fa7159c2af876b22b21dc273fd3f10ed939ee3bc87811cf6417c3bb81b51cfd344e6878d131fa5310e62187689f0b3e148e25571998e48ea840d15321a62d6456389bf1b5e427c84e923b138e50aca2494c314f652845488ae92882433456792cd22022b94972929121024b1ca4f8afb28463e5c9c193caa1db154caa24c4b862e554aa65c77f050e1dd275ac7690ede4e763b683730e3a501265fd02f047a4ee29dfc9c729c954ce98e82d7291136be6d7944327f64d64a5154b7a96e4d64a9993bf13d223cc4af8daf2886269c6d854b791e6454c4bd94b7197e4feaa5bc769260e1e043ba8767277e27a44799153217a157c25a94b72a66428485b939d28924f9c3bd854512be528ca1b8f8d1d6a3e8c3bf94d729e6556ca658df0997f257ca5154cb80ca3bcaa5bd533277e27a44798fd7134e36c27ebd15312f64fec8208961294554ce4799153198e54cc4b988f322a63f5c663553392f64fec4af94a2a75b4eb43bb4fd78ed2257c7c68fd69cbf257c84f53ad8b221c749d68e5e9b6336c4a99541fa142331c85b9507283d42f68508cc7216e48eca0f5183a3061dfa96ac66325a939a62438e68a7fb2ab49fe5491955a52429facaad27e94c8e99190bc988b4c8c54b524da49a42f2a1ed24d152d4e7e4ef939ea857277ca154fb99f7226d289ecfb9136d47e67dc91f8a1a7434c4da4cc7a1a626da850d0d323f1484e90990a0a13b484c84e509fa42626ca92cd259213d42be92c90ae9b5f36bc84f5043a6f23d7c7f14cdf99be1dcaa87c6c92a1d381e703876e9b5736ac8214ccd999a331a921d2430ee130ae61587809b1336243bd524198fe4902672cc1b19c94fc69f88770aa7712f4a9d54579b56515a93dd27b0ee14d4e9a9876c9aa7354c3b75409a8121dda6c6cd8d0ef53a2e06e8e8a9f073e0c3bf53e9990e4fa2a25d44b0f01498e9318772a187430c3bf4cfb99f61deaa44d4890f01411e6419046a77f1da498387811f6629cc9df895f1b7a434c3b49041227a23cc6d7943d188a52dca6555778656453a83bc5cb0b923f629dfc77f0ef64f5c9db81a71ece4efc3bb4ecdaaae413618e85cb0b8e409aa87c4232216164438e868298b7115c8e28c5aa4f70eac93d5307a60e27a4a87904d0ed23b344af8eb592e63ee43b388f3074a36bc75a90772aed3b363b3950f1d9a4c1c4f4877f0ef641347dc876b1f6629cc65f8c4b0a8a13042af91111c8243b4a468774a1db117422f871308461b248f490ed0eee069cab894d50ef9312e625939d2892504483b88f31b5d32fea8785451d9a4c1c4f4877f0ef607a482689731f721dac7d98a731ca601a403288f3206236bc83b871308461b2489e939d28925044622855f1c82117c22e91e92012257c75a54d58cbe5352766d30713d2543c3bf877b03d241347dc876b1f6629cc9948ecd0de21b7c7299037263201a4032876711e639bc8188daf20ee44f49ce94492822157c3b4854508461b24a968e411936161c8918cbf1976477ca584ecdaa1e4c1c4f484c11f721da42a28ecd19821de42f6930d11ea36bc83b913d136e4e74a2489a71e2d3b363b48ecd24f638d43bc5307aa1e1dfc3bd904d0ed63ecc5398f3300d61de498387130ed2151421186c91a3638649a09115257e1ddca4795289e67420c32f8f32a60f02b4a4687749e6745643be550faa1e496483b55538ed21514aa94eb5a4b23ad2a87c9eb1f7244f44db939d2892269c78b51558bde4552826c9a7209a496485790d323f227a44da90b7273a5124a878f16aa6742dca99504d9f6629cc3ba8769209a23cc6d790af21a61dec3bf950f227a01ac3bc95411d7639bc0f48e531e661d9c98385610a8a34749c090af21a644f438a94f92ade50f44df9188a7031ddc9c087790ece1cc41c48fc30a5e33529c0c9bf282242e49cf8d8d270250f48e1877f051e430ca929156a387069491e504d8ef607a4035877f1ca6521caba904d03661ddc6cb923d050e4bac9df4f3391e636bc7d98a730ef601ac3b493070a8a34749eb8ebb265239bc3ba877911e636bc85790d32106257c799913d0ece15843b49149287a311485c939f270226fc8e1873107124d9467f933d19a94c1e4f590af21a6257c799913d136e4e74a2489a71e2d55de622913d283d46264db923b2702532aa0fd449273954cea99939ca82326dc91d51539b5e42ba622c9b713664f9a7d9c95f134e36f486991f9136a42dc85d8f171e6623cc6d755078ede26f47bb95069ee34f7482a93851ee14dd61c4873726e945ee2808f00989747e485b89a7136944f68fc89b7216d49e63bd8e29298b36a43bc554baa961da283fc77d041241fa662d4f90ed140e62f18778a9b3422ca6c5373a6e61da2875c7651ea243ac81c545f8f9a517c7c55573aae61d941d28766aae71de4ab993190efe1dd466294872a821ddc935852b0a4253143b98f2524a21d9c93c877b0efe1dd4a6287730ece33143bc9319290e1ddc928876b227a07a472982af189649ac28885210a561c4432f957322f63ecc99e5279a362550c3b454c5a98a312c98c94870eee50ec3b454c59896197c3bf87752632521c3bb8591298a33143bc926b0a4214ac3a187410e2249e46228767267a34ec89694fb22a6) (ReplayFast.packedGroup 6 0x41b29e7cb59279e4b3436191e115fe4b94a37809d0432353c6bb88dd047e08ec120909f1caa2e045b794531af5563e3bf919501521da43ba94f90eee02c493487810ece157c3b787791cb61dec6e984230a8e4c3499287b32a024864874958ea4d31dd43bf8773232a4c34056876929f240ac693848711e655544f4895f0a8e4c9405887b315b61de49348fdb1f962a24539897323f244f485b90c50ee61dd47bc90c1158e3a0447994a308461dfc8a98b090ece157c83982170efa3b8cac850738ee61d9c2af855916121dd47bc8b9514e6151c7f1907324c156465b68bc316b22a243b987751ef243045638e810eee2e54539876f2ae251249d794a115d2501c86691bb259a51bc9728aff15e22bcc95e81cb237e5642839cbc30eee2a2447985470ede41cc9fc92231bae269c1da88dd21013f2e3b9877f0eea3f6c5ac9195261a02b43b494f90eee40ac5638a73090e25cc8fc88f322a6555489e90b713d243144af94a30a8e4c9405880a9172a2b6c3bc925d0dea1bac5848dd528d21d9c737855f07ae38344df95711f9648dca24925b1caa06640c98d9f1a464664a1b89c71b92481c5b6918519e5563e3b987130ed2108c2a3910f2a02563488a940aab23269cac88eefa86e3bba96ac1cb237d46563bf8779090e3d3492e91950f021c4c9618ecb1f8e522428e87670abe1dbc707877d0ef217b42f7925d0ed2108c3ba828f24be4b5462b519596121dcc7ab877d1dc62db43bd93b716b21dfc5ca8a7315b61de4243897323f223cc8a99555227a42dc7a685470ed2257c21194a30eea535ca7c828f24be1ddc563906f1fe650bc0f281a71b8e088c13d919522c61d9c9ca88dd2446157c862909f0ede26fcab89595138e563c9038af115e6348c0e6876b0eea0a3c60e8c211d6e465c0fc8f94aa0b3d0c9ff4c578ed2448c62b542f994e328c7ef52658e264992abeca7115121dd44d38ac71ce64e7c71c93af1d02357c53d93fd152255f4a0393cb288250bc698558fab1e36aa6d1c3b524c13dae6228f6a9ccb1da421187f30ab2158c2a395110d924f8c7328da30a3e19543249505222639c42c3867cab371b2468d937aab331dfc8b182112205565e4d3915f2b2156564df89c70ede53949cf8f712b27269c73955919abe563e7b88dc8a80f2b1ca03558d8efe40fc75c9102aa2354443b44f578efe085c7ab551188465442a25c7810cbe512a852cf81172a429286fd0df064d562e3bb8153058a4122a7fcc8d1922325496b539593d6483c4f44d778ed61dbc7c78d77272a53faac4d0390e11561e3b5849b1ee5426e46e909aa9df53bc5b053fda94248149fe5585938e357aa26d44d293140763b486c9265a471480e8d32996342449978b011b3a4344658507f8efa0a1c83f55839eea2b745725581aa86503aabfc1ab0ef555f65388f43292a4ff4a035017a02e1dda6d1c5471b4555eea8389a91e2d50f653d943caaf30b149fc4c29896a1db2aa5c769238a34cc18e954a9a17083468550eb9c220edc8754d1d8ed2151468e4ff7a6f23fda67fc4970ed15496073923ca38747f471454a58ee21304a52507b982643ec83d50f3a1e61d927e1d3cb1ee251aa8c4ca7d1e853d4e37586ef29cd33ce3b78cf3224a027416b8f53272938567a6855f1c294e063bd81e922c5527e3b884c122714cbe997949eaa9b55343b953478abe4d1aa47d4f90ed14b0e841865f20de4b0c3bf54a79e06529a883d1070f014c366b187689a6f34dc3b84cc1850e3f8a9afd35f0ee63de43ba4d719ae21dd2a08ce7f27e9535603292569edb4964820896099873e34a518e729faf25c47eb4f6ba7fa39fe5448a909cf75364a114d1584120a1c68a4d6fa3463f8a9acc4230e361b1c9a855118ed21b24a88539788c64e5a92cd25928864fec9ac90a29abf269c3b68dc928563ddc4df8e72a9df4b1ca9c8afa9b6f1d9c47992231b7555564af8daea1b7425486d528592be427265ec21902c647d265bce6f1d75475e3be828721c1524e3bc837f2925463e364918ea0bb1ddc38e901e99531dfc1448ca89ecf532c3bd4d378a923aa2a8bd5170efd519e3b5846528cd4616a8c929f0eed312e3b486c91895532e3bf865f0f021a6434786612106532c3b891850ede0b5c69b91131a6a1da4891876728ce0a247b3910320ba30ac119876d1e06460c89a91d70ee934de69b8cb7197a197c3c091850ede0b5ca65877121064a14a658d370cbe1e040d38777197a1dc4aaa8768a50b1da482e876d1e06108c94251859a6e1d9c1c48778a9971dfc69b868f21064564a65876f230a444c3ba828722f236dc3b35185870e1de2a65c77f0cbe1e0484182d701ba417c0d881b31b2e0a1c3ba4d378efe197c3c090830eea1dec7d48d370ede532caaf80b501ba5272a65d0830cbe1a3c34c94cb1a6e1d9c3c0876f0efe1dec3ba8fe326f21da48bc8fa90cc619843b8933d230a1dc43b38d3501621dac2b093f10ed946168c28f6718564fe49738f03046653bc3b651858ee21d9c3b594670ac24fc43b654efa26a53ba69bd0831a6e3f4c3b34d378eea197c3c0877b0efe1da4a65908322f23ea434b86990d261a3c69b87750cbe1e043bd877f0ed2532c84191791f521a5c34c86930cc61a3c3308767267a46143b684b5222146163b58d87230a357c8898d6f05ae39ec0898e7e9a6f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x497464884211bae4fe48418e690efe444414793b91d7a3f3c7ce53b18efe4444147904f27724ec48418d0320d64772899c76f22660e1c3b3877f190e4444147904f27724ec48418faf1a063bfa6ccc7810e261cb42f7865f1d094cee25f8f8f190f321c3bf51338ede1cdc89954718efa1de4992947126761dd4584877b158e1ddc9928d99172a535c9fe8ecb11ba23ccaaa90af2142331c85b84b524761d9c91188f309822f0c4df8a890eea4c943be85470ed2257c67595110d92108c9f9909f0b0e19842928d03285e42e471c89c7223e27a4a6154718f021c4c396865f1d0a17b467554c39d02530a9fecd3b19d5530e5ac8adb0ef248dc7cb8dc9218e530c9fe94709b331df499d87770ef61dd46cc9083264a3e3c3bf93df22220a3c11282231d964ee46818ff30ece43cc99d87751b321dfc9ef828f1f1e444484193b9264a1df43588c5f0b0e33aa879d0f31a660c6c6538c709b333e3c3bf93df051e444474a533b8eea4cec6cc820d0efd4cee3c084c126761dfa6ccc7750ef61ddc9ec933b0efd4f6690084c127b14cee7c78c869f8317347e051d1992643ca643d3df22225232642c4c10f014c9699287772a321dd2ac2c9bf2b094ede21784fca2ab257c84f53f391e636bc3b39223267e56568a995710ed2257c84f9594a76339bc1e790371ed24ec2949d571217a51249495325a64a0ea49f991550ef21dfc3b98547264a12fc1d48f8f0ef6069c6e881e527e640dc737920f1f461d9c9db8c850706321ca41877d23a2442c8888c7f26761cdc240877f0eea36641478335277255a479e8c5f2616343c6829022a2ab1e048aa8778a7e71de43bd87730efa4fcc99283a91f1e12fc3b9877b0ede321c0f2877d0a8e069c9db8dd127821d9c81b89e91f46396c63583851cde12048ef906b12e6442c89890832a5649043b451318efe1dcc47995550ece488c3b7958d044a088c89888dd1b7623cc8a990bd0efa3b8c5848adb2b221da2992c77d0ef64c943ba92210ee54c963bd93250efa1dd43b993b70a8e12d40d3877f1ba24c647c781e5206e39bc9078fa3193a444c24091d122221d9c92e9519051e4adc3bc87691fe64ee465283c90e6e108c8918d411f253c867d88f20a64b1df43b9877b264a4fce3ba92218efe0a3c3c084c103ca3e3c2a393df0ef21da4888872d2186197c9dc871308465224a17922126524fca93bc71d0b1249da992c77b0efe1dcc0d38dd103ca40dc90789e90efa4edc77188f322a61d9c91193190ede2c247c787752a32535c147930315b61da44af84231b5e42f499284c1097a564462b8db31b122372992c76908461dfc14795191f1e151c92e911122ea3e8c92f8ff31d7a448cab4942f1a8137369078dc69a831dcc8858eb90cfa3c0c89a8583189234cc6a08fcf1b9a31c49e48fe69c1f333c917d10b2321433661191b72a7149b63b4847d24d9564ea1b95929f1f49747a684871f1e480425a84c10ede1dfc866922f1c1e02c43bd949d8f02085ca4e50cd9f1e433428a85472a2143363ba877f219a53e43b450cd8ee61dd47bc8a731f1e14644f488f322a6121c4b99555096a55c4a248a89275e2b1ca5087770efa3b8c85e924d29ba1dfc3b784c117861e044df85150a2e151c3bc8adb15d243345ca876912be4c9421194a324922c1c9d581a703ca2d643b385630ab2488c65890551a462bfc868946f1b3a2bec5728acf2b2e46ea924c95f29461da45ca8ae9219a2b1c5b6955524921dcc4af94a30ed22e54563877716da1df4aaa827702a64f3c4e3926923762b3c8808ae525ca356c86d92c715f64cbc5788af3257a348c7cb944f039646fc60f8c31231a4f2c61781f1213549265ac92cd249243545678f2723762e2c9348b79138e4a44a1b92e520aa308c8b28afe99632d64a518ac70eee1dd45b6877d178650dc4e3926923762b3c8808ae519624344a27946f28d6367446e8afb15e22bcc69186310c72489489a81bb26b24fe4841912698af1da469d82232a02315a819c9c724d13f063bb85c903ca054c7e09032a39b069c8e65567958e52828e6c2c523993c867908d32a0635104a484e978ef2158c2ac83d907ae387c7238e971a65491e2a387410e1e491a80bc7770bc6405a7c7c7750efe1dec7a6925d090e0a3c3b3855f0ede3e3c1e690310f0246542a3876929f21ddc0d393ab2a2214748bc956704461df473281e722c553de62f8f0329ed3b2e89b9486a8db1e04162946ca06340c48ca851d0a8e5442818d0310abe1d9a818c7750efe0a3c8ca8779090e3d3492e876f1f1e40c464e930d1d96399c3be877f261a146c8bc8e9927723b543899273289649ac93293290ece088c3bb8cd71b12158c2ac9341189e1aac35692550ef6411489b8764a06346542a395109d2f18b474b53cf934e26c2ac9c9bf138e564c9cf558fa9864ff2934cdc91ee2357aacbc9bf2b2e1dba693ca7b1ed54aeea1b92bb213d40ae9d5952b0cfe4454a055585a86e56128cacb950efe29cc3b98adb0ef2121c8fc88f322a6555489e90b71e9a151c92e91950f664c3405480ad01621da44af89e9084643143ba8a8929f23de43bb8ac7218240ac9ef8e811a4e49a43c08bc10e821dec5848dd503ca374c3b3855924460f342af876f2ae251249d794a115d24334ac7908304c24f3c3bb81e502a608ac81892dd22de) (ReplayFast.packedGroup 6 0x49b62af877b051212d43bc926d0abe12d410b93b11f5149b63c087310e2638348888e951a9e420c6f18fc89c1b1e0498c83ad075e378c87494889bfb420c74a52a399264a8a800d0011bfa35647a69202994f1e043bf877d042e469c9148ca6a2bb1da418e915ca9ef53dc33f4ff9aa26348aa99d38528d532d665a8fdea77f1dbc4de8f77277d55e63c081a72af14f6e9ed8eb8a80f0c64a054f7d995a4a6a711c773063e388c7be53138de24c4a806d299260951fea388ee8a22f47e485b89a71f7150867d89420a8ab2e045c191b504ba5152819c6c908ba117c8f44f8384ee3e0a810c4230e26151c36493e3204247a28aace7118bd36ee2e28e369fa73f4c6dd915520654f3638e93cd2216445a789c58f1e254db68db938526d947463b283a51922474273fce7f29214666a8a8776aa8f551ca354fe5a7923f92aa3d4e91ae250fa84cd0991b5535c66138c251ae1544e6458c8d26bd53a66498c9526bd307660e8c1f1ae142669c290989dd33ba43c084c10e2653a4a8993290efe02a498680ad0ed2151421195472332464c3b394e70de251fc364933b0eca1ddc3bd81e727da458c1079102a8ff237ca74877f12be3ba43c095130ef217b42f7876728fe25cc851930d015a1da42a288f3172a1d94aa387770ef6079c5848ac724b227a40549329178242bc3b98a73296e37448b1949b2a16157c1e68b590ede26fcab889072892427c92689c71d0249a4693900d1dc61dd48dd912916da501a806c77d22521dd2727c77703ce464c727900caa2753a47748781098249743bf930d015a1da42a2842323321de47f0877d2a2602743b394ed2a66199c33486e7267a44448ba8f4d07b20f5c7fc8e0d24da1b249f191ab1f5a43a2936d4e92a664c343b490830a8a466493655339dd21de47f0877d2a2653a43bd877f261a1da42a29199084602c405487810e2613043b2953320ea1b248c787772326374c70c933aa0eb544c77487791fc21df4a9994890f0253a43bf80ad261a1da43b394ed0e821d943bd854523321ecc054877303d241d405880a91ba61ddc3b494f90ee941d680a8e530432526c83a8c392b1a496c35c86bf1d2d38663bb81e70efa1dfc10493ed2205463e364877d231e386412a82091871544e774877929d21dfc3c084c10ede1cc4a4486670cd21d9ca90c55f267a4442a74cee90f0213043b2925d0ef61de43bf94e90bde17b43b485450846448c3ba828f2a82497ca4d95212a26325c9ab54e98eca3ba43bd87790efe1e0438984c124ba3f843be82890ed2151421187670eea52347d494f924be53a46be90831a9e1ddca17867f222a3d2492b90ef25c61dcc6b285871fb2554c72c852b1f593f863c0865f1fc140368c9900d2a5953a63c08713098253a2ab7d0e92add51fe242832d28fd43be8778f591ba93ba63b28ee924021dfc3b3918301c603843ba828f209e331498680b129ea1ddc3b48ef326b654046e785450846440c621903f195a3c7c7ec8ccf1f7e33c48428c971a661dec7b493b103ce39bc1eb93ed1c1e4d448898cbb23dd413e3bf91831dd21dd40708765209e0aa4111948f1b121dda8c1c7670efe3ba490087650ede157c3bd8775051e535c9d88e9504463b2c8c18776a763331488893b10eed3f4e4af9258aafb3a549dc8e992106340a9b6d36d237d36563b78f77137a50dc4e3947d134e39ca86fca7129323d0ca484c7d8efe039c63e5383865a438aa21c0dd13d2237c857897b28861d9495295851a2e4e0ca2a8dba9b9714046e55169a5ca2f0c8b44ca7a6b643ea774cee92a321dd27d6cfad1a65328e6f6858f200d3ba67748ca30ee94d1e9a3876699471dfc6518ca7051e1da42a28423285e48ac98693b89dd31dfc3bb877b034e1d94774877324ba43bc6e880651de649b2611cc2328a9493e46f90a30eca39cc927526d8eea1dfcaad877f0eea0a3c3b484230a8a440ca80926124da325c86f8d94a333329c651922aab3739bc81b4ee98efe3ba4acd8774a30753e43b4559ba9f21da2767cecf18853ba6774877a9baf0b3c15d4ee99dd226fc3b787650eee069c3ba88f30ece0a3c0f38dd70efa3b8c5b688df215e2c24a43931900ca01a49ca8ef32a564c3c5ca8e9522f253ec881876912be310c69d94850a8a108c92c8ca708fa4f8c7ec9571217a25cc9d290a3222242141e693ed120e2d64acd9183213e2f0c2c685c7138e4664abe4ee98eee1d943ba87670abe12d414794872632019403491111de63a526ebc77b0efe375c3b494f90ee9375e3bf87650eee069c6eb8ee90ed20b5c2a2876f1fa61dd26ebc777034e529c3bf8e7d1bae1ddc0d394a70efe39f410b8289299632e43bb87650ed215147e9877499731dbc8d386f30cd21da42a286c908463cdc93693e323d232e48828f611c0d375e3b485450d92108ca179341222a502a7e9c77f1cfa085c8a48ea7261a1d9c7e98fa327634c64a43533ba6824454a0551cd84164732899c7810e5a45aaa38c7750efe51c4a7c8768a64b1e0432f8e351fc1446689d93b92231544698695109b334ffc5675471a8e21de43be8d990eea51c41d48367097e1dec3bc8777264a1df47c78547034e44cc3bd8777034e1dd4a3883a906ce12fc3bc93250efa3e3c2a3933b0ece0e149d887770ef21deca3887671cb612fc3ba81a707520d9c9928f8f0a8e)) (q (ReplayFast.packedGroup 6 0x434c78b89b11e0a39bc2cf85a1218e46c49a68cd517062db4a2494a9270a3c6c8dd8d2711be2b3c8bb8f9915ca4b949648d5b212a51445b18b8b23a644fc8588b931a162d62971cd110ee202b43bf55998ef601ac6f781e91ca54a4e7ef8cb50eea34443b887692a92545265acd110ee2522c3bb52cf858a4b3a807d00f21614dce7a29372a68b07e49a2500f9b3e348c8074fdf8eea3f7c753877c9fbf34443b880ad0efd4dce96393729daf478c76b8fdea14f4f4477190a6995f32bc65a4e9ba7f6359a87fcaf115e607240e6918aa14f435485354ef96de1df45c58b8d17022e0c8da8b7704ba53baa3fd0c9292e3ff26e0d3fb1b814dce9fd8d66aa272b94a8994309c0b257c6d75169a18e45dc9669168a14f3e045c590a71acd312e86c8c4a9da31da4768841d1c0a4dca800d0dd2001429e85393fa9a9f42ac6b34db996c236e27fed2cd25ca43549e88c4ba1ba2e2c800cd6721af429c8554d4795f6351a6aacd551711425684a90d69c8b42545bd5291a522435a6dcd29116f535265758b00a1972ba486550b595d22c02850d0a1216942de85090b6a3f347e485b50dd97824372856cbc1215942ae5e090aa9f032f0c86e52c7978642b29fdcbc3215542c68588fb91b7a25ec85193fb13624f9ca2493af29422ba457f92e525222de44e38dc914f62a44a208acf15ca2bec9638b6116ee2e347a28f8123f242dc85d924d1d02431c96690d91a9236e47228bec9adf35bc3bf5409a8121ddaa21d4430edd316e2a28c5aa547322c9514ebd9d7a4002765cecb0ef5535660b94d4a69f09dc9a7502da05a1dc26aecd5d0ee1547ea8f87709f073e0c3bf52bb9b5e4aea6e5cdcb0edd565eacb876c98ff31fc6254cc199821dfa8fbc20923ed43f60d290fc997b32f43be5211a4221dfa68acd150efd484e84f9212aad34c34ab4501198224042897d30d225d563eac78774a13f496484f5503aa063ff28f8d36d254d383634d869d1d553446688877e9f5b3a0486454f3aa2651027d2c76707123e92688cd110eea53e43b44d5d8a7e3572688cd1121061d9c3bd87790eee2b1ca798fad0eea38343bd87771a22088c1128eca9c1b1e045e08fe109821c4c3968b950bde17b499495411f8e38348f88f691a9e4e543a1874115b62db4a3f87791cde35cc5848b591dc6420c47991530ece1da44af91231b5e43fc74d86c90ee63de453986c323c22a249494e9b8ed2108c2a287671ada3df435586ad06fe3a6c7d24fada9e61dec3bb81e71a223eb43bc820d0452083c9d58fe126525662a79c77b0eee079c68890830ece1de43be8289042e086c1048d4f1cfa1e043898fc70eea495c71480b129e639bc97193b90ee61da46b291c92042108ca968fd91dd2161c891852b0a3a3762810c7691cb64082816c7430ac640b2688c7691a2253e43ba4d118ed23eb43bd87790eee079c68894f72af2464c9f687770ed21dec7d694f72af2464c688865f0e26079c21181a7058a412478a823920f63b2a9f6cfe126524fb488154f79a221dec3bb81e729ee1da42a2842327c61b243b387791c1234443bd877729ee1da42a2842327c61b247d6952b26a2161c2c693a51e3e333ca609179051e1dd2704c781264a3f84389865f20fa117470493291c9e4d046568f7d0d123b041bf959b1c3d53069b98cad298134463bd877703ce1da47d6877d05123444abc919322063a549f680b10152374a688c7770ef61df414494f70ed2151421193e30d921d9c7d68d110f021c4ca7e91591d2a32b4a7680b10152374c6c4877502c64b9c87091351e2a556498990e89a231df473e82890ed21b2421185452a563c7c66794fd26e632b46788d110efa0a24211952b262a49bcaac54f7a9ee49443ba53d98b1e1af433b54f78eee1dec3b987670ef21da42a2842329ee4f643c084c10e26443c80a8fe10cbe17bc2f693291f8e19fc88a91231ba23da43a187410d561ab495f949b1cde3a6c1bf91951f4940563bd87730eee1df4144906f016202a46e9901519ca1dd28cad1951dd14f663bd87730ed2108c7d687772a564f64a7b88f322a6257c6d78cc70a8a2b1ca5b81e914e61de48f6902b26a244d44d389b11e2e1dd4aad92251c4232b469191fb283254345e18e0f096a26fc56d89c729ca493474090c716b22b1c5398b95229227a46e48d2715d22bfc868946f1b3a2bec57291bb159d383e3bb877b0ee607a47d6952b0ed253dc8f6842327b24d4489a85450eea556c7109419195a54345e1922523f61de4691828f11e6454c4af8daf198e269c78b89b120562db47718b59158e52dc53987671c1e2e548a4906f0cc619844f48adb2a4251244df924d138e3a046e48d2715d22c24a1c53d98eee069c0f493d9210a562aa7bd379220540ae3bd8fad0eee54ac0d38769084615140f482891ece54f48929501210a32b4667958b1efa40aa8f6c77b1f5a1ddca9581a70ed2108c2a2877303d21d9c3be82892a7a449498a9501210a32b4667958b23da53dc3ba929d29e630ac79986f329d941a66568ccf20d234ca6b0c36d1ac1540e98e950321c150263148371299a50242f390449f5b3eb43b787670abe1de49d887370ef6079c3ba926d28fe46ac3c08fe11c1a4ca46d490369f5b1ddc3ba94f90ed146ae0f381a726aa40dc98c8da8a7631dbc3be87750ece49b43bb94f90ed1) (ReplayFast.packedGroup 6 0x344c3ba4f5581f203dc7aa900a9a071dec3b687731a0644343b287730eda51342a3876b2a2252343ba4d03a1da1d92886c775289a4edc88687730eca1db43bc877f1a061d94689877d275a069c7a087410de61d0c37085472a220a3c9d98e95054a1d9c9f691d1271a156469986491ce243dc89a95369a0743b43b5510da21a1dd29c6d1d127194436a2687730eca1db43bc93ad034e4edc3bf910d1bee2b6c87687730eca151c3b59511051e3a543b987650a8e1daca88828f27721d9c8e88f410efa2d648418d0327da3bfc291855f27c227a41b98ac7172a38c29d9d511051e55f2886c775289a1db43bf87650ee644349ef81a71a261de43b38da98efa1dbc39b84b50eca151c2af94630ed65444a38828f1b5255f49d994e09a273a9c9868f30a21b1d943b68773275a1de287bd0f70ec95386a70910ca0974c34825544d8ef61d943bf944d0ee61db4876876b22e61dc48b38774a89b4edca26876d0ee61d943bf8d130ef21bac37986f70dc21dc43b48553063e107472c87670ede13fca2d918707121df42b390570ed63fdc6714e598ed24d043648e589a271dd43b9876d276e51343bc8d1320121dc43b2954921da1daa804c76f0ece1bd43b290090de61bdc370876f0eca1da479885532a5a1b24211930d194216fc2c68f2123d238dc66e931f1c2a382a689c7650ee64edca2686f50ece1dec3b786eb0dee1b843b8876d0eea1da48768553063e1b24211876b1a263c848b38caf1c45344e6898d071d5546ee1b691baa89b1deca2687710eda1dcc3b290ed1e621dac9b191670ee951363bf944d0ef639dc7618776a89b1de43b487650ee61db47988b9512be2374876897321464c345ac89eb14e242bc92c8cc7216e4314a839449249a26f43b78b090ece23cc75892bb158e52a47408a7b1a4e311456d944d1d4e1dd2a26c77d16da513477194db219a45a28b3c07100de4e4a853d193214d4ede9db87749fef02b47fb52af8ede0e0428092aea8b71dbc25c872f28b6459a7c3c737086e15747c353b7a76e3b0e3b687730ed23ac43b353b7a76e1deaa10c4370ace5082853d2cd159e429c750d47925c9551614182711fc54ede3b9876d276e43b43b253b78ece4edc3bf876b051e55143bb81a70eda1dcc3b28ea129ae3b0c056902122923a9c9dc908304461df4a6392df1a0647448228e3725ad3b0e3b2876b1d420a3c3b89445238e151c8e884c11d86546c986917921ea40b49dc947721060a9492394ff1a064dec77f831b1c6e41b4324913522a9375e15f8dd6a76f1d9c3bf87771cee55140d38df70efa1dac147876d0ee61d9475094d7276e02b48a493b92106088ca6392df23a2411471b910b18be161c71e53b78ed61dfc5ca87652a8a4edc3bb8e7716b2069c6fb877d051e2b1c3b687730ee227a42a391d10ef25444abe8adb1c6138f63b2876919d60d9c71e4e31961232d64b988f314e223748579387198e42dcab890bb2892493474089bf0eca488c3b4895f1fa642fca358a7b19693a8698f83a522e54edeaa2877f0eee069c6fb877d0ed60a3c3b687730eca5114056914929ae55f411194c725be4f7c25a91d10abe1de48228e371a661cdc1c48fb1276d43b68768768aa8b1dfc3bb876d0ee61d943bc87691e62154c21186c9261a55143b5828f1d42535c8bc877d2afa1d9c3b7873704461d943b4831f0aa651141c492df1c2a38c4901836d085e34cc86f8e6f1dad4fb69ef94711aad3cc67988768a5974b2c5ac4f0da1223c32a3cd4791a91464e56d90caa9ef1d0c7e2514b892e452a65acc45289933b67af828f19d9437e111822525be3a0aa26c77d1dc62db4a2690df219645a49668f75214e2b1c65a4dd9863238729a6c8dd11e64a12a79c765074a1524a0a54dfa9be1dba7fcd495233552fe10693f8a5831dbc69792c1086252faa8ed51d0edd307660e8ff89c7b38f43b24e7f9cfe53cc9a64ec38efe3b0ca46545994e21dcc544877515e22bcc95e81cb0c765162774d4151a6540863bf828f041a31ca80cc3e9093640628e4d0d3216d42c691e8e98a27f06246d64e6186fe398273fce7f2337432c7fe8df9233645da714c1f91c5139ee0d981b11b2d3ef63858fbcaa3b133ca8e51d391ba1d943b388f323a536de46e8db70ec951668df94591cf5429e3be8b6d214d55be388956ea43702d46be54d39bda534a722cb611c8a3e6486e8d67243642aa8e9d2231afd400696494ef28a22d649658c4aa9df2d847228f9929de400286bcacf1bf156669728d5b25925144acc90d91c9243745ac8d6721ae53be5c58ee329dd3e6694890d91dc62dba8ddc3e727c14b2e72492caa69b432c5638df91ffa2b3c8bb9441183a348a6fccadb21962b946a48ffc9edb42bc7b65599a5ca356c84a945121ba2e2c86b8d66a2d71e04398916a98db44f491d4f9b83f63e6aa45d0ab1acd3f7e9729177212f2bc457992bd039618d48df9096996b2b3c9728ae521694e663b880d927314a4e3bb9473a8e61dea84bcd31212d35361608d4ca70f257c92c52e39a221dc497180dd270e1dfa971d2e312be36f43b492930ee629cc7d987751ef232d47ef87670ede2a24860877928c625cc39b83891eee26f4688877120223dd456d89eb0ef62c24a458c6d2b3201ac0f48ac511e637e469c8e15134e394c714953f1d0236bc21786890d3a))) (q (q (ReplayFast.packedGroup 6 0x43b47ce8d231f2e0664996940d0d9a3f9272fc77b0eca1d9c91188dd1f3a1e043be877f12be4964479933f1cbe27acabe90af2ae2512485e8769050e34545ac8b95137e1dbc3bc8b6f16123b747ba85e30e2234b4562932720e23e348cf93231d021db44d392ef266e43b472d920123f629cc8b98a7b1a4e25c4864946b2a0a2b3ca7e947f1afe2e045c1825b1a6141c63b8877f050e486c3b5911b229202b4018821920e134b67ce87710efe1da4143921b1a2a1d946c6921d247a34b49dc8d350eda4cdc2118e5b243d3b7658487650ece488c46e8f9d0ee21df43bf895f24b223cc99f8e5f13d655f48579571289242f4143921b1a2a2d645ca89bf0ede1de45b78777158e07946c6921d247a4b7c76e92111c5233ec8cf827304f63b4c9918e810eda269c876909d14e64f2c53d8d27188a3d0a714c77b03c238a276ec7710ed63b7492151f7a47a47da6c6c77b00de3632abec7652afa4e743b4557daafa1dea7a1d19315b62b1ca828f43159e466c8ff947915ca46d460f95392b3147463c084b925e555f63b687810e2612e47ce87770ef21cc43b8877d0eca1d9c72d877f050e48743b4921b08464b7c8298fc9210655f487452bba47a3ea2abed569261e486280dd01b203d53f65848ad1292e566456d8ae4a43b052c90e5053a65237427c2c499093a3e12819d37d294947ee3b4842322f2540490c921ea33f26fc4e3876f2b0a37243b69055233e47ea625d2011e693e767ce8774a46b0db491a4e45a5ca356c72292cb18953e763b98f9d0eda1da47588766a91b25c46bf4f9d8efe3e743b687730eca43b4798876b261a52327cecf9d0ee240cc584895f11ba1d943b9876d21da25cc851876b051e2e54798930d16b227a453890af24b2331c85b90c50ed22b1c8298ea729fa1df4156957d25761d9c47993e724464744a2490bf249a4a9c4d38e8114f6349ca6c9499214d3e7681987790eda1d943b4855320a603743b792010ee643b479886c908461dac9868f9d051e3a9c63e877d00621cdcabe876707123af46b484b11a663ec46b05033a0661d943b9876d21da1daa819d03329de1df47718b6d158e237485789a7239229c44f590c521a61d943b88767244623cc7028f172892493474087730eda42841478b090f021c4c82992010ed2257c87684230aa64cfc9098973172a5524abe8ccf16b242fc6af94d914f6349ca4a90d69dbb1edc76e91a0a9df2b1c46e90af134e472453889eb218a434c3b287710ece488c4798e051e2e51249268e81051e1dcc3b690a127722c243c0871320a648043b4895f21da3cc4211855312e645e45ca9549199e420c5ac8c9b26761de456d90bf22ba4a9ca6c920d14f6349ca4a876f137a464c7bb8d7f29dd40ce3b287730eda1de43b490330ecd427646e87650ece23cc911909ca69b1d943b392232699429e56390a6a57723743b292bb286e23d48e890bea89b432ca268ffd1eea45da992ce51264939fe3c0872d0cbe1c442f18e84a0a7414c3b451ff958e2b6c3bc91ff1cfd414e3b98765063e414c68195570ed949ee93d9530a3ff2e045c191b5288e47fc69f90009a071dac3b2876720a61dd43bc8d030ee61db4819c5490f021c4c21195111e62396ca469032a9df4b34a77521d834a4b9a829d0530ed939c607b80f51979312e9728d5b28a2312aa7fd09f138d51369d78ac714f6349ca2650538ee6414c8768764a0a7414c3b8876b2a921dd2800d35f2a725104567917715ca4b946ad9000a0a7414c3b290ed0ee5414e3ba87710ed6414c8a450a1815e3cc27f5cb81288e08ec7f550538ee61d948768d030f021dcc3bd9053214253fc3be876b0efe45ce3b8924b22e5414e8508d030f021c4c3b2876f0972414a850c7750eca1dcc3bd90a10efe420c3b887791ce24c7c925877d16da43b477187730eca1dfc3b3922311e62e545848d030f021c4c5ac89eb0ee229c446e90af0ed625cc90e80ad051e381471b8db7263655f4663864d1d2619543248e5f23763bfc85b8ac715b64f9c69990c5289249347408faf137e271c3b4895f24d242fca358a7b1a4e3fe2738c7730eca1dfc850917321da1daa7d7c7810e5a1d9c38984b907123f2499490371cde3ebc7d085690ab60ca473894bd1c6953be5ac8ad128f22b9497294ef1bb74b246ed8f0c9927324ca104e379c6e1dfc3b8921d015a0a3c98d9118a1431de468187810ede12e484187130e623f248b58ac70ee61d944f58a71137a23748578f77214243145ca877f16121dec5ac877115b61d9c47992231a26492c3be8b6d1dc638146638e5f2a0e4efca54924d14f6349c5448e81188a5132689c5ef0bda39d47378d130ece1dbc25c877f0ee202b470a8e0b22fe51d47984d13a1da1daa8ddd1bb0ec951365488e7ea84312e4a104d039a061db4a2687731a3a344c68187650eda1dcc3b593b70eea1dfca46828f261a1da46a2841d242d4ede689820d0efd475625a84ff085e4752689c7730eda340ca268d1d0ee61d943b68779275a1dec0d38d030842513468987750eca1db49db944d1a061de43b5877f0ee6085c3be94ff275a1dec0d3842121061ac49a09311223a2b1c9ef85472a222c245ac8c9519220a3c9dc8767172a36a456d8f55196a27a49ca852d208a32ca689cd1329fe1ac47db8f0327d24d043308cea9a271dcc3b687650efa) (ReplayFast.packedGroup 6 0x4db48df83e702a24f24aa6538999164e227e9c9bf0ede3f4c3b44f138eee1c747894ccb9996479a96bd29f1e9541b68578e05198e257c84f53c9a79241b26ddd1591f3a54b46dd92d69dd33e743b281e525b94b568ac872d0eca5054a0783e722b21d941b994151bda3abc78d52b3a2b21cb42f1941523614ad69f390c723724ad495990b39da6372278dc7650aa6396c78d90b31a5d3b1e763876aa57b3a049f78d2715e22bcc95e92d52b0939863b383e71cc145ee8c48d989b1f1d946c791590e5a178c2a98373211a45ec774940f263e3c6c18c85a12a7e38aa7f2c3d51fc93cb679687e31b0d3f961e98dfeaa7f4ccca9f4ee98eca45ec7745159a2b21df47f2877f042e30a43b782d70ece3e743b28d530eda553c8ac877f18521dbc3b3877d2962553c6cb876720661d92a58d1a7240252c26a9c76b1aa60a247ab8ca90ee24c3405887691b9e15243b694d10846539c653876d221e1b843798ccf27b5329e6538774aa9f45647f28d971f3a371c9e087789b2f1dec3bf91590efa3f9410b87711f3a1dd4143921d1b1a365a9edc7691fc645e4a8093daa9d335c4a74954e9b835244a698dc0a2b31d9c3b291590ee20e944f4906f158a1ddc3be8fe50efe085c614876f05ae26fc46e922311e638145b78f9d0eea3de48728f0f2a2e556c3b4895f16b24de43b589711d163e34a79854922ea36cc74f8df520c251acac28ee11e0a3c0c3bc8ded20764c9c79d91db14e63bfc3f39333226a16248c48a89289e55ac6f58b091fce4e94a18909128a606644d48adb201d3cde05890faa2b31dec3be8fe518521dbc3bf821701ba41bc6fa8775050e39ea837c76d0ed21d943bb877f0ece41bc46e87650ece488c4798c290ed21ddc4af877f1fca1df410b8d531f1a26fc8ac897116120dcc79b89eb28d62dbc46e90af0eca1d9c91188f31c0a331c614923b216e1da43bb8eb114e642ec4af8db30efe3f943be82171aa63e34ac9924d158a3e748ac89711b56349c3bc8f751f5a2b6c8bb92e51ab646246cc8ae52592514486c90a916b234543ba50a99e3a3bc48548d67214a3554844944f1b8541be92287749f0746246cc8ae4a82b1d942a99414a89b25c4a35547b961251eca284ffd958e50c28c9cfb11a6610ac27e4ee98eca154c6c78ee898533f943be8f9d0eea1dfc10b82871852464c94f8d8d1b2d464e3bb8769273a1d9284cd2e526a7356c86a8f812222359a74dd49129a63a6a91cd3fb1e673c747784c298efa3f943b3876518521da272fcb871e894e7e56d93f49df31d9477c9303266640da8f8d0af1c0a331c85b909f2176512492693ef1d022bc457992bd1a4e18ec8f85111a7a23e8ea4893fa98531dc42af83a50a9244946148fa29edf515ca6c8a7d1edd324e6458c929f370a4c0998f9aa9ab1dec60894d4a15b2e3485652c7971a4b1a778cb8d1de13d165c68f449def2e2c85654d397164b1aa48cb8b1de1432e5b18b76988b29f46224f81972a3e0286ecb9521b942a65ca90a8a9bb537486553f5a7ea432a740ce812195431ea6e90c6a7cf4fd4863509fa13e4f9aa1bd43727cd4ffe9ff9490a6e74ffc5685441a8822b42954d0831fe930b661687649b8b37143ba54b1a9621dc27e0cfc11f393e1e25a8f86a16342c43bf4c7f8ef607a48b1501ba466406aab7d56f0f014b3e9678780ab2b3814aca5235a46a1db2947d28f0efd475639b91d4a97f52fc3c04ced850e33b27decfbd0f01486e90d877e9907320c63f54a7a94e4aa26bcc7770e3a35e28e0cb6f16c62ddc5c691c126e5452e7c7876a98c71da41b98f350b12318c9b04fe59fca1db281dc7770ed240ec2a484572296534a9c2d385236e3bdaab8d3df0ec93f963be8f9d1fca43943ba4fe591ba1d943b3922311e638148578fe52ae2331c85b89bf134e26c44e39111200a4e7c85c89711cbe1e047998b950ef20e942b092390a8e13045b78b5916121da44af90ed08ae346c9a9909914e648543bb8ac72646349c740919315b63ff4a2691771a462a1a888c7651cbe1e043b38f330efe15841d284c10efa3e7488882890ed23e0c8378d372106455c38994069e671d9472f85470f021304799877706e63cd43b44f338ed61df47ce877f1e661dfc3b3876b161223743b2922311e638148578fe52ae226fc4d389b1138e4d349cf94110ed61df43bf82891fca1dbc3b28e5f0ece0e943c084c10ef23e749e08131223602b4829925d2586482ca448713220e1ca439295290e82148c8a793b90ed20fb4767541193d250ac3c0877d0ef2397c4af89730ede1da47e18a7d188a331c85b90b9264650441448b951cb6151c2608b6f16b2346c9a98ac71ed6464c93d95050ed2108c389877f0eca1d9c1d2854709823e7428e8d632ad255949dc8eb9193633bca05942f1aad54167988a732a0a2b3ca3c8df91c8a4a1c93f8f0d27ba474a799c209221d52c63b283a50ac234dc3b44fe58eca1de43b38e5f0abe1e043988e5b074a151c2608713281a3f943bc8e5f0f021c4c3b383890e621d9472d85471f3a52c43c093c120a63a0c7428e6f21d23ccc94154b18ed21ddc21185e306e653cca584fe59f46448c3b454b1a64e52c2a06c7810bda199c7424d8f897213fc6c754078ed2108c3b285531f3a4de475c9115280d397e72f8774a80f501c7134d238eca1da42a984231e5e)) (q (ReplayFast.packedGroup 6 0x563c74092cd1dee4b948bb8ffd212e50d295dd3ad1f3a1dfc3ba8d8d0ef6456499b87810cbe1db438987790e5a1d9490e8287257648f49dc8ff30ed2492c83e8eb90aa6108c74190530d16389c7378dd8a45b1dfc7ce921d043648b295dcf9d0efe36343bd921d25753f063c084c70bde3f2299bc77f266e3e747e080ad1a161dd27e0c76b275a1db43b484230eca154c99b94150eea3e743bf8769041a054c16282770eca1dec6e381e5034e3ba498f8e271f824f4c7f152138ef21d94a388d729cc71db43bf91591f3a1d94a028e631d71553e9f78d272a9d4d76358935ca66f4eb43b687790efe45647ce877b1b8e1d9c038806f1de61dd499b8f9d275a1dfc3ba8adb0ef61da43bc8dc7278227ac46e90af134e434c47987650ece488c7028f17289201c40378b0922b23b8c5ac9415158e1db406e895f267e484c93493930ed625c47c690ed29b229cc8bd8d2723e251e484c87650ef24eb47ce877f1b8e4c7c3bd81e5034e40dc737877500e201bc3b687691de603749c9876b1cc24564a91903f0846154c32f93db03120a1c67690fd247a4f5481792e8a133469c84c5337a8c645243b5509996da4262a0ad3ad1f3a1dfc3bd8d8d03ca1d943b683730ef245643b387690aa650543c0872d0bc6396c99b8d8f04ee054c96e8e2b0bfa3abc7558d2f24b634d47c58f4f2961363e4d388dd11e61d943b392231c0a1db47ce877f0ef61de43b494150f024cdc9d687751b1e26fc8af876f15b63de42f18715215e434c78b91c91d6229cc85d85531b1a2c247ba915916b23b8c7f084230cbe27ac9e19449249a30f43b58971200a3e34a15943d218e4b34908930d247a3cbc4af921d246e3f0c5b68f6f23a64ffc967521196b22c247ce877515b61de47ba876d0ece1da47588a7311ba42bc4d390d311e61d949118e051e2e472485d94150f02178c8ac8fe113d651249268f790efe1dec99b8d8f137e457c61e9005285650f486392cd0ed63e344b88ee30ede257c7e1918927fe45dc9728d4f1dee4b245b68ae51f364844947944104e609ec7148ed323a53d3e87e923ca59f3eec77b54158ed21d9c9d68f9d0efe1dec6c681e50eca371c0d3931f00e240dc7798e6f0eea505496793ad0ef61d9c3b487651f3a1dfc6e3931f1b1a01c477981e5034e40dc7378775282a2b6c7a792db1ef21db47588a7311ba42bc4d390d311e6381478b91c921761de49e089eb289249344af933f0aa62c247ba837322b22d64771939d1e6a1dbc4df959724024e846eb8df5213a50f4a8482c316da431c66f8e1b279646249ff9177213150563b694151f3a1dfc21187650aa60dcc3bc91590e5a1c542f1927525663c448d286f919ce33c467a95511d724d2c774904b04dd4b3e967811125d53ad610692eaa75b1ddc3b393ad1d6a1e043ba8c3d8efe0a3c3b68715015a1d941b9877922b2197c86193b90ed24f0c61e93371e923bfc2c48f1a9d6b1dfc9d680ad0eee1d943bd87751d6a459ca8c8e8ca75b2b143b287790eda4eb453988dd215e269c8698767244623cc7028f170eee1da49ce89711b6e1dac7c6959312be515c6938f75211626fc8ac946306e6154c79a8c4b1dfa4ea47e1917b292e472485d924d1f5a1dd458492e51ab636e45b68f1d25922b6c5724db996121de43bb91591dc63e747ba8d1516b24a4486e8d67215652446dc92c915b62b92625c77f0ef21ddc7ba87650eda4eb453988dd215e269c8698767244623cc7028f17239242ec3b4939d12e236dc3b58f8d2b264934562895f28ae349c7d6908b137e154c1b9915928c6312c79a8ee30eea1dec58492d523f62db46e093a91f862b6c8bd917715ca4b949648d5b28f63a6a6e0c77f22b21db43bc87670ed6518c3ba87650ed2154c3bb837318961dec96a91fb16da2c247ba93ad14e6237485789a721a6488c4798e051e2e472485d939d12e236dc7c69593249a2b144af94571a4e3eb44df871d1dc62b6c6e0908f22f618949938f1328d6179ca00508f8efe45643b687790ece1daca3187750eca1da42a9877706e6312c3bd92d523f62db45848f75275a29cc46e90af134e434c91188f31c0a3c5c8e490bb273a25c46db8f8d2b264934562895f28ae349c7d689bf1dc63e748bb8dc1213245ec5ac908f04ee083463b92369d37425474d51fb842e37dc1438e7aa5ab1dfc3b687650ed2154c3bb871d1f3a1de48ac872d1cb6197c99b92d5191a324467686b1092e10b4a7891fb25023ae410b9297225e318a96ac7650ef21ddc38e85e3264e1dec3bf84230aa63e741b991591dfe4b5478d931f1d5e35e42c48ded23fa4d3caba8c76a8034e54a0052399f0248e46b34f83a7963e0a654c76b0efe4564aa1832b225e38ba819d0d11def4f449488ef6a9172db468a8b589a9f36e46a74ef7a9223bdca454d4f9dc6353a974d2e91c4d365e97294331e394bb63bf92ed1f39353e84a8d4e9e3b514486c90dd1ace42ac778d4911de24b2c78e54b18efe52c47ce4d4fa1ba52446a754b19f164baa6e0cae51a924b946ad92c9212a51446e04e57a64240bca3391131cad553e8bb909898ef1d9463b8e329aa74f44a4851f9a3ce47e2614cfb923f154fe89e91f8a3cf4e1c89e554daaaa44f2777ceef1abd4f2656d8fba9ffb45dca3c8f751ff93eeea20947915ca3eea8dfd3951b8d4db67ce81e50eca) (ReplayFast.packedGroup 6 0xa1c7538e5d1f524ee45ac90830846326c8518d5f2646400c3bb8ac51aa233446c28cad14e63b8491b8d271f5a2b6c94350038ef61dfc14393b900d63a3c98d916b0ed61da472e84231c4e35947d490831e9244d490d81e71d0651cc69a90032a5a5092a45c31d2a1d517ea2f92ea9c6745ac3b5877b0efe01ac91f80b5016e51cc3bb8e3329161c543bc954128361da432f86c92669522e719877b0efe01ac05a80b70eea51cc3bb87791eea2b1456d8b0913d645ac4b8895f1b7a1dac3b48f8d18a631b4a2490bd0ee629cc7bc8df1249a23cc9f794051a4e45dc9728d5b151246e4a188ae52592353ca458f1c9c671dfc05a80b70eea48fc3b7877d1c6641643bd877f00d602d405b877528e61ddc3bc8f75158a2b6c4f5895f1b7a45ac4b8876b0ed23e3462990bd18da5124479940526464fbc38a95411c66506c5b7877d247e2c24544958f22ee4b946ad8f1d259243b43648ae511be45b490a8ef716b234545388e6aa0b31dfc143877b1f3601aca3987770e2a1de4aa08c330ed245ac3b580dd20b237bc8b882d72126450c6a2904518f245b480b86f923964d9ca4083171e9a46a42e08d011dd60dac697943b239e35ba735d1b92a8d38ce5b7877d0ef61dfc03580b5016e1dd4a3987770ef23dd4aa08ac515b645ac3b5923f161227ac4b8895f1b7a1da47c68c5318da512485e89bf0ee629cc6f890e5249a1d9c4798b5927de50149668d2722ee4b9478e958325922e045c191b528aa49fc57286bd1a7e45ec7198d32a66b45b4a874d4d8efe02d405b81e900d603741068f891a9a4cd46f79143050607748e78e6aa43f1da490f92889baf09846eb8efa9c6751ac71988dea43f116422a921eaa8f23cc3b389bf2862551c6cc53378efe09cc1408fe2aa5b1c4c3bd806b0ed245ac3b58e8f1d2a4c6c841952d266e161c9b04e338aa638ca6a4d3af23723522a89d5132a59345e68b93dd1dda36826a4cadb0ef240c47fe939f1a91384670883b518594eee21187150b1e326c79586770dda4eea6a8c77f050e486c211871522d61dac91f84551aa245e4263836b043247cc77a52e38ed6159c9ae92e29f631dbc25c8fb129be1de2942cee1242a4a126a8d23f08b2354293fc7770e2a49fca2383710c52352c01581991b223602661c76912be330a93bc76b08ae1584aa18e512216471493b93831bc9483e90784230a8a45ac3b584570eee1c749a48c43195a388465151ad8ed634cc8e291acaac355846974ca3994647126a6c1f704fe3532832c76b09364192a02c9bf0ede25c43b4895f1c2e528c9344da38aa6368ca025549937e269c8af4dfd9dde553a9b3c769083a4d9aa89c5c7233942d65628d2723722b143bb9177216a544c770516d8ed20c7424d916d27c933f6a518eeea7cb4f943b44f83863a316a943d2cd22ee4b94ac18f1d250e4b247398f82a32732546488c8d0ace464a750d18922f64e7c75053e5863a4f92750cea12b0553a681894e927fd4b8eaa18d32aa9f4934aa75097a5ca45dca3c909722f5385e7eb89710ed61da44af8f8d294650a28b5c7750efe1dec8b5876f1a2202b403581311c2e4c6c3b492e30f0233f46fe87770e2a0a3caa4914929d64ee48418f49193646f49848fc90b1241a48b0907125e14a168bb8d49a5ca560e9668ef6a2d737f43bb92e30f0212e43bc916b210645243ba5033a16a40caa4bd4972b0635226fec77f015a4b8c3c08d111bfa1df4144877b00d633f438992850ede3a3c9cc8769263646f492b8e9918e64ee484191151ada502c8088769266e4572808c77320221dd2942c779250a1dd2906d38b0ced45768ae920c9ad735aca1f4dfd8efe02b497187811a221dec0358cfd18d255fc3bc872d0eea1dfc0568781051e37f4979524f91e6528c46f8767249e46dc7b88c2327954a163bd806b25c6378c8a4908323a1308e47987671ce6308c94251d18f021cc48e854b98e6213aca5c533788464674364831d26754eb69d6876d0ef21dfc8ac8f9d0eca4cdc3c0872d0eea381425c8eff015a0a3c32f90c31fe64ee43b485530e26474421192351cc61dec994942f1fda07946d6939b1cde3e8277fd3370f023bfc702876d22b24cdc3c084b90ef21dac3bf93ad0eea1d9c9ba85671f3a10dc39692bb04ee48743b48ca925a63ec277fc65f22b14aee702876d22b24cdc3c084b90ef24eb43b3937509fe324c2b38f9d0ef6079421b872d0eca4aec8e892d326523bfc699939b2aed40cea6490329c0b3e743bf8e0504ee1dd499b8781275a1db43bc91590eca1dec6c687671cb655243b587691cda3ba405b80b5247a3e2c6e990fd227e3f8a774cf9d02a61dec3bf82770ed23ba4aa4876b243a1d9c0f28d8d22b21de4396876525d63a6495492ed1d4608447c592df1a6a3a0c8298d2f1cde06142d093c7186a40f46748e1d203216f42e19046a43b3e743bf8d8d0ef648748fb4e0595123e743ba8f7911ba23cc3b28e05215e269c869942b1b62430478b9449137e457c3b793ad0ef6363480281312292257c99f909d282a2db495d922ca00b2a247ce87751ef223cc70290af134e434ca158db121823c5ca2489bf22be1dac4b890051b6e4aec5b69414a8574cdc3c093ad0eda1de48ac8f9d13d64e548298fe0a82b1dd49d68f9d15b62c248ac8ee316b23de499b9415158e269c3b687792856)))) (q (q (q (ReplayFast.packedGroup 6 0x505c93b877721621dfc7198de30ece32de3bd877903d21da4035916b192a32dc6ff4c958ed215143b58457192232526ffc77918d61dac22b85612a861c742118ded1ca63c140d981b1236237fc91e837f1a66377c9e186911cad49de3bd90b100d6521a64acc951a323cb493b9083208539ee8b5876b1c661da46f190b11cf61dec3bf91cd1c661da42a2916b0ed6115c6f190b100d607a43bc95410e5a371c3bb91090cbe108caba8ebb264240bc3b38e6f27ee4bfa73dc7731a3a39ec3bb871520721de4396941b0ece56063b584570ac2560273dc77b00d6521a884c0b7016a44228e6ce330ed215148b5876b08ae42c43bd877f00d6085c8e68775050e557c8b88e7b24364de48848d850ee645b48228778a39b1dbc858877f042e38cc3b4854522d61dac22b8de30ef6473468d84231efa4d243ba4de38ede42c43be877f042e0374719877b00d645ac3b5876908ae15146f18775050e47ecaaf91711cf6486c9bc8d8522121dcc8b68779208b411480b51098ef601ac6f854178efe3ad405b80b51be1378e858877b00d6521a858c76921621dec3c08e3300d645ac3b38de329d6505c3bc4de38ef601ac71990b10eee378c7f08778a82f1e0438a876b08ae1584aa184c118d61cb48998dfb065a379424b8ded2362503c7378371282d42c671987750efa42c43b4854522d61dac22b87810ef61dfc88494eb0e2a0a1c3b78f9b00d6334472e90e504121de408587731fc63514a0d8d1d1faa09d48b68d331bda3a1c2c59233274647f43228e1121d639bc7849141093a12648eb8e25244d334671987690a8a1e04884842319a21da42118b5922d625c44af8dbd0ed63e346298c6d222e23cca51959321721e04719876716121dd43be90b1158a151422b877f221253ac1438b6f1ef21de456d8f751d9a29cc92693ef15124ebca50917725ca560c5c08b8324fe46d435e8d3f250a4ee495f4cd18ee6334464192b89c8f042c3b4854522d61dac22b877f26f209846c2920ea2131dd43be8e330eee42c68b5876b0ed2115c3c0877b0efe01ac3bc9541050e486c26087670ac25354a398e83182a02dc73790b11f524ee4841910918861c4c64d8e850a5e1d0c3a0849d093247147128e4706fe332474890289acb15148b5876b08ae1ddc2c8941b0ef601ac0859557203a359431290069d9b1da468e8ecca03f407c6f4901aa50b043408992cd0ed615843b4845716de1df456287770efe4d7ca509177250a4b9469e958720ca32b477b8d591fd6410a719c7790ede1dec3bf806b0ed238cc3c08d4d1d1e049c06e877523f61df47c4914315b646643bb93452a2a3a6410693eb050630cc3c5534593d61dbc3bd877f12be36f48b589710ed61da47c68c53217a31b4a248e330f02353447994052646466456287771eea4fbc06e877523f62db43be877314e63de475a8d2716b245dc77190d121aa3e046b393fb29224f44a648ae528622a248dc51998ef601ac71994870f0135363bc877b0ede38cc3bf806b0f0203748a18775016e02d46f791cf23f61df43b48d4d233238cc3c0877b00d6521a8e7c7810efe3e2406e806b297e08348e782c12a8a4d143c55545aa8a1dfa6a6cadb1c661e043bd877f22d61dac3b780dd0eea47ec5b6877d13d625c44af8dbd0ed23e346298c6d289242f43b98a731ef2353492688f316b25014771943d1d0227ac8b589710ede1dec3bf806b12be36f43b587691f1a314c636944914e61dd47198781016e02d46f7877311e65014a1e80dd23f61df46a68ee3294607a40ee81f916b242f49268f7915b62db47c49143137e375c9318d17134e39cc9e59189289e4ffc9fa8ffd1f764d4a740c777158a3dd4a508e8122ee434486a8f811ace4feca4893d129922b94a188a8923713a6e74d90d9259648e275aceb50efd38ce3bc876f0ef601ac8b5876b1c6631a43bb8d5f1f823a3ca7587152636506c3b4865f291646727e0c77b0efe1dd4634877729d61c545628d5f00d61dbc7198e8f26362c244f5916b12e2257c6de876b0ed23e346298c6d289242f43b98a7303d24f5c75d865f249a1de456d8e6f0ece23cc3968f75280a46949f78d2722ee4b947e082ab1db24bac8178eb91e9219cc9b8921e9f831cb43bf87730cbe1c547e08cbf1d3209dc9758185045a3fa265fc7150ed22d6477184232b06487c65f8b6c98d3357c3bd877500d61dbc7198e8f26361da48b5876b03ce3a0c63494d5034a517c8018a710cbe4f14a895003a8be27ac3b7877b0efe01ac4af8dbd22d625c43b587691f1a314c85e8c6d28921dd44799405264626fc7198e8f134e528c7398d5f0ef21cb48018b6d18d206943b38adb03ce55b4a6a94871d0630cc0938b092a9250f47ef8e99278a0a0c0c290ff1da62a2454e92b5279646e4a1194e91ffa4dcc7dd865f1a1243b46ad8ae51e3a237c9648ddb15e22bcc6b594589fbf54545638b591dc63f7a9e2c77f02a63a6413b93c5030a00a40bf545f93d61dbc3bd806b12be36f48b589710ed61da47c68c53217a31b4a24877511e650149918d5f1c66400c5b694d5290e2c243b98a731ef2517c5ac8ee3151235227efd43d137e4af469395831fbe3a82a2fc77328be1dfa6afc77b0efe1dd4035876f1c663a3c4d3931b161227ac8b5897112be36f43b587691f1a314c63694492a9242f44df877d16de) (ReplayFast.packedGroup 6 0x3c5ca24924d13d225c4479954d1fae269c78b944916b21dac3b887670ac229cc3b4895f1f1a151489c94a3295654f47778b6d212d526e3bd916b0ee234443b584570a8a526c7295097958e349c4df8777257a4b3486a8f811ace4feca48909727a140fe81f854508ae3d9c9a4953d222a4dbc62151298eea1df43bb8773225249dca5a9380a4ef1dcc8b587711a221dac6e893190ece1584a4f8768a43750d48bd8c6f2861417689a905caa070254a81516b8ed245ac3b5921b24ee4d74979521b8ef6486c3c087750efe45ac3b592f30ef21d9ca318f89202601ac3b491fb041a55149f58c33231655e476c81230256468a8fdd16b12e223ccaa68fd70ed61da47c6895f294650dc3bf921b0ef64bcc3bc876728c61dd43c0901323f62db456d8b591dc632dc3bd806b2436521c3c04cb78eee2b147ba951516121dcc5398cb71f6627aca2489a71bf955e68b5927725e61de43b594630ef61dfc90d8781041a55e43bb90130ace1dd4035923f016e02d4aa18def239e38b48a18e6f1f0e167c9c7521b8ed2486c93b916b0ed64bcc3b38c930ef2518c25c93750ace1dec03595410e6e10dc751927722d61dac9798c930ef2159c3bd877f00d6550439b923f016e02d4aa1947327793a8e7518e2f0656503ca5c87771cde3a0a9ded40f0eed486e3b3921b24ee45ac3b592f319261de43bd806b2a821cdc32f93bd1a661da48b5876b06561de43bd806b2a8249dc979865f23a2518c2b384372a8638bc22b923f08b23d7c990952d05564f5c3b9521ba2d61dac979877924ee159c3bd877f00d61dd4aa082872436326c8728e990ed21dcc91f80b72a863e449494c9b8ed6324c3bf8f6723a245c47539379247e1da464d92e2a5e745ac3b5927725e610ac27f877b0efe1dd43be828724361de4aaf877922d61dac979927723261d9aaafc781042e557c6f7949d1cf21d9a8c9c73109720e248c952f38ef61dfc3ba877d050e486c9798e99041202dc7f190f122d61dac3bf87750efa0a1c9798e99247e082487287731a8a45b405b876724363e443bd877f00d61dd43be82872436495c3bb50f18f0237bc3c08233046a43c47a54f91a4ee1de41c4877b00d637b497094731cde3e4480b52f38ef21df43ba92770ef601ac9798b5922d625c44798fd72a7e553493b87790ed62b6c3bd877f0eea1df4143921b16de3ddc035923f016e1da44af8f8d0846528ca1b8de30f0245c49bc949d137a50a4a7290b9206a3dd49f2877b0f0201aca4353e5958a4f946f88780a7cb1dcc53893e528122c2490a8d952a9d40d68b5897111e655347eb876b0efe1da47c6895f294650dca9f92771eee1dec3be8775050e486c05b8de3293a26f4a1494e521721e048b893791bde108c91f8b590ef21d9c1c4856715b601ac3bb8ac703ce40d44d3915b1ce63e5ca3e932327de47ac3b98a7121da349c46f917721a253244f5811302161514aab8e11294d532647994a31ce62d643b38b6f0efa4f2c8bd8ae529923a6c9e88d4721b2370c7c08d7f1ace51547d152f39d4e3ea43c090830972550439892f2a3d71dec3ba877f00d60a1c90d80b70f0237bc8f581fb03f2085c8b893790ed2108c91f9277253e4cdc96b9525247a366c7818c7500aa36946d1918b1b163d447ec8c55290152763c080dd2939378e3bf8769016e45ac3b5923f24ee1de43b385670ef61dd43be8287243601acaa08de322e24de49d193bb1f621dfc3b487790ef601acaa0871320b21dec0359486a0b341646b291090ee541663be877f0ef601ac3ba80b7247e0a1c90d90591c8d3ec67d88df122da1dca6f1c71324ee1de4398877b0efe01ac3ba95410ed2108c8b5876b247e1d9c2b3877d050e4744841930f1bc63e6c3bb8e3927ca3ec46f694169c731de43be8de31f361ddc7ba8ac515b645ac4b888f32a9a3f5c3b5877f0ed23e344af94a3286e54fc93b8f77137a50a4a7290b90ef6108c03587752a821d9c91f91d1210638e49f78a8909721c4c143930f26361cc4957935f16b20e242b38b6f0ee629cc90793af13d652846e491b928622b9481992151e4a456a723cdf10ee54e8e3bd806b290e1dda7cdc77f0ef601ac3ba8287016e486c92b4de38efe1de43bd806b0eea550493b91d121061df4143930f0e261cc43b4842322d61dac91f87670712378c9f28f9b0b2237b49d18fcc9f371dfc05b877b0eea1df4143921b00d6495c3bb4de38eea1dec3be87790efe01acaa0927723a2420c66087130ed20a1c90d87731bc61ddc7cd92a31c8d3e6e93b876722d61dac91f877f0ed2108c25c87790ef601ac3ba95410e264744841877d050e4c3c90d87731bc61ddc98d8a891eea2b14660827b260e3de45398f9b12e223ccaa68fd71f1a257ca519437016e2d6456d8b6f13d6512492693ef275e52848bb91a10efa39c40b18fb501e203bc8fa51a1a342450c5848c3325ca3c64ac153a39cde4e8a98dc7790e624c6c79194ad282f3cac7554de3816e3752951c4230a8a4a8a74dd4511d3549de3bf87750ede49dc3bb87691bc6505c3b99515216208343bd95451cf603749f58f8900d638cc0d981b1247a3b6413a8c3326ed38ce93b87771c661dbc3b48de3282e1dcca8a877922d61dac68e84570ece1584aa18ded216203749d38ead2ac14dde8c59376aac31da47288c832ac1505e3bd90b100d6)) (q (ReplayFast.packedGroup 6 0x3fbc8248091188e49f4aa84c8fa75a1dc27abd46b2429425e46e8fd3215e4964663909f289242dc85c924d0ef2269c84b4f7d91ba3f4c4af90af24b2331c84f9449216e42e43b28f9d1cbe3f6c7988a73249a45647718b590ed21dfc21185530ef24de47be8f5716da269c84b4c8d8ef21d946468c8f195a14746ab4f578efe3e747ab929f1e6e469a72fce5f275a1dc272fcadb22b21de43c0872d1f3a3de446e87650a8e130472f8fe1275a40fc3b5877f1cbe3e743bd81e502a6443ca8c90c32a16084405894f51baa374c61b822b20913f865ac8fe11cfe512c389940d0ef62c24abf85ef158e1d0c3a0957103ca36b47298e6f27824e543b388f32256488c3b589730ed2257c675906d2246108c53994491aba39048f88f8f0abe4b347e98d2719223df436191e122ee4b946a792c915ca50c454491b899231de43b28c91271140fe3b387810eca151c26092a124a5397e8ac87791cfe1dda7c1cc8f0d923e0a9f3c769063a555a62dcb8317021af462d5215988a52848c4917b29374e7ca3c949a98b71b2462d831d24294ffe6a2916cab1f2a24ac74c6fa06231bc9ff5205a18e48149f34cc392e2330c3b554d3a9a6397c81f4dd19ba2314c3c093290ee61dd495e94b70efe09dc3bc916b0ee21e042608d110ed643943be91330e5a420c9b4866d0cde1d9c98b8561267a438cab5946725a24dfc8d954b78ef237446298781265245ac3b88fe116de1df45ac92bd1eea1dcc3ba8f7915b613043bf94b714e634444b8876b13d21da44af8f8d0a8a30fc584913d0ece23cc9228c6b22ea0ebca5188df2ade50dcac289bf289250f492690c7259a3c7462992bd0ef245ac3b887751a221dac6e8878126521da43b38c6b0a8a13048ba83af21d2115c3bf84231fc21df438a81b929aa40349bc911520d13c765628d2722ee4b9478e93d125923e6457290dd22f6359ca3590ab28aa5242806c77f201a3c3a95ed16b0ee21dd495e87730ef237446298781265243947f0877ca57b314c3c087130ef245ac3b884c11a221dac3b48545257a1cc49cb951f281a3aa295eca7322d61dc43b994b713d2314c3c087691a221dac4af8c3f12e231b4a24924d1ba24ca458487770846151422b87791fc21c4c5ac8ac70efe1dd456d84c10ece23cc8ba940529460eb41d78d27257a43a4966930526f23ae488a8cad28154c163bb877b03522c245b7877d158e1dcc3bf8f7914e63c3c9829299036e2bc454491772372365a754d33d0ecd314e8b587711a221dac629855d096a1dcc3bf87751ba21da422b85451d521dec98c8f25036a069c3b3877725461de43b584570aba1cdc8ea936aa5471df4143821721ca4c3c6c2871d25454daeaa1936a9b0b1da4211871d0ef236146568ded1a663cac74e50959a4e4252629c76f18a61d9c7a98dd1034e1dea7a9c7770e3a37443bc85e722d61dc4688876b0ac21dfc106877304ee3d4c3b484230a8a115c3ba90e529e21df47af95431e5a37b480f83712b0246b4a32931d0b1e066c7528f5b2666316411b912121f142568dc917728624b94572909498a745ac3b88d110ed61d9c2b08b591ea62b6c3bc8a730ee652dc4f4897112be36f43b48f8d18a631b4a24924d08ae1dfc3ba8dd12252179c7ba93db158a4fbc6cf8ee3192a550c6f692250ed6394438e84230ef21dfc10b8f6722e24d247068eb91e8e1a1ca3390e2a44b2db447994051a4e45dc86890d51f02359c9fd949127a22c249724d9f95b629cc8b587710ee652dc4f48d1112e2257c6de876b0ed23e346298c6d289249343bc91291eea37443bf87751ea64f6c56293ef0bce2d64211854508ae1df45b78217269236146568ded11e65014693917721a21dec58481e925ca4f447cc8f811ace4feca488d9f242a48941b8905ca7b7069c3bd51299ba21ddc0d3877a9ea745ac3b887690a8a1dd43b98d110ed613047a990e50efa55cc8944f538e263744155932922d61dc4260876908461514688876b08ae1dcc3bf87750ece53b47a991750ef61bcc98c9573034e3c943be8777050e46949ed5129a2ea1d9a84ad2c9212937463b98dd10ef607a48b587711a221dac3b7855d096a394c98c91390ed142566ad9451212a4442a4dd2cd25ca43549e891119f0244426e8c77f0ee61dec0f4916b0ee234443b58dd10f021d9c2b0949b0ed137468b587711a221dac3b9877b03d2394c03280691de61d9c2b08dd10ed2527c9fc8775225209dca78823727a544a6894877b22d61dc43b981e91ca601940348ef31a221dac3b3856129a237443b491390ef23dd453994b713d225c4479954d1fae3e344af94a3286e5124926937d0a8a52acac2943d15b6527c6f987751ef2431c25e92012a86533c81b8e6f16122d6464a8423259a46c49488ddd25ca3c2c8bb837f294251946998ac503363434a84934f1eb537463bd81e922d61dc498c8e52a9a31dec3b981e922d61dc4688876b29a21e043b3856129361da2a68c77d0ef61dcc0f4916b0ee234443b5821705ae394ca6893190ece158489c8768a223524481fd3fb1acd4a462118ee316b24a447c0903f1ace2db488851298efe1dd43bb916b0ee21dcca5b8a731a2227a4894877b161223cc7eb954d1ba245ac3b88d110ed61ddc3b385610ee607c4a4d87689ba31e049d58dd10ef22b6c032806926323b8c779955b134e) (ReplayFast.packedGroup 6 0x3ace3a08780a9d7202c3c04df7a80637da904d31d297550b6a1687789c871dac22b8561275a390c90494eb0e823cb4aa1877f0ef23acc6f6832d1fca53dcac052098ed6115c9048f631bce4cf2759c76b0ac24eb47218eb3267a44e43b64e439c86178c3bc4e438ed6115c2b08e43065a379424e93ad101648242a0854b28ce3cb4aa194030ef247643968fc51bda1964755878d0d2a3ef26f3cde7086611a476355818ef2178c39684570ac247646f695811cde3ab47558e4324b63b947649062a9ef1de4a7b85e30e5a500c24b8499093a3b7c8ec95811d5a1964721878d1dca1c2c6fd5125a63201cc3b85403a8061dfaa16cadb1eea50b2a01d40319aa1db2a01c7690ef25184a0187770ed61dec71d81e7034e1dc422b91252632521a892d1250ede33f471d8771099a1d9c7b2855d1a2240daa01d4031c761dc2a01ce3b0ed6115ca018df10ecd500ea01877d042e1dd49a4876b224a1dbc2668e3b25624564388903919fa56243a190792632144468c8766a0f344943b7876b0aba38eca4f876c9a3334643bc877b08ae41e43128f851bda48ac1958f0719564cac7d2507999fa41e47e654038ed644943b78cfd086e1de4a018766a24b1da48928cd50ed9449671d87710ed644943be95730ece1584a4f876c9b13304c60a8d889a231bd437d8f629be319a43b88df10cce4cf2892c7670eea1de471d877128c20a1c16b82170ed244943b68d111ba21304a7685450ed635148e587430e821b8437a86eb22ea45b498c9573075e521c3bb941b1da234cc755925b0b3a47d46ac90e6a9ef1cb436a94f69be31bcc37c8f6298231deca308c11182e01946f850e78ee2158487393f10de63fc499e51d9a3b21de297ac73725ea3382970ce6f0ef20e246f692e0a75b1db48b593aca65b1da499691ac99131dbc64494ae9f9b1de41c4932b1f9938ee7ce916b0ed952ee3b3876f071252ec7858e3aa9771d9c3b783891e1652ea67fccff1bc94bde1438d7ca4631e04388923125ed40de67e8779071240da726ce4d1ff533566888c8ea06f40dc7378cd499fb1cc43bc4daf9b5e1dac4b88f8d19f94ac63b887410a964ac27cecc8f0ed934468b58d110ee15186647876c9bf737ec7424c8f991e1dd272fd35f1f2e4252647cc8f275a1dc2647d3ad191e397c3b28e0128c21d9a72fc76b1cbe3e743b295190eee4f7ca348e6f1f1e23744b99387215e397c7ce876b0efe54643bb91bf1b9a1d946478767288a42f4147895f2146488c47995951fa64c8c4df94691cde45647ed8ee327be1da42118b59158e2c242a38f790ef248a4841821716da51c48e395112772360c9c28dbb28d63114a4d8a892869471e3b48c8f0ef245648e3845f2aca1cb4939845d1c6955967ce877f1cbe1dec3b5828f0ed2471cab28a730eca54643bb93df2452085c5b688dd12e64e1c85791bf1b9a323c3b39445217a257c851922311e656547e99323137e1dbc8ac8fdb1dc62d645638b091ef24854a9992589f1f3e3c98151c794e61dfc72f876b1f3a1d94a8c877727be48a410b8b6d1b9a323c3b39445244623cc56d91591fb63b8c8df897312be428c5ac8b09238e425aa4dd4a12862526a914ce5f0ed2108ca6b92291b9e1dfc7ce955b0ed21d942a38c8f1cbe45647ed828f2206451ca8084bf258a48646569113245d49663b287672446257c46e90af24b2331c479909f216e42e4539924d1cbe1dfc1069159221625cc8418f9d03ca069c56387690846151c9bc91910cfa3c0c89a8c4926da509c6d5943d1a4e4e7c7e1942b13d14e7e539877f22b20834771821716da2d645638f9d1ef21de48c4917b273e51e486890d51f02359c9fd949127a2513c9e44f8f9f1e3242647c779191e1ddc9c886291b8e1dac3b493ad0ee2115c3b283730ef6154c72f877f0ece0e942b0925322760f9c1bf8f011cc23be468f86471bd6419c26a84d71a4a06d47258c9920354e466478777275a2b143b887650ece0e943bc8f7513d22374857895f24b2331c6e3897121461da43b58f8d286e512485b90b90eca0dcc2a9939114e649343b88457295656146938fad137e2c2472f91590ece23cc91194f318d63afca358e8922f6525c9728d5b24c245c45b6947b21aa4442930c7650aa61dfc8ac8f9d26f209dc9308c9f2799371ea8c93ad0ee1323e6478f9d1cbe51a473787651b8e4c7c3bc93c119224c0c730914aa7831d9472f8f9d0efe1d9c911895f11ba42bc92c8cc711e6427c85b91bf289242e4a348e6f1b8e4c7c3b484231612154c7bc877922b24f04986851d08ae4494aad8eb50ed625cc5b6921321062d64a8c8fd328e2497c4df8ee3158e4c8c71f8c8d25360e14885912318be161c2c18a73217e3d5a9e0c7791cbe1dfc7ce8dc727821d943b3922312be23748579259198e23cc84f90b7237e512485c931f267e2b6c3b4842316121dec2a98f7922b230643b789bf1e6253fca528f8d22ea3cbc93493ab1cfa3a249918b5916da43b46918a73287a431c96690d51f02359c9fd949127a24b948bb94a120622b1c8c4951928993cc63b28f9d1cbe1dac7ed8f3114e645647718b592a321dfc14789730ef2371c9e0876724461dec98f88dd12be4cfc4798adb03ca069c8df876908462c242a98f7d22e2440c9318ff316da088c05894f521f630ec61b90970dc2390415382a51e72))) (q (q (ReplayFast.packedGroup 6 0x1da422b87690a8a40726b3cd670ed135c63b687751ae21df40b08287042e51843b38f691cde49e43b58e3b0ee24d0c3ba8d710efa085c93c876b1c761dc414391af02c251843b38f691cde30443b98d43184a30842c88c6b0e3a4f9ca5d93e70e3a30443b985910eea35c43be8161042e51843b38f691cde49e43b58d43184a308471d877119160dfc78590e3083654ec83f91d7219e4832a5dd4bb0efa0a1c6128c27184241fc9048cd8a97752ec8eb905b2966433c632938b290a36d497e867718be458c69a918119b63dfaa5dc76b0ece15843b7915129760e24699931d2906478c9458f72a6871ddc6c49355268639f48928c2b0ede39346b98c671ae94f9e38e94610eea1d9c6b8877d050e085c7b48e6f24f21dac2f093e724f21dac71d8d1d0ee14f9e9f3941b234a524ca6a9485263a49c46269266a7cf38ec3b88d4327ce34ca6b8d2790ed638ec3b894610eea1d9c2b08f691cde30443b98d431ae254fc10b82872966433ca5a93f9235e5214781876d0eee333469d85e122c653347bf932d09b63474aa5553fa8c21d9c7b48e6f24f21dac6a18e3b0ee254fc9c79355224a4d1c3b691d51f0d4e3e71d877128c23da473792790ed61d9ca9f83891e161ddc9c785a11dce1db2666c76b1ca21d9c2b08ee7267a0cb46668cff283935c63b394630ed93b9e72890e2aa7f309c6128e3b13d23044538927928c21dd44798fd72a7e43147738adb15122c246b88c6d28924ebc863905f01c60384a428ac50eda27a4636944916da23cc6128c21288e309c8b28d71280a425282fd46120be01a4729505f9ca651846b88c27184a38ec4f48c1114e249e44798fd72a7e43147738a8918da51249d790c715b630845849165224a019477993011e06417c3bb8ac728da52845ac9177259a4b9477154859b123b2c77994849ca751843ba8adb1842309c8b28d71151230445388e3b13d249e44798fd718da51249d79355158a52848bb8c252a7e431477390c716124b946ad8e5303da26fc5b68f6903f207eca238ee3041a269c8af9095228a42ca82fce3b24f21dac3b8905f08ae1da282fd05f263a51843b38f691cde49e43b58d431c761dc43b68e511b7e333468e91b0999b4f9c3b551b18ece15848d88d331bba0cb46664c118eda49e43b58e3b0ee23044a0181a72595304660892790ed638ec3b894610ece1584782920103d2394c89291390ed1304693c876b1c761dc4a308c1103d2394c0348ef323b24c0482f876f1e060b5c3be8e51209a374471d877128da44b43b495570846171c9a8504d8eee1da464195571a3a37748264f059c761dc478281a725971da4aab8d1d2099433e3648768a4f333543b64fad9a4e3eb2902ca892409431e3bc8adb218d53163bd94c524f239fc7b44d538ece0e243bd855d075e0cb478592791cfe504a771cb6d0efa2d647718d52a60f45ac4f490c5260e29c2964ccd50ed645ac3b88561267a4fc2a18d1b928622b9496490cf28a2425486c92cb1e663e02863d0c729ba3dd4ab34fe384ee3f8a946d28d2a7250ca82dc77d05ae026c82d507794e641dc53850cba196534c85592cb1aaa3d126a9d0d51aa63e027c1cdd119163e0a855d0ab258e42b27c0d0ab1f02437267bccf719f2332a927d24f191d33fe67f876aaa1f543c6e8504da09a3742813d0271ba13a1e7438dd0a28b45143bf4c819902322297ad2f519f9316e62d8dd0a40b48143ba53b5a76a39d43c04f2d9e5a1daa9f8d16b27e137866f0945c983345ac60c53e7a7ce37428b6d16d1ba1501666a94049ffb3ff43bc549fa2d6527aa52d16b294a1e02aabd5571ba1506ea0d8dd0a99b53346e84dbfa2d636fa89cd16b2271486e90d87749a3b34746e84c83990637427cfd16b1f3d5456a8a8dd0a60f323c98387809e0b3c14ab14e4d9c9a3ffa73fc1d11cfe06946308c5d0eee45643b8877f0ed2306c8ac87711cfe06c47ce8767224a500c63081a50eee384c3b48ec51d66157c3bf877918ba34ec0e8908d0eea31047219331252a1ff49ba954320c655aca7b4c1b8efa306ca7c877498371dfc60d8c150eea3eac1438fd11f5145660358f9c9cff3e7473f81a7224a01ac3b391590ed21dc42af949f0ed945663b58cd50ed939fe3ba8e7f22b2535c03587710efa1dfc3b3855f226e449497b930d1c821da42a2876c9cff535c3bb87791cfe4eb2a6bce3b28c21dd489b912529ae1dac3b387710ed2115c60c876caad71dac3b3832d2ad6379466991c49acf257c6d74c198ee2151460c50aba156359a998c06b0ee21dac3b4877518831dfc62094f9266253eaa7bc76b034a1ddca7b87809fa33f446c98f3f210d500e0da9562a75b4eb43b8516ba2d6323a614c9a718513ee64d38fb89ba3374464750aba156500c9fd51d983d238ec3b887670abe1db466a84b50ed6394c98c91390ed1390e7218780a5c34b843c04cfd99fa1e02a69d40329a54256a0190949cbf500c72f52c7a8064b1a7c0d4031f014706a0191c0a97f500ca5f551daa3a1e02a36d40328d94eaea0193aaa93f527c3c0555daaba1e028d3d403234d30aea018c2aaa8355043c05267a806499a68dcd1b0f0152cea0194b2a96b500ca5a53f9a8064fe29b2d3650f014c06a0193009d8b3b143c04e419c821e0282fd40320bd519e33387809bcf197c3c04f638cd21e02ac0c7130f01) (ReplayFast.packedGroup 6 0x38ec3b885611ba252d414391b914e231fc0cc8cbd25ce058c6ba8d5902e24c5c76d4fd79ed2518ca8a877d1e06500c3b68cd528c223cc7eb8dd11bee52d46b88da1254a45c4a3195150efa3c0ca01876d19aa1dac71d877128c21d9c2b08df724024d5489291390ed145c68dc8a7118fe4b9c0b89170a3731db466a8a8923723ee44d38e3b13d223cc7eb8db11e2e51249268b091a8a2b6c3bc8777158a42d47ba8fad25ca356c3bc87771eea2b148d7930d28c23c0ca0194632a2a1df416b82170eda33543b58f69151226fc6fb87671d16237c58489711a8a269ca978b6f15b638ec4f4876912be3e3497c924f2a8e4d7ca11942d1b86514484490ca9ed35184781940328c654543be82d7042e1db43b38f691cde33543b58df7240252d4a9787791c761dc4077838923ea32f4785925b1d961ddc3b48ddd2672151420b90509e071db454494632a2a1df410b8f0327f2069c56287790eee3dd456d8e3b13d2269c7dc8cd50ed2257c6de90411e2e51246d888f31b5e4c8c9f7876b0ee234745848b6f299a3c1462d935f21293c0e66a876b2a2a1df471d877128c23c0c9aa8e7d0ece44942b091390ed13c0e6a28f0319aa1dac6e895150efa0a1c10b8779235e4c34a0d93ff1d0d351666a876b1c7634743b8541b99aa1dac71d87710eee1d9c2b08dd1101a192c3228f030ef2506ca8a877d050e518c16b8217235e4c343b48d1d1a8a4d7c8b68ded1a664f64a8a877d1c922dbc56287790eee3dd456d8e3b13d233543b587691f1a374432688df1eda25c48f3895f214650dca2491f9217251844799463134e35c4a93917d28ae4c8c9f794d92b1e45dc58492e51ab643543b885451a3a46bc9868a89286a486c946947b238242246e1842320ee508a9ecc423188619dc9ec8f2b0932127435d8da71d56392c6ac8d2b1a52348476d902507a63e7aa8ac7672a2a069ca0187691d4e1dac3bc91af261a38ec3b885612a861db43bb8c6b299a444aa8ac7691d4e1dac8d7930d28c638ec3b894611ed239bc3b385612a8654549d58d8926aa53548928ef327f23c0c3b68dd11a3a320c21191390d924fc46f98cf726a154563b48767235e4c34753876b1c761dc42b095430ef2518c3bb9515297e1db47818c6b25f2444aa8ac7770ed254543b651138ed2320c889950e9d4f33543b651afa35e1df47538774a35f46bc3bb8e95041a1db4a8a87689d2b3a543ba50cba1b2432a74ac7670eda3a546978eef1d4e2db47fa91af0ed20a3c4b88e3b0ee2479c8fc8f6d075e1dac2b08b0926323d7c3bc87771eea2b1456d89e91f1a115ca8a827714e2257c86290a3286e51249918fad1a4e45dc9728f2d030a2a2454e94309e5b1ddc3bc8f2d20ca37b46e893b52386409c7f285851c064b22777c9a71d2a0a3c4b8876b1c7627a47b6876912be3e348518eee9a5f1d9c3b68e95051e1dac71d87710ac234bc8178779235e1ddc700876922da34742a291391bda12f47ee84bd0ed215146e887791bc2136498e8e271d5a438a7eec4230eee1de48b68ded0ed237447138fdd062e126424e92c91bba3ab474387270e6a3ca2871c31721c534be3b592010eda44e43b451af9c7646bc69794610eda4d54892876b0ece1dc42b0920122721da2697d46128c6069c697822327f21db49aa91251c7646bc9d595351e061dc43b59413234e1df49908e511b0e1da2697d1af034e5184a099463275638ec3b88d2f1a72305c609822501c252d4980877d0eda3c0c9908dd1225a4d548928d870ed134be76594609b0f37443b3876b0ac2115c2118f832272361c9a884bf0b1a161c6978d3325563c2a8d7ccd50ed9518ea31876b19aa1db2a31c76d0eea1de43b794630e6e1df410b8e3b0ee20a1c8d794c51f4e51848a88c111ed2500c73f9279238645b438e8e8698231de47d38f75298a2b1456d8e3b13d230443ba88f32a9a3f5cabd944922a6507c3b78f77137a518c39b877d26f2500c4d3915f1b924c8c9f7877122a215743b38c6b0fde39bc78585e1258214049af8b09096a37445b791710ed2330c89c93cb26323114a7194a114e245dc9728a8928614de671d89e918221dd4479954d1fae55eca249153283e1d9c7378b090ee21de48a8876f096a3ddca3187370efa085c14391af16de4c74a628ac51f4e3dd456d855d137a45c49bc87691c2e45b42a28dc91bda4c8c74e93ef24b647d46ac8dcb1b0a2a2472490e514e2397aa31d4c51f4e1dd471d87710eda518c10b8287235e1dbc25a87790aba1da489c8d4522da4abc7378767071232041d78ddd18f54abe3b784b50aba1da489c931922a237449da91c3255d518e3b687790efa518c3b3509594e24252957c76f096a45b4957914ca4f30a1c10b8d44a98b3e9c3ba87791c761dc43b7855d28c2069c3b3838928263c2ca62832b24f2069ca30873725ea1df410b828723ca4d540de8db5226e31446be52799902377463d84b50ed93e9e3ba87790ede38ec3b894610eee1d9c7d387370efa1db410b8287235e4d548928c190ed13e9e3ba87770ece1dbc3bc9461298a1db47d3935508fe449460c8768982333543b654c59c761dc42ae9461298a4d526b8cd710ef14be671d87710eda15143bb946106fe0dc4a0d92f928063774a098f0aa98b44943d294c49ae31db46b881a71c76304493c94030ee61dac6a18771299a)) (q (ReplayFast.packedGroup 5 0x1db46e895810a8a108c7c186c9267532163bc8de722d61dc43b68c852b023f1a6f3c77f1bce1df4143916b0ee21d9ca338f63267a420c66a876b0ac245e472087690a8a1db28b5d16b0ed94c96992877d19aa1dac3bc876d22d61dc43bf8209050e4a84a7c916b0ee24c3c8b68d1d1f2d53e63bd94f90eda45ac4f489a71f7233544b8877111e6555478b94490ece1dac3bc877f264a1df495094a5050e08246149307191e2b1c6608fe3261e4514741827514e245b43b4895f1a3a359c0fc81fb287a493497085451da648144df924f25f5323e64794f916121db48b589e9134e3ee466a89710ee223ccaaa8f1728921d9c3b587790efe4c943be92a1294a237c143820920fe158461493071ba22b6c5b795811fc64c3c5388c430ed2257c68e8d672aae320c693846b1f1a1514a4f917728c6346a8bbd1772aba0eb49af92e52a823dec8be94631eb945f68be9489137e51ac98e9189218e356ca2892ad251945f664794f90efa241c8be83c7078a094ca8152fba9f2323c584932520fe1df410492fb0ef24b643b8876719aa1dac2b092a11c820eb41d78f7b1d0a4c74956917d2ade26fc1d288df1f1a23cc4f48b6f12e23dbc6378ffd25ca356ca28942d22f63de4a208a891b893a0e3b38cd50ed61584992877d0ed21514aae8e8328b94c96992951d0ee14c963b48cd50ed61d9c3bc85610eda527c1d7932499ab33543b6520595b64812a2ec77b0efe082466a876b25420a1c3bb945d25b24c3c8e1916d1a3a3a1aa8ed16b0ed953e6a7c916b0ed953e63b4876729f21dac66a876ca9f3323c3b787710ef21deca7c81e72a3a1dd46a9877119fa4b243b6958128194b26964876ca9f31ddca7c87710ede1dac22b8cfd1c264d949188c190ed948c61d783ad246153e63b8877f0eee53e43ba4c8f991e1db2983d463260d4b86a3192e0a463518c9184cfda8c633f2a06d46328194c96a319324aa3b518ca8e556fa8c655baa4fd463293d5296a3194a4aabb518caae5541a8c65502a44d46329113f1ea318fc69d0b518c7425365a8c64d927bdd4631ef53906a318e40a8cf518ca33545da8c65172709d4631c254b66a3192d89bcf518c6f34f63a8c63d8a97dd46325f55606a319580a9d7518ca754c85990a518ea31877aa18f4934a1e90c69ffb2b6c7fe517b94e245eca4693729ffb3ff460e9176a8a3514486c8ef11f0145ee538917b158e53e43ba54638efe1dd4a318e3b0ee25184a8a877d1e06500c6fb92010eda33543b587670ac23da49aa912522721da27b4cf6928c23c0ca0194632a2a1df416b82170eda1d9c6fb8cd512e246bc986876b1d1623cc7eb90552886) (ReplayFast.packedGroup 0 0x77522d61dc466a876b0ed23214a758de7264a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x42004004000000000000000000004000000004004000010100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x42004004000000000000000000004000000004004000010100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x42004004000000000000000000004000000004004000010100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 52, 74, 86, 122, 206, 218, 229, 234] 0x42004004000000000000000000004000000004004000010100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

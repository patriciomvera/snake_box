import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb956b236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf21d432855) (leaf 0x142854))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd8daa248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba15426845)) (.fork (leaf 0x1c629451883) (leaf 0x15787e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x130830)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43d875) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe5dc4250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c678c7)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11762726c)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61b43584b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x114a27)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdf5b736c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11161b434)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106605262)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18628c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x12a8a4)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ee36270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea394628a5)) (.fork (leaf 0x1d21c434865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11d80a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x85)) (.fork (leaf 0x15a2744680d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf7de825a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x134838)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1035ff3fc)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043f861) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x129822)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11ae2e26e)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x16625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfe5f525e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe25bd24e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x114621440)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1bc2782f) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd55a3246)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f63cc758db)) (.fork (leaf 0x15623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12b8a6)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd219c32829) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e470881)) (.fork (leaf 0x15a2744888d) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf5de4258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3946686d)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1da1b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1025fd3f8)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe6dc638a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac678cb)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x118e2a26c)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b9370)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11361f26a)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123816)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee5d5254)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb355f2bc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1398c2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21a432849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc05792f0)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5602c)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x104177) (leaf 0x145683286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12681c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x110619430)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d638c6586b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1318b2)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x138840)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758730c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xff5f73ec)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021c437851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124818)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822844e821) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15626c45883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x124e42274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba56d236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf4de2258)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1942a845)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x101dfc260)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021f43685d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe65c5388)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c668cb)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d61bc35863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x6b056)) (.fork (leaf 0x16224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdfdb836e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e88d)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x111e1c436)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x107607262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xed5d3254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb255d2b8)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11fe38270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea39452865)) (.fork (leaf 0xf21a432829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbf57723a)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x87)) (.fork (leaf 0x19a2b44680d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf8dea25a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10fe18268)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xce595242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x103e003fe)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x20220438861) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63cc6d8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11be3026e)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a62cc49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe2dbe37a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1722dc5a8b3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e22442)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x108a0f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13623c45883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf0dda256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13a844)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d21c434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbd5732e4)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x20238460881)) (.fork (leaf 0x19a2b44888d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12d8aa)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xea1942a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb035e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63b47586b)) (.fork (leaf 0xe21b42682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x121812)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644b889) (leaf 0x151872))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe3fa)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc8250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1378be)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d61ec35863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc4d82302)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12f82e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394568a5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x113e2043e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1922a444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xeedd63aa)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4561234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5b036)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdedb624c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10716d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122894)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105e04262)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11de34270)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xe21b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x102a03) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb214424809) (leaf 0x128820)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba354668c5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1368bc)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021c428831) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd7da8248)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb8569236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x125643484)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd95ab248)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x15629c51883) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10ce12422)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744a815) (leaf 0x150870))) (.fork (.fork (leaf 0x101153) (leaf 0x1308b0)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11762744c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61b43582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdfdb824c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2b44e88d)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x111e1c268)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xecdd2254)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea39462865)) (.fork (leaf 0xf21a432849) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11d88a)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7)) (.fork (leaf 0x19a2744680d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf85e925a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc33837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1348b8)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac658ab)) (.fork (leaf 0xda1942682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22844c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e00260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2022043f841) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d61ec3584b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc658523e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe2dbe24e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac5d8ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x114e2226a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19623445883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf05d9256)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12363f272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3a472865)) (.fork (leaf 0x1d21a433865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c470881)) (.fork (leaf 0x19a2744888d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb024a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xba16c2684b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13783e)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc4581300)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfcdf23e2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe0dba24c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c5b897)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x10815d) (leaf 0x113e2026a)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x123896)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19226444809) (leaf 0x149862))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee5d53a8)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11a804)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5702e)) (.fork (leaf 0x11318f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43b869) (leaf 0x145683504))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12689c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110e1a268)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d638c5586b)) (.fork (leaf 0x10316d) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x122814)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105603262)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1388c0)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c72869)) (.fork (leaf 0xe21b435865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc7d8830e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb615429843) (leaf 0xffdf825e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021c436869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124898)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10ea1b)) (.fork (leaf 0x19626c45883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x125643274)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xd219c32849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbbd702de)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023f470881)) (.fork (leaf 0x19a2344580d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf55e3258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde19c27847)) (.fork (leaf 0x1662ac51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c54869)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1025fd260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc6250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11862926c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x72064)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xe05b924c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345688d)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1358ba)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd2d9e33a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1328b4)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19224444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeddd4254)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x139842)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21e434865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbfd782ee)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4e01c)) (.fork (leaf 0x19e2444788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x144e82286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110619268)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x131832)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11c63126e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc758723e)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f725e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe35bf24e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021c437869) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd65a5348)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227448821) (leaf 0x185703604))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10ae0e264)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15623c45883) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf15db256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13a8c4)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 10 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d21e434867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf75e725a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10e1ed)) (.fork (leaf 0x1ea1d432855) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b124a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x121892)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc838e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11a62d26e)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12f8ae)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12789e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11462126a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x11e23445883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12b826)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61b435863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b839) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdf5b724c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11161b268)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc3582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x153876))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04406)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e635270)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1b435865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1005f93f0)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x104a07) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1288a0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3946a8c5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x116e2626c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x20230440841)) (.fork (leaf 0x16629451883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10c611266)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2444688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb8d6a236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x125e44274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dfe7958b069efb3cac5824f7b9e562c0a7bccf2b16013c8e7918afa9eef3c8c57c4f759e462bda7b9cf2315e93dc67918af29e2b3c5456e4f6f9e2a2b6a7b6cf1515b13dae78a8ad69ed33c5456a4f679e622b32790cf2115053d967908a809ec73c8453f4f619e4229f2796cf2d14c53c9e7938a529ebf3c9c5284f299e52291278ecf2914853c6651a8f191e3a289a7aecf1914453d6e48a85189eb30a8c34f89269eaf23647aac6af10513d4e3a089249ea30e441bf4f4f8d2a20dc3604f4d980a301c7a5c6b112493d265f38efd17d13d1e0cb891a9e8b248402383131b8e03627a1c0d51b72036a7a0c8971236014c4904f3f9002200c7784f3d91e2218279dc17b0bb53ce648f82f51b860bf279bc9190bb2268c2eb4f3594b62974789c543011a248a78acad11df62b4a791caef15e23c7e48d81350b4e247278dcadf12c22b8278bcb0b161a3c960b4891a9e572bf47818afe9e672afc55e8a9912b62a6a798cf31155e2aea798cf311e663c845428f2f14ee3cac5338f2714b23c9478b8f1b1e3e3c8c78a8f131b2e36544f44f139e2627da78acf1514093c8e7918a0e9e3f3c7c50e4f1b9e3628b278bcf1714793c967928a4a9e672a1c54b4f319e423cbc7968aab155a2a6454d8a8715262a0c53a8a6314b6255452e4f199e32284477b8a129e333c6450a4f2194f23c0453d4f2f9e5a3cac5324f2d9e5a3cbc7908f1d1e3228dc51c8a31144a289c5108a151ce2284a797cf29148d3cb67938a549e573cac7948f2514913cae7938a569e5328fc77f8a409e4f293477c8a4e9e4b3c5c7908a3a9e2f3c6c78b8a2a9e373c7c78d8a1a9e3f3c8c78f8a0c9e473c8c7928d951b26279a792cf1313e93c8e78a8a029e433c5c78e8a289e2f3c6c78b8a189e373c7c78d8a0a9e3f3c7c7908d931b222792790cf1313e53c7e78a8a009e3b3c5c78c8a169e2f3c6c78b8a089e373c6c78e8d911b1e278a78ecf1313e13c6e78a89fe9e333c5c5038f191e3636346c589de9e373c4c4f64f199e2a27ea78bcf171e32363c6c689e09e333c4c4f74f1793fa3c5648989f89e27243c4f54f11801226840054f0f8012267c0054f0d801226740054f0b8012266c0054f09801226540054f07801225fc0054f05800a25140034f03800a250c0034f01800a25040034eff800a24fc0034efd800224f40014efb800224ec0014ef9800224e40014ef7800224dc0014ef5922a24444984ef39226243c4974ef1922224544964eef921e244c4954eed801624340044eeb8016242c0044ee9801624240044ee78016241c0044ee5801624140044ee39202002a770c8fd00153b7e474800a9dbb228c0054edb8fc2002a76cc6bf000d3b5e35e80069dab1aec0034ed38d72001a768c6b7000d3b3e35a80069d9b1acc0034ecb8d0e000a764c68500053b1e34180029d8b19fc0054ec38cfa002a760c67b00153afe2de80069d7b16ec0034ebb8b72001a75cc5b7000d3ade2da80069d6b16cc0034eb38b62001a758c5af000d3abe2d680069d5b161c0014eab8b0a000a754c58300053a9e2c080029d4b15fc0014ea38afa000a750c553000d3a7e2a880069d3b153c0034e9b8a9a001a74cc54b000d3a5e29a80029d2b14cc0014e938a62000a748c52f00053a3e29680069d1b14ac0034e8b8a52001a744c527000d3a1e29280069d0b148c0034e838a42001a740c51f000d39fe28e80069cfb13ec0014e7b89f2000a73cc4f7000539de27a80029ceb13cc0014e7389e2000a738c4ef000539be00384ed000939b600384eb000939ae00384e9000939a600384e70009399e00384e50009399600384e30009398e00184e10001398600184df0001397e00184dd0001397600184db0001396e00184d90001396600184d70001395e00484d50015395600484d30015394e00484d10015394626680089c9f132c0044e4d89920022725c4c50011392626180089c8f13040044e45894e0022721c4a50011390625180089c7f12840044e3d893e002271dc49d001138e624d80089c6f11f40044e3588f60022719c479001138c623b80089c5f0f0c0044e2d87820022715c3bf001138a61de80089c4f0b040024e25857e0012711c2bd0009388615d80049c3f0ae40024e1d856e001270dc2b50009386615980049c2f0ac40024e15851a0002709c28b0001384614480009c1f0a1c0004e0d850a0002705c2830001382614080009c0f09f40044e0582920012701c147000938060a280049bff050c0024dfd828200126fdc13f000937e609e80049bef04ec0024df5827200126f9c137000937c608480009bdf041c0004ded820a00026f5c103000137a608080009bcf02ac0024de5815200126f1c0a70009378605280049bbf028c0024ddd814200126edc09f0009376604e80049baf026c0024dd5813200126e9c0750001374603980009b9f01c40004dcd80de00026e5c06d0001372603480049b8f019c0024dc580ca00126e1c0630009370603080049b7f017c0024dbd80ba00126ddc05b000936e602c80049b6f015c0024db5804e00026d9c025000136c60028023000d36be0028021000d36b6002801f000d36ae002801d000d36a6002801b000d369e0028019000d369600080170005368e00080150005368600080130005367e000801100053676000800f0005366e000800d0005) (ReplayFast.packedGroup 6 0x3cd652d8f35122e022c52e513b83ee247289cc927078a3f4289bc129034a067a89ac91b035201147de51339722087c5c951319252403c897cff3114d44b65348fe314d544ae55e8abf225315dc2b98ef4a24f020403b5125925222bc4588759201d37d648d81971bea066a891cef522433c04779511f923e1f0448f850f0d9a1bea88ec929118617d4457511b8c4e18947d8511991d621ec431511790d227244315115908a20ca889cd1708223462888c7eb221f21dc433510d8d8e21d4433510b866e1cbc48f51098dba1b8c1bf51079a2e103468c51059d1e3bd2880c9232202273c3b85103a1fe18ec80251018ed2248a87fc63d0c7e3ec287ec33906663bca87dc91f08ae3ce287cc929114e273c45750f78402247287acdd51bb2079a879d0e9124d43c64908f8b1de6011c7f850ef925223643fa88a6a1db1fb43f78ef0a1d7175448c50e9918a24a2873c3b3070143960e081c31ddd437e48f82fd1e72249c1f283dd1c4a437a871cf9f006602fa870c8c10fce22c286fcdff1de5437670c8ef2a1b715b448b50d992ae07aa86bc91902a6246408b81a503094356103811703d9434e7cf8ef30066031a868c485041607a2867c1c300ed433610381c1021a07b2865c6db0dc23bc2864c0551235431e493844307960f72862c927078e0f7c861c40708123bca860c7350e763bd285fc9230ede26fc3b850bd9f160bda85dc76b124542e640c89269ff724943c28ffb0ef542de10381fea16b07dc0fe8df72167082477950b190fa21dc4408927053e0bd2857c089017942b668b883b1a3142ae3cf87a11de942a643a86cf10c5429e0f3895303d5429622a887f123d428e493840902320f8a850c0df213f3bd47828f9ea13b15e42bd8934a13717a42f28934a133179c2f68934a12f246c490904d08ce40ac18581971c3242566fa8ef29fe71d6c7f950938d9a3bc2811cd571ab2408c4648922a1231e743cc8ef4a11f1b3c4008862a11b1a343478927211712341a8508992ca0672843c6331269406644b9018a10b20f44208934a107402445350818efe249283fc7f90fee3bc283ecfb10df941ee1878920a0f32d1c5ae5073972208345c9502fa05e36fc6d99072a0ef1dcc49150759d223a947785073a0d6246a750c78513561e0a74fc9171d3e3a842b25071882e24ca837c91b200e259c7de506da00a1bf2835c27101bd41a62e090678b261622832c8d91f6620b2831cd431e163512830c97b047d3fee74d8ffaa0bf345c68c8845108e3bd2818c9250d5e2364818505d8cc609b4768505b92b2036282cc8ab137622c282bc38113260df282acc7f1921414e66f8f0919c141266b19048a05f246c8178dbf1b66414613880d8a09f3e943bf503da07a247a826c92108ce0c3a825c74f0eae0df280ed01d1ad9412680e8d6aa05b40b449150479e1a24d2822c8d5119e24d2821c91f1da63b5c37c5041848225e411e503b9232198c81d5027854a409a81fc8db0b4620a281ec7130e161bf281dc5c71d6d409e34e89269d6f24642ea8eb70ba540de81b89189d3f3a7c81350398b8e23cc4345027a04e3bd2758ceb11231408646c9020a06f3af475d85d0a06b24842338310a0671f4c3e0837ea06340243bd5027923e3ffc76a86f8a05f24a4817892501a237046da8db3204d40be1d98920a05b0d544c283569fff3a7c7ff502b9236119c7de502990ce277443250279236401c7de8f1f12ce227480550259a2e102c68c50239aae123c6ac50218d5e1dea80fc91f0df6271437c501d9ace3c346b4501b8eaa3cfa758ceaf1d62174280cc87d0d8e403280bc60b0c123bc280acfb3114d40263aa9008a02723b44815011923e1cac44186fca01f181c3028ef0a01b23d43fa886aa0171fd47ab50098ea63bc2803c1a112354016394872b1269400e3e987c107013b463388fc29fbf3f7c48e4ea1923e3a847d88ef51da21be2800c3e1130a0f8a7ffced11de93ff6492878313a61df27fdced91de93fe634c88c110313e467c889229fef3ecc7ab4ff5923a180c46d861a9fe71d647784ff192423fb44c3830e9fdf12ec49487f510d13fb618989209fd7180c4944fe99e1a12a27f3c3b312413f96090859d124d3f8e04b891d0a9224927f0c271048d3f7e3018fcc9fbb0f3c7ab89289fb7246433185c71fad3f6634586fa9faf2464287887d0ba53f5616482c31ddd3f4e4908ef51f621a8c3904fd1924e0f741f28dff080e3bca7e7c91b0266118c7a34ecd8ef63b343c04fcd923a237430d4fcb9df617f42c885889f93247409382009f8f177c2f28fa49f8b3bec2c885c30b113f0e0df82469f832494356877a9f7f249446c87410ef53ef60cd891a9f7718e47d84fb9918e232c1a84fb7925222bc4ea88aa9f6b245c044825101813ece3fe87ff1de13ec639687271de93ebe49086e3112e1c627d6c925067e1dec7d5c8d912513ea62b589169f4f1f543ed89349f4b1e2c7d24f919f221dbc7d2c78f1de93e8e2b789169f4302540fb4f9f81c603947794f9d91b224927cdc73f0e863bc27ccc91d040225a40fe4f97812a247446e89249f2b0edc492878b0f093e4e38f89209f23248c3b58ed10edd3e3e19e833b1ddd3e361668f509f170c6418f8ef29f1336246cc4f499e922fca7c3cf4917e13e167a48bee9f073d245f64f819e922faa795cf2b1611)) (q (ReplayFast.packedGroup 6 0x451e8a38d3f227e34d28a3d0631a913d767ae8d3d227e34ca7aed0631a8d3c7678e8f2d19b93c768298ce89ebf3d7c7968cda9ebf414c6734f359e6a3cb466b4f35a0a6338a7b5cf6b1e6a3d346084f35a286307a7b5d14118593dce7b98f6b1e9a303a7b5d14318393dce8a08c2a9eeb3dd47b98f4d18193dce8a18c1a9eeb45046144f7d9efa3dd47a68c0a9eeb450c60c4f7da282309a7a4cf491efa45dc5eb4f7da28a2f927c3cf871efa45dc5ea4f7da28a2f8a7c2cf851efa45dc5e94f7da28a2f827c1cf831efa45dc5e84f7da28a2f7a7bdcf7b1efa3db45738f749ef73c5c589512da25a3dec7b98f6b15c944b678b8b109ec33d848968f351ebe3c747ae9146a4f714447938916a4f333241cd8cc6a4ef0eec49087df1249437677e891f05fa3ce486e828ea1433f8c2a290a0a4eb05c448f81731c0242f28a9c491091a454a7f3c6d10dae1b1c7f3837ca16b42d448e50cf9df2025486752739df6058c096810aa4e3093c08e81eaa22b1a9488a4f0f9e1e23ac47f50d59df2025403b515f9186457a86cc207022e436486a50679df6419a870d0e1125142de48e8127216d49be77e8295078e0a3a936c7d90fbe0e12809cefb02c204bc0854f119e22404a7eec3c51fb93b463318ed09fdf12dc7f7526b90e22244433526984ee19da7e1c2511f853d3e7828f4ea4cf37146dd80dea4cb245c2b489a91f45498e11f896f0485498678184090252069408c814aa4bf24640c0895d0305416e82d80dc9d9b3b344925001a002249a92ecf010159496e311891ca4b3187c48e52578c42247292ac61d12393c1e7838680a4a7176c48c525186a2248a927cefd0d11493640d8926a4971c6449052499e1e131a923c0c1122d49162b38916a487159448b52418ad2245a91fc771124548f63c18924a4771df449252398f0a249291bc76d124548d678f89150b5148ce77e828ea4631dbc4914f099e121f8a917c703123d48b6380891ea4571c8c49052298e422482913c71b1241489638e8920a4470f7449352219df6042a90fc34f124548761a98922a4370d54491521986b2248a90bc3571245485678185bea4273be403b5211818a245a907c0bd122d48360618916a4170bd448f52099dee00a2903c19d12354816179891ea4070f94493520187b6249a8ffc3e1124d47f61ef8926a3f70f8c49351f99e06052a785cf0b08fd47de0cc891aa3eb061c48c51f3830224628f8ceff00d547be0be8918a3db060c48c51eb830a24628f4cefb0b11479e0fd891ca3cb07f448e51e383f224728f0cf0704fd477e0ff891ca3bb0c3449051db85fa247a8ecc2fb123d475e17b891ea3ab207449351d38ba224628e8c5d91231473e37c891ea39b174c48c51cb903e249a8e4c6fb123d471e78788fea38b1bfc48f51c3862a24828e0c30b124146fe3c08924a37b1dec49251bb915624a28dcc8af125146de7888902a36b229c49451b3916224a28d8c8ad125146be4548928a35b3be429b514b9e22133a793c03b0072247c28a89189edb3db47938ac71e662b245578ab3153e2a1c8a54f27955e3c9a8d5c1bf04de09228d4cca52122329a8d3c17f1231469649488db0c0643e28d1c5eb1f49468649286af1f7d467e48d8163233b04b47a3519b9236049c0d88198a333246c09381a5200d465e13c804d01a93fe67fc8926a32b0f3477751939b8e3bca8c8c869138e21828a3d14714653c9e7938ab6a047408c6ae518fa046356a79acf3514bd44b68968a6ca31b2244434518b8dfa247a8c4c1c7224d461e0f4896303d9461634c8772a30734e444c8d3aa303046c70281eaa2ff316c1908c5ca24f3be419e9126a2fb2e443148b92a2f732943c88ca6a2f33e3c1ca8384a2ef2f3413b8bcaa2eb2e7c5d08b9117262e144be8b7ca2e7316c3978c5ca2e3186c48e516f85f2247a8b6c469113e24828b5c91f05fa252417c5169853e248a8b3c877222d45960cf891aa2c709dc48d846d00a63d1a8b0c8bf117224d28afc927118e232c491829f07b945761c1898b06f943c649082c5076643c28adc927053e12341ee51598f1a1e2449a5157924e0a6c20383e0a2ab245c06289490181454e45687411245454623381530871453e36a85050df545362e185c91de13c6612a823e9e633f948534f6786c21e444914f6586222482790c5cb0b9a3bc278acef709f93f9608f8fe512313c8e49384052001384e6f88e131ddd3cae48e85a30c4a187a78dcc5b066231728a4d1491e363cac7918f6f15da3c547908a871eca2a3c7b38f3315453c867b38f331e422a9c55c8f31159d3c6e78b8b16a2932cac594914916323c6c58d51499ede2ba47bb8f7f1e533c5c58a4f6f9ede3ca47938ab922923c845544f2995963c9c5578ab69e4f45245528a8722973d8c54551499ec63d945484f639ec645248a58f271e52451c78c514b9e6a29828a4d12d14dd451e51790c9146145165ec8f0717b5450e6098f0518294506610914118420b446115141923e450461082db1845450649086cb18453cb666983b719a944fe89f8f2d124e34c44448d2ea27f247c89f8f2d124e34bc4458d30a27f246469784571a613cb669790a51a61408e8118d5921d2355a811c927204624a289ecd791e1e35ea797cd811e22360a790cf65152a3c848968f2f14e53d967b2913d1e6a3cb289ed12d14e1) (ReplayFast.packedGroup 6 0x483a9dccb41035a2d0a9dbc9191de64bcc0189320a6a74d4c49053b59dee3bba9d9ccfd1a154ec64918f59121e0a9a9d7c92710fa42949cf8918a75b2e149d5cb6716dd4ea608e81e4a68f1cb49a353a784e209029d2c80127314e8e5c88635172542ae65290ab194d4e8607e8ef2a73f04748fd4eb3a4ae3acc8b8539d91363c429cdc87d10c53aee49387eb0d3221d475d53998d16493a9cbc2d905aa3bba9cac1cb039a3bba9c9c1c5038e3bba9c8c09324b94896490922513823e4a9c7c255029e09029c6cbf5204e2fda9b2d36512494e2e14b8eeea713331c9718cc8a70f2fd47ac8bf6a70b4dd49a7c405269d4e0e91c8e9b23794e0634c8820a6ff09641268932a6fb162c8f4537ba36227748dd5379934e48b2993c91d0c4a4c9a9bbd1e91de14dd6139846b22954dce0dc8f0aa6e309c406a536f993a32ba9b6ccaf197d4dae5fa932b17ed4da6138936782ce08f297fc05125fd3b5649089250d4648e476a922aa6cb4cf49b1cfa5237d4d867188932a6bf24847d88ef50d4648aa99ec9251356151499e535d872a0dfa743d1cd1d0e47429adc87110f624d29acd14d10c54d5e6808d0f1a394d561d9837ca6a71abc44b922aa6a33d9c779534f880624ca9a6c27312654d2e1c1898d06fd4d265b78b84a68f247c2869342a68b21f48c5534390fa4d068c589bd23894cfe313854524ad4cf64928fa51dea1a8c91c533b8a7246b299cc39507053aee85c8ebb23954cde11e896d04853a3e286918b1d1e43aa91fcfa51dea1a4c91f51518886454299ac91f0a1e221c8e45333922e15043359244a66309c406d532f852a3bba879c49121e54cb632f93190cad4cae7ac82a1124545b68b6846724954ca648f8447006e482a8f2d1e712ca4792993c5a324b54c9644d91b6a647200479f8f211e294c8648c91f312be47d296ecfb10c5e4b7298fc5031e294c760ac8eeea11b4234491531b84da092298cc5c50b823bc298bc5051e294c561e483c71ddd42be01590aea62704440979220a623475c4c191d8a61f1704833530d9dea3ec4352922a9da7475476990b8a617197c2e38656a61320dc41c8ef49e273c4c48b5307923206a401a925ea113246c8448fbca1d343a48d753058b8e21dc436519587964652857c91704be42ba981c927023a114c14f915b132e4802980c29324654bfe015815124114bf608c91eaa5f7247c01792eea5f304b491052f79232114c08e92f5a3de25ac8d352f3834a06a477952f181124942977c91f053e114c90552ed90fa445a975c26d04aa053c12450e9a1d2123c49352e9923200d40d491eca2cf171c8b352e7925223043f591aea5cb00b40b59208a5c70e9c3e58922a5c30b7416f8eeea5bf1fc43f98ef0a5bb40143158fb0a5b71fc496cc6a9249d4b5e96b87bf0746248a96bc7c3123d3d667ac869b123d4b5667d8d0c9e6b33bc6658f34a5a732a465c52d1990a326a967cc85192d4b366308c76a597450462552c9986a312a8a1cc3518a145168a29142a58f2e5c5d54f17972e2ec293fd27d17014a1e5b58b809f032dac5c34f699ed22d727bccf7916713df658f8b389f073de4599528b963e2cca944d2892516321a944d177251231e28bbcf4d22ee318a7a6d1411e9a31328a0d1411f063df47c08bfca283450461b4f83a50a3e0c9438bc2a50b4a0c9428baca5074a049418b98a50349f49408b82a4fb49f493f8b6ca4fb3da493e8b5e9ed33dc47b48b489ee33de47b88b349ef33de478b8b20a1c736ac6d490e3122d4b166ce8d9b1dee013c7ea8028a5873be403f81cd00ed448e19c87310e660ccc89150699df61fcc3049068a583228428d502391f6223a89ec47508b944fe25f84989ec712f41544f6f9ede3d8a896cf6f156644b489f8ac49ef33dbc7bc913d1569418e8319022a51f418c9474f2d9e5a4a3a95fcd151a454af66898d22a577345469052b99a26348295bccf51a0d4ad667a8d04a567330c78e52b1994632d2957cca119694ab66518cb2a557328465952a998fe324a953cc5718d94a9662c8c6ca547316463752a19ed631027a4cbb71e914a7e5dc8f48a53b2e3c5d1529b971a2e8a94ccb8f17494a5e5b28b76a29345245aa5295a2922d4a7b1cab31ef13dbe7b78f6315193dbe5448aa09f1335c47c44f6d9ade3e227bbcd711ae93dfe6b78d74a5274a4c59e4f29a5262cea8a4d29322922cfa7bdcf7b16454a4e9498f291efe3ddc7b68f6f15d54a4e7bd8b26a5233dec5924f899ae63e2280ecd652039408e6aa9022a51f354c811518f9aa2463a946cd4f231d418e69690629e5b34ac83151479a52451a7aecd271eb93c766688f1c9ebf333c7af5053999a414c7968cd8a0a7414c672528b98ea4a2662f917798923d368a08c329ed7300c7b54f7398023dca7bacbff1ee9450e5fd8f7ca2833e048a0914317f23d346045143a286305a8a0d14118493d265e48f489f0f2f1c7c34f85978a3e128a2cbc11f053e069438f81228a2efc8bb8bcea28b45145ee528797524a165ca928396fe4a065b4927f96b649f65a28f6996623dc678b8b1c9ef32b0c8964f17a27e3c5c7bc8f7115c62b047b44f179e2e2c3a89fcab1227b2a2454e4f6194423d82797ca1f1ec13e267c48f2f227a35fa797cf2f1b0d3e267c4913f227a35f289fcf2f1b09418e8318d41227e34da831d0631a95))) (q (q (ReplayFast.packedGroup 6 0x41c2a6bc91904aa47ca7f4c91f22de26048eb54c1a9823fa285ec91f088242f2a5dc4191de62114a5d54d5a9123402a69c53f1de953467f191bca99f4b5c3dd921aa99b1f648de54cb8c0623744594f598a761a44778532ba6563d6448f54bf8bf6180ca5f54c992460e84044921aa98f014c82650979236425c490891b0092119c83d8dc920555316023905aa49b249c46087e7249952fea5f891c9e27022c78954c39232111ca6151cb8bf6231c459524da49a26b48e554c3806e469aa60c791124942f648f82c7217952fe0868207214d52f608a81e4a9773bfc77a54b9923e249c14f90dea96f1ab492751e7923a477c4ac91e6a96b246c903894d22c952ce08894b184be079284bc053212d526e1d0949aa95f21f443654ad9b8236dc90354ab84f23d1aa54c7e711b222ca8f6cdc51b7e47b2a53c0872435529606c8dd701a9528e622892118ca319c8b98c31259152861ca833f2695527e46d91b4a93b230c7dc829f124d526e48f829f0882482aa4cd1a71bf647ca6fec1e51bfa07a2a4bc91f0532476aa4ac9190b3621dc8e6549385364802a48cde31bba078a8a0c15b234d405649488db20293d767c7935c9e6b3c0c77a52b38f8e1f4449a4f7ba656247a91bcf592832493a9fac92327ea48da7b0cf61165e246c48c8b1b27723dec59b8b4aa4f349e49594f2f9e5e49e479a5183a3063d72829d27920a54a467b09290a28b4e1c8a2536b9ec24e1c9b5914118a13dd69c38f74a5073d849b5928317613dce9c38f72a5434e1c9504f299ec23ca2a47cf611ef53de69b58f611ef14a4e7b09292a5134dac9c38f612512325a7a6cf61270e4dac7a652cba6d63d849c392caa4ff3d849b5927ea5033d849b59280a2ef4dac7b0938722ee31da7c1d36b1ec23e0a942cf6126d64a12a46d36b1ec24a0c5d54f699ec24dac7b44f719ec24dac7b84f6f9ec24dac7b7527d9ec24dac93e8b86a52f4a5494b4f2da3063cb2831d18320c54a3e8c1928ea28f460c8a352b79e5e4ada95acf2f25693d7e93c8f5e9e3b49e46628f1ca9173cbc67854899e5e33caa43c5550ab23bc2813c7d1238d3d667ac9027124552162aa85591e7d520e0989220a90309bc7e1547f88464294814547d924e3bcc861829d23f951ee8d38dc123d551e60b081651ddd51de4938ef321860a6c8fe547582da05bc7775247a0e62e7a906d20d128e491a9ccc6ab273151ce91b89bd246151c63a4874b1de151be231812f1e8d51b646d93d791824f5aa35ce211de551a648c9253135a43aaa33d1f712e2401a97bc919006e097c97b546598b6448c62e5463922e0e64016920ea8c3247c0169310a8bf2e4410e8b92a8bb247c18f803323b1516e25d88f324c5516616582cf1ddd515e4918089091a487aa2ac9290c0623748da54538a8a4202a28c25124c5513e0ab8f18a89b248c1ca902ca89712dc7c651d58fce4c248ea4ffb924a3bd43508ffaa893059c1368244a88f42b468e54458d2e3bd2a21c66b239951061378242a87f4dac7b08b2f1ed150f63f588f1236550ee12f920ea8730c6c18e8932a86f1b7ca1ac7d90f6d50ce7c582ad238550c6041820903d950be08e942ea75312349d4542f806e114c0c4542d8bea17ec48e81cf04da091aa15cc47124231a46359429a2fe313ca13cc2f187150965a093b90bce2462a11cf2f24f233e44938c47124230ec6278c6b18fa323464e8caf197e3d7c6798d01283e33f46789053197632ac64c8c8918f650866328c6722fe30bc964541fa30634449e892bf251e451ca0ed01d22e34a34824940ea4ab49544da9170a8373c8443054198d861b24778541790fa4d62a0ac4bb21f1504e82084bb21f14e263638866a293119c48d540d90ea21aa9c6d2770fb2415a94acf61252a4e3459693c3281a45229c6cf2922914f0e9dc8b189e5f33ac3fd8cec9ec32b7c7f28ae0a6d74dac7b0927b1e5d4dae48c936b1ec24f0c48b85131e5d4dae48f8f2f007a3d829c3d38712464dac9c6891ea4f33324663941124f24e2448f5411a7b6245aa07cd771f1150367bd9292a47f48fc491538f84e24e3aa05c9190056110ca04c11d234d501e021902f241150160dd804b20dd500e0b3816910c54bf60d292fca15f245c8579392a803236c3fa88b2a7ff11bc231886aa7fb0e541c453fb9de241fc2d28fc4a67f4cfc48e53f9805648229fbc92911ba4dea9fac9a920ed4fce817804124114fc62318438a75f21d49d753ef923e48b4917851327ca469a725c92723fa488c725934ea7db217c42d91b4a7d71abc41a53e982ce4f9e1389040a7cb22249f1d0a5124d4f8648c850f10fa453475b4f0f90f23c3a9eec29727b93b3e8c58ecf23914f7e48d8051123611b409981651e8d4f761579232a7b74f6c3e983a3123d4f6e3e789229d1300bc9044e8d9d1a3a2492153d9923e3ec477a8695245d4f569ea891ca7af1f9c8dd53d591b64c9a9bcd379245d4f4e1938ef2a5870254961536784da4d9a9cec8d727393a6e8de8ed524723a6c77a53d19a3a347c8128d091a154f3e16782cb27294f3619c9204a75302249d453cb968206ec5a153c9972218c45c9512d965e4a2a799c48724913dbe7b78f3322594f1e793850f241d4f1616782cb27254f0e7978f271ec14f0663293bf9872313a9decb410bc62d0a9dbc919029e4eda9ddd2471b7e) (ReplayFast.packedGroup 6 0x57fe83a9244abfb093c48c55fb923a081c09591e6abf324848e1894f1ec957de2fe85ff1de157d662d90c118b957ce490846d00a64702af8c55b1e7d57be48b8251122e038c8aa51819bbe460477955ed8b4a47a2af5d14d1e42246448d824f24c550062fa9400abd3564420e8868abcf42cc79855e5925256948da55e3a1e646e2af0d0a508ae249c43b8918abbf15c42ba905eabbb2ef47bd8bbaa5274a4c5978b36abb7345ca5d8d18ab23564444b8920abb3156498f5377a5be4dda8d5c24f02ba46aaaebce8b1de9575687988c12435574e25b9056aba30a749004ead9d2a3ab477855cf8112097c0f2897703c543a6874848d2b9b1fac49355cb8fea563aa67c7bb25ae533c7109250ab93246c0a98f46ab8f248402983b3238157160d581a71265570e3f59017116546b629d91acab8324948de89cd247556fe93b837cab7b3bcc859808724bb5474a908dd524b956ee43589b110c156e625b8167049156de48f8391053e3ce2adacdb91b8a47daad9c25520c341841205473a46251ccad8c39b123d56be1d9939720ad51161629444a63706fc98d4fc1924a1d4c7e055ad84a208faad5c1eb1bbe38047c555a99e823d1aad3c08903c956963ab8924ab471a5c9fa55a1872e24caacfc251047d51161c88386a49b046c90055539d3a554a8eac92711824c248ea924d0b325112acec1eb12ae07b286bc919049e435aacdcb9104322e4aaccc923242e255c90c55978dca1b9c807529991824ada9acc87726b14a7694e929917222e4c5c48b7d12fa2deaacac7bb0e8e1eda7b5c6e710c53a769208e9d24894ade49491af137246ca809c11520253dd61c082e9238606547f6548998b631748bf8739123d4c4e0a7918925c207149895279a4f2522278ecf1d29114ad678e92b49f0b3e147ba4f299e522d3a949d29316a15226a4492b6a70f52246815053a0a632a465e4f739ee64e1c7b58c42ab273dcc61f548b9ee630f2829d05329153d7e6608f5e9e7749ec79d559188e6246a7bdc2631232099c3388916a61b4c3449055159cc2545291bce631002432c91b8f7b249d563e49481c9293d56361289393048547568ea8926ab1712dc128816726354f7616a833b27b94bc6491848d25e1532687994c8a5fb4bf448c543da87a24a2a17c25f285d50ee28189170a0a141ca1d8918a7331b0c9cc546f82c651baa36d46d125156261e393dca74b1b3c9d255878882114c85289190b8e445a846c68b21194b6e3a992daa9b724a446087e711514b9616992e4a29f453c48f4fb5922e0e547da53fb9cc64feaa99c04d2a653cd639890fd0e663cd2883cd171a32441ca6d54bb883652eaa39d4731245519ea33891aa73b1f749ce5341a682247a988d311123d56160e48f250c9608f2a12d42516853df69488f7ca6f74dec49455838126036aaa1d5431239495692a891cab0309bc48e557f8bfe17f4abec6e70dca3bc2abdc8d923653b3e43e8eceaaf349dc3ec8382aaef113c2258932aaeb231c8d8557391ba46c2ab8c5fb235d55be46089289d433a8449253d792521d0446c93d6aadb32fc7af556ba1962482ab4c22306fd559e0b2956580a24822ab1c253049624caab0c92913961b9caafcf3f23695566aac8928aabb247c43e850f2391556e3f588c1236555663a088c70bea4fdaaabc9250e8223748df55558a1e49ec90555539d9e3bd2aa8c7411251553e48c850129295536a0a954b8fea24a2aa4d43923b5551e3fa88971ead55169bd8928aa8709bc7cc554184a207a2a9fc4ff1e2954f6026906aaa770ecc1c453fb9cbe396c2f893faaa731a6499a553781b6253406e5535a4f24ad2a99c15127f1545ea8995171265546ea8d892522f6248aa98c0db129e037a6eacdd51bb207a28aac91701064552a97c7e5112e4c12a96ccab2a57522c65d9052a3cb36bc6d3891d2166024c8f25529968242645a15527968206f45a1552580a64142a91d1e5123954866f08de703d1547e7078eeeaa3b37746f181e8a16b36bc6d3891d04de42d286dc9171f52268c86d51a396822d0c9de91a2a72336bc6d68da721664e42a8dcca506ce329aa23cabf01da2af2a07c92719ee33f468892bf1e5a4074a079049251a511c8a3550f9bba543aa8cc8cd238d4db664e936d1ebd545e62d910b18b954568768691249d544e62e8c5b06560cd48b8c92122e6247a797cc5b13223172885d10b065e2482969d2d31e5d4b5667f8d11283e4afc67b8f2d25aa407468f914722e1424e3699092aa2342b46858cf919f9543e6f181e6aa1b172c3fc8860aa171ef43db55098d8e4f944354faf92421abc7d75507923247d44a591eaaa0b51e49f355038722248aa80c0eb0ae6245aa7fc5f30a8e4cea7aac8971ea953ae2ab85390be653aaa7ec15702b63bba906d20d122d53ee16d82d112421b2c48f54f99232143c33891cca9ef388c7794ddf83ca377c0f554f5923a2dec8be8b851735510e48c850f28854d5e8a3948926ad44de89b891aa9e706a40c454f191ba2472a77cf3f0dca493a9c8cf9f272142ce10390b2a9db1d343a88ef0a9d71d442a391aca9d305bc6cd82d329c300b4a7054e7805a482aa72c927091a0a7489c5175974245d45bd8b84a9c7236487054e1a4123bbaa6fc5011e2953769e493a31de9536e2078932a9b3245c3e0850f248141c668b8d192226)) (q (ReplayFast.packedGroup 6 0x1b6c37095c2acef23c436e9434a8a724943c79452a35b18048d653099e024c22b2ac8472ca93ea63f29304adbb24a4b6e874112493a167428fa8adbb5b7449389292cee109c215971111824fdc49257118392180c127823eae1f0ebc1c68380acef59dc48e53c1988e248448f8c3122fe4f028d6c54723595b462ae96d0ae1b4f6c3de8380a5b31a4496c570b8f921a648e4570990ea1b1c4365421988e248461d8c4f28414d8639e9360a2ef45dcb50891eae0f2e44b4e8b92ae0b024c87b553f8a2e3c84a9f8ef0adef238c7aa56ddadba107421289292dfe3d4cb7b57039e023bd2b80c12b23f15bde0e481bf2dee2472b7fc11d25a95b76b6e842b084e093c11f5177a4ca5a0cb5091771f515bf63a08924adf719b43338934adf317d446d9544adef4fdc49256d38e821ab49d2502fa05e5b4ab7ac83f108624d2913d2271de15bce2858ef4ab7f1f64adf56f19e9648cab77c7311de94dae1358932a87f2af4a23964f1de54a369469048a847432c96d52d5a1e6230491156dd92525b743a08924ad535aa496a540fad52503aa0fd6a9283d5a9eb5496a728455a66b4c8a87287d4b36b5392ccabbb5a6454395dd26d54a0e543969925054aa6b5392a8a0ab5a9c82a4f79950e3de2944d6a7150e5a64aee9288a5972a1cb4c92caa4ff2a1cb4c927ea5032a1cb4c92809f072a1c7c15285950e5a64942548d950e5a64a464f69950e5a647b44f71950e3dc27b7ca871edd41e6b4c9078a4fb5a64543927ca52f5a6494b5295ad324a545b28b78a03b5aa480e5049ad524122b76d6a718f55baeb4c8b62add35a645b056e7ad4e31f2b6ed6dd12495b96864905aadc723ccac887eb10ea21b4790891b08ce4e6449056e1a3b63ce471290b2adbf096c0d391eaadbb24a4479811d084a1074b6dc7f511b246cc87090f324455b6647986090c16432cb6bcf2110d94d8636e9360a44f41fc2d288289d1b3a3491356d5a90e195a7ddc6af1065440e8818fbb20095b4e01f9208ada30ecc1be56cf87660df2aa4d5a12a915b3677792c5805e4b12a0ec09301ad45de9ed920a9c7f00bcb175221824a48829b0c7bd11f21574a1a51ffa3fe4d849118e3f23fd4ca648f839926513d36b4c96a7150e3d3496696ab22ed4a3eb54928f28395b2e8398b7aad932e745b39286ac3b5b14b0e56c790ee171c43156c59182022449156c3842a24ca78bcf171f095b063fa91a4ad7f182440195e4ad7b43247a356bb88a6469ab5cc1152c3d5ade43b90bead6b21d43f58862ad6737946e394f6ad633e2c98856af8fd65032902c91f08a64812b56c11d2c3d5aae6228f2f188d5aa64928d5f11ca3582b53cc712d4e31c4492874518e55a9e491833f18e5531ea638920ad4b24a447987f523715a8e43e9038ad433ea44d28fa2ad3f0ecc82b569d843a0864779569b82aa246ab4ccb5703922d62923c91d16fa2e24923569787320dfab4ad20312c647fab49d0b3230d5a461cc966ead1f00d418f8fe8ad1b12ec8d95357995e4d5ab45d4d51a1d5a2636c86df1de1539e1d094e6a63b057c98e567fa1b259fab43d2c92d0b4b1c8a250bd923e3bcc01990bcad0749ec01e8918ad030a7c8ed567fa1663bcc04381ecacfb0a7c900567b896e4d9ab3cc26f266d59de25b91aaaceb0e144c78382ace712dc9b3567187660e02b37c3b3070959b6492908113a248eab35cef129da493aab5d56b244959a64908467058e4702b33d0811fc60352a81d5a50e9e1d04a818384a4e704549395665a16643dab2cca872cb1584e5b88b852c25598ea458c52a6af55b49ab539f924e110c9cf5661872a0e0a74bce971d264202b2fc6cf0daa3bc2b2ecf8b042650e2b2dc11b03cd59665578f6ea0ef248c1c0837d0f96569483b50bf90d2272c4334f5992464fd47ac90beacaf172c8f45655905e270c41856539fca047485c5651875a0e3c1c0564f9b7e371c8b7564d9b7a36dc8b7564b924e0a6c8ab8963240556861c695a0a28324640159140ac93249c779829d1fa143f662d90fd18b9591e7c28b9b175d3cd662d8f3518b959167008ef2ac7758ec8da564384de59060df8246ac7f249c08c8409240137869288de124313e16aee8f84a28b57748a24f87abba3e1a94fd5dd253d3d26aee8f489e9b57747a652cbabba4b2a8bbd5dd22ed58f6493848d023a48044cb9222a3db563c1235637924e2464b1b8eef022647b2b1dc9b7236558de4938eef022658dab1cd0f3236557869f295e1123d58de493931521864002b1ac3a1124558ce3fa889710d558c6136823cac5f0134904562d83e607c48c3562b849e4c6ab14c9170f92143c92256279252231c3a091baac4b014c9b85623823a093c9c9808103c9588649488f70e9e46d29d5c927023610248fd5175973e45d48be93aaac3f12340f2561da1e6230c0f2561b8e8e248aae0c92511c6151cae05619968217ac5a15617924a1a8c3c58ea0ac2b316c3998c5cac2741cc5cd561188924f9448f560f9a2e346442395daac1b316c62e8f1b27a552a646094a8ac17494c4d391d0a47f39a4736923ea9a7534c49156099e0a3bd28aad51d22a9581e05a80b72415581610381eaac0707ac0f38f7b1e2649127c8cdff2405534ea698f90a723020c9c855a392461e2cad150b5812642d281ac9211f1640d2b00c20b040a24caa98c0932a61) (q (ReplayFast.packedGroup 6 0x58aaa46d48d228938fe0a88e3eac9f10542098ef2adbb246408e891f08a65a6c79096df0d5a5b74aa45731ae62345aa0ec0ed28395cde83c9736ac272e6c78b4e419c82584ab26d64d2c9e416abc1c095224d5e0664a8c989f0b4e1cb545283a5063e12bbfd4a51f155df648e85a50be24962960d2c10cf147b648c891b029e47b41369641849e59028f6c91d123624640a791ed27cd5dee70e8fecaef324847c58ef305563fb2bbbce791de15dd61ca8f8f269559e60df9678aee7597ca6d8ef0aee341e47c0576f858a439a963d27f20e64b1abb6c8eb117a46cabb5d5f72c4d5da63f289269ec33d84b7456ed98ce5bb2720d7591735391e7238e4112655d9e1c88384a04f23ac43c866d204d3a26a2c8e88aecb2afc0798abca0931b44478940d8fd650328c7d063230640748c78f7720923e22bb1c9272406257c8fe576184e20922bafc6930e4e48b2728cabd01ea3942ab8c92911e655c2baec4bb235e231c49455dd965e5772badcf032c195d668be8b7ca947528c8a251219a2e346482f841b08324482965d12b25955d5ea7e823eaeab20dc3528832aea709e406a5751a4ee4dc2ba7cc45189d4a3e20c9202a57f343ca0f92bf19fa33e4856928eae9b4e1c68754a3a59a4b1ab77cc31123e2484623917f2651585662d8c5d2c2a5bba742ce85248952ee42394ba9e5f5bb479794a2ae97313cb9d5749a7260922ba3c927090610148fe5745ad9241cc5cd56bb923200dcb5d574397663e1a876cf2121da21a2ba0cdc929ed5cfe5a596e8ab9b578422995cd10d15cf618c9496a53324a43f59298ae773194b7654d7806e535ab9cc92911b6403c87c57379f02591ab9acc8919315cce43389b310d545563639154a3c725dc8f15731a2463462b97c1e712ba07a2b96d07916e1408e44690230b5549c60df9270a59b41e4943548998b63174a44873712695b06b608928a82b463c82451ed9232053c1279591097624a43fa88db23da505487081930c0a181c493811d2e4e47ac48f95e12cbe21aab43d68725995cae63296ed1911469e48c845305e2469ab94cc5b064e3172a10d4212dd9504e12381c928255c9e48c824f029e541ab92d7071e0a5372b64cb712d91570e782912aad932deca7a8b852d913f5e64c952c9c6723044595211975e3e128a4c079242549ee48f8035063e45ba947cd1d228e4a3a728c0f712655b96b72891eab971f94a065549923e0b14aa453c1a7825bb2b72d1db12964762942d2852289448e20c841b1de544363f2910ca2ab1f948aa8897136650328aac89722194c1647987eb260952a69698cfea5cb013497255b38fea23cca3653a181f24e82a36c5c7295d440e2c685a12cad43fe87f9102a803231ca0056db805a4822965d2cb1e9a4b34b71d17f185d472e3fa88f311b2472a994d2c92599536e34594b69e33247c1cc920aae47109420e89290fea5c8c48c8f1911e6536c49497231e321824305967711e6245c48c8425083a10a4994965f2dc6249c08e96db1249536ea6d89289e332464b3b8917084a107421584271e320724a3695b312393c6648c9677122e10ac2138f18a8db24a446d946d2dfe5512a6dd1af29b65bfeb7f8926ae475c8c49255719252231cab8572392521fd4b3b8425083a2364b9188f30b8e43848e590ef2db6515449381c90c1618244b1811b123a23643fa8917084a1074214959129522484357900b295e432c419891f22d6455475a83992246482c9a99225016a5b92b91d723125223643fa9677122e109420e842b084e5644ae581bf2cee245c215842704a208faae5c91d04a2567c0e495cb27ae55149f6884d124e5a5496a811d1c623f940ea9413239a394493d91492422483c4908e071c560e7435796dd12655b9693b96e4a953119c48d56dd882e20caa39c38120ae51cab91c92911b21fd42139723039243e447993e912355c8e49487f52cee245c21584272e463dec21584272dba197c83056dd9ef624a446c87f52cee109420e84292b225b7447985c721c243bcb6d89270c1618244b194a922a95c8e48e959f11e65152a54c87d2cbe21b28aac917123e0e648aa90deadbb59dc48b842b084e567ab3bd677125156060e485f52b0208f2b3bd67708c6246ab3bc7f5084e246cb3b81c9037e247446d90f911e64fa2b3bc91b08ce2484232845f0fea59dcb6e8919084a107421484272b223d4c9f4827111e615742e3864d2b7252bc48f970f2ac6249446c86af29525c8ab3bd677084e4fa448d567792521fd4b3b8463123559de48d846712421194b6e8919125259dc3e4841d08524f6c8ed8e330f7a247c212842b084e56441388fd7124a3d4cb87824911b21abcae195632e4720cc49384172d295c860498ef2ae3f233c8d9571d837e563c48e571b91b6489ab8cc26f04795c5e45b95449faf3f5c46d81bf123952be36394aeadc3082c10296e1123d5c56136891cadc35684b705677923659dc4948925084e1fd446c8fd783924fa447990f8acef5b7448c842b084e59dc7bd8663047d5c4e48c850f10fa3adab3bc929124a1d04b6e8919084a1074214842b084e564448d87f527e2117c232846712422364b3b86af10664da447985c72b8609c44939695082e5c4c96a8fe51fae247cb87956304915c4e46c91b2ad2b5a5449354b9872252e2b82c2092e09570e4798fa91182) (ReplayFast.packedGroup 6 0x5b6644b96d8af37247c75b979aa8a7236487c5273838249ca9d8ceef21ca49ca7fcc927110e164c3f98ff8afe7171cbf955739252180cab957f3925224943a097f32762514cbfb97fb0ff6236487c827900a6249446c87fb052a4cac1d9957101aa3f8c04a91951dee482480b82e5296e3f0438894c6aff74ec4bfb898308ce5fe60b384b708715fdea29892529c6249a7b1c1b31de5514e47989289f4309e47d050bd840e42f2be9c04920f55f767e39252a17b082485e57f5924e454643b87eb21715b4e07d80ff1de5493e9279016a1371e247d2850d213555d649485fb2ae9538e494874129c54ec648f93b1122e1f24492932b123e24a43a088f310fa453c87796d3202d556eaad8928a763562cbf953559bfe078abf9d7f31252249448e88dd0c061fd4b1057f3afe62494aac891cafe7247425b89251252237430187412fe64d5449393b10ff623cca2a57f3924a24a43a097f30ff623cca2a57f3925224943a088dd2fe6247c1d986032656454443e97f52fba245c331850f0f92407cbe98eb7239e531c7a59452a763260c233816708714d5649488c12a895f7623383b300a65f7449489250e824d54b388e0b06924ec47b18343068201f46e88dd32a6e3e7c05b8dfcafeb43ccaa257f39252180c49388c12a894306438886ca8a7514c86057d782d65f5a9bcd379123d5fc678f8f46afdf47a49878fe523f548b610d82171de538f62f091589c7338e471e91f8afa70ecc48f805308ce4704be9901f138e48b2896d12d2fdb4f0cb9f57eb8366519abf4c12903455f9e28492651d1651a284dd09b21d554be47c952eafcb06cc09491f6a6ab0b5c9aa4e1f9c2e387c7b2525d81064972a97c6dd2a5d5f8e71090b2a25b3df489696e8afc33ecca5b57df924e046c8538e0523f55f7670b8e1f062d54c60719530afb7385c70f91dcafab081cbea537d8b424df2becce171c3e57e2ab8c16b02c655c477757d782c63bbabeac11b214d5f4e02983b32b8e1cbc18b54cb8fd6532abe8c74112495f3e36396d790ea1f94b6b57cd91e624a29ccc7fd27315f2e8d889db235d5f265cd8f86ac9f2afc55e80f32c9d39463fd8860ac9f511cb278e50af8f20cc4d7882eaf2b522cbca53778b3e163c9bb56558b465952be2c0f31de55f0e339925aaf83548477957bfa72656e2bdec9290c06236cb5257bb98d25b9aa06c6c728195edeb42917d2f0947b6af090b8ae475c8c8f6527faf0a49fcbdb57b9a2e630c2bdbd17d2d095ed61389584a9af535c48c54c39232097ca6157b387320dfabd8d60d1e0257d2bd7c91f0f92140c80f554d91b65532bd6c921188e45fcba5578f9f1e5e3ab7fc8c12dfd502612f9408ab5b4e4cad657ab989e5caabd4c443023a12341f34f89a9ba3bfcb83501da03a3e22bd3d1bf13824202728ce51157d5d6678b975925055e966558f5eac8309b4b2053c9a79244aabd1d59318a55e866568f5eaeb75d6cafa579f957e427455e579d8a7e1e3c3ba579ba182473a7b6cc47124230eca918c4f185e45fcb9d4fbb91b23eea7bfcf7f1ed95a1e83c92872d0d42ee29d90baa9eb53d490857999382514a96cc7ed25b15e5e7b7928aaf2b314cbc9cc692dd55e4664a92ceaf1f0e441bf578dad0a450abc5cc2f2a455d165b38b6f1f025d12bc4c6a927495e1e64f8caeaa47450cb9d96ed22e6311c964518f9a36463abc2cb6725025a14b65948c9f0b4b4c8298f84a64b23849925145a1e64fd2b2ed65d042250e2954ce6b1cca534a8d6c55523593dce3c8835aad872e445c991332d8554fe2ac8e592a7d588e6d18d9b2c4553be72e8e6129dd440e3fc85f72205404e1e481c5202553a66cf8d9d29d14a7e94f8f729e933d247b952a1a53e4a827bbcf492541407680e8f769eff40747bf56e7adce4aa291ad6e7191d5baeb738c8c9e533ca4b755293a5265baa7c3cbb51f0d5ba65a696e8a0ef415c83b5177a2ee245abb5d76b12515db6bb68928ab0317ecac055b3912e56cab7cd6f912514b6639f92d8ad1f5a3c48f569f8aba5a7ab5fd6bf1251539ea73891eadbf5b7c48c56dd8fb2248493b805320f546ae25b91aaaa2b3974a8a52379cc248daa72cdaf1b565392a5fc1c9297d5b261e2815308864fc2ac5c1bf2b155a86b508916abd35784af44f3b9fca3cea9eec3c727b951bea37891aa74b1d249d24f5ba1923d6a720ce412d913ab673d8eaca58b056c96251ed924a56448f696dd24694b1e9639144a6af32749ab5773a0fe5dcab6ec9290fea5b72aa4c7bb2869531607294c4a253025477750d580fa4352b6ec92911e65b4cb6e90eea47f245c921923f22515bd6b7a8d18af075e0cad756e1808e03cc06c527b995e325464e56dd8c163c848c85233855648ca718d22526a6432493b80d4a46b48d43fa8928aae3025406a5235923e47b449289192b2224a446c88f32eda438487c9455124e182c3048453246a246448f8925125223648f688f321c2249c2299571023a46cc87992011c62246ca2a891d21f2182c0e4959108e25b7408e891f08a62474a7d927b2dc207ac12d82612a9238e420984152f0a548ab6ec861058a5b84b6e826103d548d649086af2016432c4198eb5246a5ccabc2d0f51de538fe1678e3ea19f020486750238b4a5bda9e6c035279948d691a8edd204545260479148aa331f34a8c562b829e))))) (q (q (q (ReplayFast.packedGroup 6 0x47bac26d84d10c95fc6bf8989392d647dac48c55d0709623e1ca966eb11b3c7c7a35885b10a24a2c45c87710ea246401b891eb09f24842368053309e57caa31d4631ddd5b1e3f596c6b1133784ba09218accb599448e5887925223dc3a79885aae6275ca2a5883918646eac40d49f123961fe49287d911b21abc3a79382b0fb3d2c38791c0ad03247c2209680b0f7021cb97539b8b8e4e6ac3ccc9f256254d495c8f2d203a4a348a38d1d1a1e5354ab69877af0232c2c3ac8f1112e1b74add5873a1e646e286cc1bf049e43629f1c88b27c53e8e9328fa324823c4ca089250b0e306fc0b0811525f1499e6fa8fbd24ce3bcac37c7970f3624d2c36c68d296d4f2693f93c92d0961ae3f38926b0d345ec64151e7923a42cc77990a71be6479ac33c9271de60a6c7e84ea1924a1f6475058658fb24082c31d4d101bd6186656952ab0bf0a5c91150959b924252c2ec91b1de64bcc6fb94b4b0b70c8cb0055a784be569ac2cc91b25e63bcc09494b4b0af04cc13c8202a41b245c0d292f31f3e0214906584382a6610a86fcde121bd6156b06820f2a2d614e12d81eaa18f249c08e90c6a33f246c2338053233d614649095911e824704c27c98923b961364ec8862b0973bbc7ea9565a8f25592bfec91b029e5ff2896d29112362cbc59b912ca2eb2dbc9238b8b22e9612649087d90dba1abc92556b79e4a5adac23c1b312356116a7d86d120ad610e22192fcb0830a7c1ad55b18f9656c2c1fceef009e5292b80cef321665c02c1ecdd106f94296852887d23d560eea7d82c530735ad448f57afa6565eba720cb4127960634a52527dacb24a4459b973f16e249f47209078b06f143c44385dcb06b0e54a9d583390ee218ac18c3b32c4960be7f191beaf3b1f24bce5759a5025d62a46cb7d29195bd6b7a8d16aea70254ba9582d80fa52c2c15c3b5075e5712c14ceef25c258bac13c6731ec63c1ac12cf1f026624743398f6324b54ec68ca93b09ec718b496e5819922e14fcc0c5411873e50429e5cb411686246c9e58f62b047246408e826123dd4b560f881ef01a9581e7f180d4a93f24a4301949eb043180c8da504f9fca3f6a8bbc92911e21d3c877524f80a609c41d980d89f7f24a446c9620b023071ca2857f383925142b33d0ef12495fde0dd90eaa813502448c540b9232097ca05549ba936247abe5c1a900924222be8d3952c613c3e33288bb1e1d5b2e22996cb123d3cce2288f329e2f12bc25a8932ad971b1c85284432c654a0e1379395266d5d1616b969ea88309440df9440a0f359649488b372e7e4a2c83c974516ce4a0494196cb1e2d4d8e6d38da91b5643c2a8ad65f2a2a3bc2759c9251d664d8a765c2d71d9548269e982ad23b93b2e4948ecb24125f44be55819922e1f2428792429e33046c20491fcb0173cfca364ecb8b8e0ecc90489291d9609c4029980b08ce24943a08f1930323c6448b8663125224941d992091d9609c4029980b08ce58a428787c90a7e499446c97fb2fee599cbfc5819923e2364bfd9819123a5fccc0887fb21f246cc06a8fe3012a3efc84091950e221d8477b924eb023602c48f846708825fe2bf9d209124a245c33184672ff624a446c980b08821d041d9827100a65fcca639811063e5fe4b339177294a036406a8ef30aee3f8c781904eaccf24a449287410ff646cc3b29666b03324a43a0860321dd5fdeb08844108863adc8758e8b1dea1a4cbfb4f19924a0ecc904892904e2014cc0597f301b2529446c8f1924120ecc029892508ce602c49487410fea6064c104f19923e11048b58f192c0e3e2c057811b25aa2474103918703c607248a952d592521d048d295730ff64b52c10d1a51239607e3629548b03b4d6c865889710d9606ebea925c9d9724a4c0592092fe6119c76587fb079626648d2891d00a60ecc13c8925294a0354ab8874129c62364bfd8fe3012a46d48d991bd21024654304860b21e61d8477b94071de252dc38898111de6605e08d981724013efe7df8924a9630474a584ecb88ce5fe40298ecb08ce2494bfd89290e820ecc13c80d51fc62364840905b30164824b0884410886247cc0d8467241224a40298ecb124a1d041d9980b0882606448f581b922e198c2aa85591d4e143c3e49453236619243b287671d6e48fac0cc92911b209e487787f52b6607248d9981921e65f528e4c50f21d53b2e4949209123a1fd48d24ea7923e1f242878ea70d163b2a753c5550cc64c64a438ea723993b2e76591c8a8a724a47d99452b0330364c088f9eaee7045485353d386624f4a7cdcf9b2ee53e467c89222b0236044a6358179c0637e40d158159f6657b2c09d07b302338648e04fbfaff63efa836c91f0d8e41b2c07c8d912495fc613b97f09f0b4b3c7c257eb824e5faac05d80b124d603649488d92365602e492920929c560267cb913ab00f124c8ef5805a0aa4aaaa8cc8852a31600e1ff8d08b00310f418e916aacbb0c6418f965cafff0ab418c8316affb57148b24f1ba1660ca4b005729a77a586477a534d84d24d32b2ed22d2cb93a3e747891e9edb5cec7b697291e365c1cb42519f84f2467a90ac5e324293f062f394b4a41323cc494509b8f1a426aa9cc91f0f9254e448f57fb9e961abcae357f7a03e5e6c82657f385ae5fca7d4d57d1f515f2e49485fb118e5f2a92ed0b324ba3bcabe2d41d2f89) (ReplayFast.packedGroup 6 0x3f3c3f588972e113f3e48e8d251236054c7e790c9034a06a449086c71246249c22183c52c923c0444b86af244a492c7d891031de2576448b839530853c3e48d916d0bf63c8447989211e1e1b1c49187f5112e5b5c7aa8fbb2bc6246c1368eb51a4a23cc49086c70fea225c4369611124e246c0d281a92b92249c6928429084a109c1bf9057072660ac20b939eab93572486492251f623c0408e95d0b08749dcb3a5763853a5d8ac52c6f31f621bbc74e516d9a4a246c0a989211e1e1b1c357826d22ca401c2148427219256fc8b6530f9242400448f930f2b662462987c24f1a4a246c0a988f32002247c49086c726be24743a089230eaa1d4c987848d08860474c529843023a110c48d81530266118ca5692612f51610e44b95b32dae610ca3d8ef3053a1fd48f58fbaa61f1d543a98f2111e62484800891f124e1fac44b97089e1f349478f81332016213c7aa511b840e06948fc55d1a246574477951eb88324802930c20724c152b648d81a9295a0622c52c20931495ea61e28ef321860a74bd45351994e546c9a8520d849e5a3cade503d82a62462ba8c4b726b940063a78d25059a1d0449183912b4a12dc1bf53138bf6230c8dc5847ad06475aa4bc9230532525ca72ce232b314de6491829f25e14ace06680c69d830a4c92850d792420b5c86b4eb980923ef2c50c91b04e244d286bc4672b8d4d7e9af874f2b4a3494c4c86af1241595e48c94438b22510ac4cc4b731313f161d9805329494dde3aa875326ee4022af5c4ab24914d7e9af891ab06f512c48f589985ae5b3ac2fc48d30bd4d7e9af90091df61d5479f8753201e349425b98990e82248c4e98167306e53ec16b82dd05be108421782cd25c2248448f95eb26be40242d28fc4abd74e4c8c480812bd63f8cb2b90d71e3e04cc8f498a11f9a49647f297bf2082092475c8ec1122e23cc33a824f30e624640f39067301618dc31a922311264acc9bc50d79a4a059c23190d704e236ea86bc9232312349425b93932bd6247c0b38463201e435c49191891fc63494bdf85a53141435e48b90d71fc6349425b95eb02ce3cfc807892329ca1694c5090672bfa092286bcef321ae21f4287827122ca410489b98470cc643aa9bccfb126564de2b2bc08f23113f166929837059a0b5c9af90091df64b84217842105be0b74a7d87551e7e1d4c80798990e82248c4e995a51f8a2464b2b8fe32625595e48f98a12cae34940b384631f8a246489b891f124212dc7f2858d0b2a249c80084072ea2214442495e324464cac81e8919123e44d47798f01011e01ec7d89213245e47141129411134a48348f5503dafa240f492c5751924244d47798f01011e3ec4ba89224acaf34940b384b72cae47a442b8921047a5f446e7925922364894ba8d22b21925d4281ec60f237160de3a089232b4a1d3c69284b726ba62643aa935f20121d4c4e9944b20ae0dfc1c9838b04e2349425b837f282249dc48f81672d9e0ed47f38921306e248448f89171a4a059c2318f3f201e12dc42b88511092224c44d93e7207a5b2449393771e1e4c3c32e91b9116a41b480289350a16158c78493d8a61f247c7878921261e5ff478f91e91fca093c8dc88b510224fbcc129004affb2484a5a8f472ffa06b48648f0d245240147d88571304d60dec1b93e6ae37021c0f358a5810e078a91dc9a523893f4e0d381b71e6d529e491848506c6529ac1bcf3f1a4a23cc790980b2e122464b6489269e131e54784530fa61e164c78f9837035a52d281ec921123e245c48c8fdb0cc6143c747858b207a3f4c74f854524754d7e3a78d25096e62643a089230eaa56943a9944b26be3494ad2874112461d3ca25891f0daa3bdcc4c89d305ae0b7421b8421085e2484c5289170a065c6c8648e79123609c4a3792e127b645229afd35d06fe5b3c82b941124ee246c13881672082247c48b850312421b5472d8d2511e63c84a9f85592bb2246c9af96c9124e1fac43a903d10d94d7e4908917123e2464331887d1d3a4f8481e935eafef06a4bfb514984e2349425b93e92726452447982491ef6093c48c8fdb10fa51b47f290eb0fd64004a0290c3124d4f6e69282d7124212dc49195a510a2213c424870b207a47149ed932b27d20204301987324a15c6ec5289172b4a1d3c3a089231a4a512c48f8437096e1d543a9891b27ce576636a8f212bb1628e13793950479629669282dd1dee246c13897bf84a25efac4cc74f0e82248cad28d253132247c1c882cd096e0dfac4ccd25096e246c0b39899314a17349f358a5923609c4c5285a31e3e628c479874f1a4a12dc3fa891b02ce62643a987552e361d0449189d32b4a626c411886d10de21f443c8919313a1d3c69284b71236059c3a089232b4a4ce49ae94a124ee10a4b5e8faeb13b245cc4e95d9124243247a3900708521194adf837f313e4d4c1c9838b0c82197439495c51e22411ac52c74f1a4a12dc3fa95a52dee248416b96ceb147349425b891b02ce4f9ac50c27704da3f32c4fc921122e140cadf903326a6492c7d88e771d39627625b82d72d9d626e69284b70fea20cc44b892105ae5b3ac4cc7f5201234943a7902312420b5cad284b72d9d625e14b91fcae37349436a88552e35625644b87e52b755eae61c97ab30f136ce6d98f46b0eb1fd4c3a4dbba2ca36ec7a354099232097c08e940912d6)) (q (ReplayFast.packedGroup 6 0x245c1ca935d267253ec16e9277124a42bc99f93d51f624d4a857c917215e4ea2819c24f096e05748199267124540ce49487e70caa469448e826d037e0922933c9290fce12dc32a815d04e20924b8e892923aa12dc32686472b4a512cc4c891f1242499c2ac81bf123a40cc35287271e9e249480487771f9940ce2ac89292b4a6264490891f0fce193432386510caa247446d91b9038e07149709033124a40249bb85a52bda3fd440788110a8a5bca7e6c5a51f995bceb79901ea4cf245c9ae839505ba42ba8eac64d0abe24a42b08fb31f7e2492a1bc1a502320622c2bd0b330ad39c687991b8af975a6cac897ca9e2b0a747b3921eac23194c32591aea86750cc7795769abc2613443684412ed157f644b8fbaaa93249446c91bc9cef1d3c3ec86df1cee552447887b6aa9323c43fa8e772a92247c36f95fd308e0b3496b86af0fb223643a7889710da584425b8f15219239c448d94372a75611e3fa889710c157f63fa88d90e9e172448c891b30c657f28f1d1e322753c5648f924b0e4a3c541909846a7e3397472c941b8fea225ca0d55fdad36397472c8f21229a57f47f05863839246d2738c7d90d5e552448f82cd0fea12dc36f88d90e9e432473c8e710a2e246c0b3827130c650dc1c4987f076a0ebc06593f108825844223843d12324754b8e82491ef6558c75b94a71dea3c149338ed4a7e3236444b93f11daa3eec7888f56a4cf56449334f119d6a3bd29f8c91b08c64fc4c24c3fd1e8d50de1b993711fc646f273bd5490dbe3bdc2ad85611cee39eca1b92d70f4e6122a67c8d92af626dc8da55ef84a24e4c1235849922e247c35787d90e9e1fd444b984910c221b439282c7064258448eb916b0066622c493829f05360a544919393313a2474a0095ef1de6533c788842d21e65f7aa67d369123550de2b0855b122e39ec73b9549123e1b7c35787d90e9e3bdca1b82cd07321ed425b87f5112e612443687252a760c84b08916b1c164e4c9b4891a9e2312e4abd4fad991261e2b5ed52b2f235e44656571592363c7c2d197151e8d552647895490e9e1f64b5e94370dbe1edc2ad8e7b122e225c3fa84b7295e24649c7891aa86f1b7c3fa88f1112e1edc73d8f3cad7b1b7c35787d90f525af43e089172a92246c25b97f322ed5af6b1987f5112e1bbc79e8e790e49552636f88f70ac255242e696bd12461abc3ec891b286e0dcc7d68fe326e150de36f88f70e9e1584a1b87c1122e55242e68f11124e248c24680892d7a4b5c35787d911b25134a67808928763c5428b891b04e2618c7cf8f03212248e2788c8f71cba3964be7589f852e4ec27d7c1c90bf64ea2b5ec6df0ac2432447b874f286e1abc3ec8f150de2225c39253178b8a4c5ac4ed44112e65202bccc9250a8a1e3c46e87412f32555a719c8dd1c654b6636d92d89c671d043f58e32aec7249c77990c32ec55bd644b8920abbf577cb7a589b92324c648e655d7a4ca3a74aeb540591e63cfc9cd546d9c42389c9005149923e0b34adb523b923e48ec9175683ad06247a9d4c25f27514f6e9f98eeea8df24a480490eeb04f054c9f85431837e0944a18571b891a5c6a9d5c9272756260c78c522991ca249298fc6c9263d4e8e83993a31239454e8a98928b0cb3f8cc328924a41b43649064f299e522d04949948f16362c644ba8b429ec724744738496ab63248cad883a8a4fb247c9f28458a137426c48c57ef8b825fbaae8d5d1124d5d66bac9078b01723ccc054fa991f23ea2bf3d7e71231525ea4b891e9ed33da493e55659b3e5592c0ace5b302960a6beb98289d1f3a3c48c56d98fea5b627b6cf6d12413a9e7538918afc33984bf0553f9cba54faa21ce632885610e3ec9842abb33964aec4ee59dca3d8abe5d7cb123560ee16b983ab0db1fa4c365851912e614278ccf19124d60061639800afd75fac48d581f8e7a607a954ce6d2551573622395cca9b71cfca6d51cb8e82472a8d7c9292372274c8d75059a0b224a2c3ed4fb30f9581e13b9606a4e70f3493952ff85b24bfaa8cc66f2a314e663a49398a1ab070c86a5027917e409a8d6c743235953be3ac94eea6a34d4465252fb923e0e4497d557baaf624a2841ce5d1cc624a446c90829e1b36ac6d393caacfb36c46d693caa2bf43cc463915f1246265cb3e5825abc26132907cf27241d5c2644b9708a96743cc46196c529655f3e44b97ceaa931cf4aa45181823a093cb8e9180a7df249c08e845322b54bd697a8918affb5ff4494578baf16247abfed00f20293d7e7af8cab195a45ec64192ce9d833b0449153d98fce55eac10d82112513c2608d81eaa0db3c0c8d457a9ab2221a26f6cded1ddd52b64eb91b4b1034394c40582b90d2564483d56459f1657226ddd1651b765912ae4c9211fda25448e14f9d9f3a48e2b6bc9230112494490d8dfd1c424972881cf7b0cc6090ab24c927091a249c14b90c6b07f0eccc1f4fcf85ae623a8b6cde11de54c3e04081c303c93d6e491808925e24944960c9270fd661ca81dc91910fa143c81d5269a4d24b047ad535f9a4a4d7c3a795a5313140060d69164a88724648a6887d28854d7e48d935f1a4a059c25b93e6aeef3aa4bbb535f93a64d7c4909001123e1d3c3a087552b4a1d4c987916d2b662462787c5eb21d545b62fd8f2111e6247448d8921123e45b4787826d1f9e23cc3fa95e29f9f) (ReplayFast.packedGroup 6 0xc948e14dbd9b7a371c82d52c9ab4a24a27a8cda11b363e3c7a856edae765bb4b5592c8b2b73c34b0c9724a6f3248c1d09378ac6b58d47605959852a488acabc91b00a611b4a555955923a57d4a4485450c664962a68d4d13061654e49487553109443e3f2910eb2a35344909508b9246020484557c384e242ba772c91d1dca5f0c802594f86be0d74ae255eb891609841c995eaa80323c4a00502b80a640aaca6c4b72b3d652e04490d0b2932374723d00f236953c6a7890f8b137246472e8e59110e1414c4d4f35957e2af4a2395011e6938be448886f10d9485e92892171c5e391aca3d4fb0f5e0e12ca2c631041a24727efcfdf32873f8cc185941923e1f24767593fb1263d1a89dc3fd22755b8e623892125464a9cb71948a9c33564444b8f412112470448d907b1c324bca8f7d5e9316d49d693a91eeb27b0c94c2d593b829e4f9ac9cc031018d5efe13897beb26f12dc9c75935ab8e386483d5809a4522374c04523187320b14b38510192464404918932b2dfd64ce0a78fe0ae2f234cb8b592b831e2cbcc9559318fd6445ac97c4b727d163c649083b331e164b63fa971cb2572d0476d50d79242435c16b83b300a6386482659298cd6198c5b38ba7324f45d4ba1501ba1e639c480d937ab24b1b3cc365757849e5d5ac91d41126955aee46096bb124d44be46d85f50fea4fec89759219b4e36bcade5415a82a246aaebc7bd2bad3cf67908f3cb23f43cc46188c1124642ccade8df303d559ae356966aa0db41b49a8591d92321404a34586fb0de3292a66c9250d5e533296ec4530b8e2462952c39506fd4a8e95192a52d56314ac71c6c70d5e4244c715087a35a3e6a945d65925155d7ebaf891e9dcb1cac3948ee5210e4b72a55c91b026652aac8dd2e106f9542e39e950a9db72cdcb9f4ee19dc23b6c76f8934ac730224b1c81e8b23356943a79898b22f1f9c7df5915891a5f52c89d397311d627e491989f25e164460ae971123562472c87c1c90c060912c86c1bf04a2090ac85c92911e66082c84c82d13b220aa767c91f0a1e3b3aaa9c91f0da2246448f887d2aa5641e5c48b9ea39321f48e45905aeca5c92c81c5711de95d2e4908c4522e65d2ac80cc3105da30baaa9c917123e1f0428797131d1e554a75dc8c11d756166c509858b1ff19cc32b569dad3a07aac7dc8f331f563f6790965f2d695c0eb0c9702ad8f23ccb6358fb9e42630ac7cc8f30c96182c30498c2b1ef048c80358f58c0646e2c64d0f32d8a4942c24c3f33091460eac884672071505609381a522c9533ea678928a857311cac98c53254650ac82a96eb193a4ac4a9a92b9195e55b4a6a8d0f1a3a451c8318f7f282a460c68d8d0b19fa54ac65598c9193163ceaf4907aa16b42d448e58f192420abcaf958ebb1d6246ac56d8ad123163be47989289d073a0c91554cb91e6532ac76c5a310721f9441658eb88da3d1ac1cd4fb05960b74c1c58e991e65ad2906c3912e7a4832b85c5032e1553b60d685e31231424e778909329d9639e34a8ef4b1cb405c7df58e391c646b491358e19b6236b448c811725e65c9ac6fd72703522462c6ed0f31bbd5c2eb85891eb1b7597c43158d988e2452a7e9cfd32b8a24cc0de8f36a0870c6482151c791ee21cc33287c51176471ac6bc921188e583495358d5925218247df58d39252182c8bb58d190c2633eac88f46b19330e4c6458cd8b361772c65c2992dc9499e9338928ab535644ad458c9af5a3222c63c2071f9161bec378ca6b18b0c6418f95bcb187432cc2358c1823a51eab02c11b2c09591649082c52c8962fe7f2961eb17b046490058bbab2256eab5dc919023a5aea7ecc7c91fb162e67478ef4a87721f4a1d5321923606a49908db720dd62de7a0907ab04b247c14f91db2d026092c5ad5e1088221a26e0cdc123b162ce87991aea5df247c1d0803725dd62c6491848106c6487a6fccdfb1be64592701ce031bf245927d6cd4d1f593ae648d81a91d71595e48c85c12cad3ece7d994ceb15f41fcaf65677888259dc21c58ad8a1e4732919c291246538f67e38e3ca9e700d4a7958ab92521fd4abd5221821e4882a41c11529054a3e493829d251d441636896b4a0870a648ec50c7924e0a5486351cf8802342297ac919049e4bd275ecebd239e410c88253c7872a4f1ac54d3932b3d629e35387932471411e3a094a11245425e84b8920a1231fdca6d543b8da242fabefd4fb0da21b1c87389209e2315143c78786aacb00b4ab25165923645944a89006a17f171c47c984c9dab3b548a690bf0dce613276ac7f70dca21aa85fd14d20fe42fab81d3bd2e064f2a80fc8f10eb21d6c7f9914d1ed558c62e38f252c62246ab79cf250b8e246c13682469feb225c8658866a493096492452678fd6499aa6bc919029e535abaac8972ea95e9ebd389249f9b46a477f93509b7736ec0948ef2a98724640a994c29d4324947d286a30e7a3a8296fd2df12513d3e8ea891aa9db53b4c3652dfa5be499e46191aeaa670b7ca9953d5859a5fe27abc2cd2d2d42be1279748a0670b7c7c75675875e0e2cb3a51d592521fd425b962b049e193432a8929123a236caf291d5234a527cc4c892104e2248c8198927096e191c0ae8249215e1564b24939305be5b2444b8925201216947ab525b923a1694af6860f24b542bec4c89211246512c48f891d11b6))) (q (q (ReplayFast.packedGroup 6 0x3c6c84ac91b12423f147a099352b5241ec84a9088b2435d7449184bb10fa1fd443194fb3332249446c8f852bca0e141c88c2f071639247388b2f252a2d9c794929d20e6246c84786d521c24a4459b8917192a320c4348895196e463480c89211e36311c6928f7b0cc619bc334905d174e6704c378235096a3ddc58c99211a9a46bc877946f25161d54b748b6f32525b8cb319055255652245be98151fca173c2c9930f2b3a2d0c4938cf928f2082c10298552ee2562483897932c8e3424bd55489a0e6311c5c296471872522462792792dd64db27c2c87d09762cbc94a8b671e524a7483987f512366664847886329f61b54bae8923124a23648709291166e245c2878c95190621a444a8cb7231a40644908f1b188e34940e4900f202e2df4cd08ba733825d0c25a84af04da2c6494f96e31a9a4a2c82a96e916de2e14b2397a31f0a1b5448b850f11b253ec43e87f52b4a0cec19e91b328f24174c5690eb20ea3a94b2f8e95248a5a847628ee12ff63a5a7c2c38528220e441c58c2f1872313cb758c9d25623e147bd866f0cd23b44c378caf2ada3c74a44957b20123a94b548b411e1a59f47e9818d090a604cade56a9a59a5a147b68c89193232aca9593872d52503c969848d2c0a4b3cc90960d26513e1648b86d5315a41d475292451d2a597aa44d07316ce43ccc9096a7259a2d049e5818d30255a9e6238c39189e5bac64e8caf2ada2484b428f6d2d4e322445a8c99291232ac9948f84a1c30e541c295a506760cf4af299490392405c48e825104da51e412350019e3e17740a79000aebb12ec43e87f510c61b54847975d202e43e446c8924aebb12ec43e908f0fea218c36a9739123a21a4bae81bf123609b444a94fb2032248478d99c121c23fe449287412d1a5db487998311f8a0ecc7a097fb1fc65494c9a907b2102371c7798f032c0a3dec84d50e191b22492baec7f5097657dcbae90f928e220947e54ff9924e3fe4a3890e0b383053cb2059bfab22248416287f50976248c1c8892511b21d4c8d990f324320dc47a0907ab37b386cafc4f1bab22119c43455cf891a573a9c0c8872701616ec2d832d2165616ec2d8f1ab37724947d2966ca48f5d6492359b9924a1d44a6659b796f64b32cdac91f0a1e1f048c559b3a3f6260c8fe57e1923a2df48398b852f913dbe7b796e9165e5e5ac93d297324d3de6cd48f78add731acb75523598d648d2b73cc6b2dcd4a8e6349234ab27564c62a548ba9164a8a7c3cb9d1f0d48465ce92109e533ca45b952959e524a52949d29316e55d669498b749f034a4c94a5699ad323e02943d699250d3df6b4c8b70acb359647be5291acb24a427b7cf6f1ef95f0e0a797c2a25f23c48975433a86624826ddcdbb123565ee3fd997a9f230b8c7c85949b29224a27d9cfb312514c8699089189e2b3c54491515fa2be249a7b4cf692eb15f9ebf38916b2731b44c9c54018e8e5002b8bd717125140ae815891ab22312dcc8853d9a7b224a2c90cdad3241645ec8b8928b18f631c48e4fd99fb2247a989d3131251632646098c8a9070704a41573dae7a247ac53d8a712493a867378ea0a08f1d3c82357098fca5c22ab2c2c92ac9605630298149edb3db49e0553f9cb654facc8d9911251397672e97e0ac7758ec494556985a605bc81758638ff6618a848c6cf2121576672e95d8a887397ca215801b002247a9e7c6cd0e9a61b2a1ac6c5286940868108924b147171c792963120c2628c9e7833b2ad153fe3aa94feb36315148df5927a53a649a896c2712bdd649ec938f48b33321f4ccbc8f10da2218acd5d9ab2526596494859aba52a66acccb9999254266845ba9659225966ae5b9929d254266ac8ba59af805a0594cd6c2cf2c5d66aeb2c912cb3533dbc94859a792463e3c9bc59a386766692ccbd9971eee2e9c49488f316ce17bccd18924b34b51e498d516791e61fac8b359a396ce499c49387f516ce2374aac95e526f1665eccb96592259668648e8b7d20e6641accfc1612635667648e8b7b22fa641accdc29b22d566665be891d252a41cc94d5997a52a2dd494e543788a650daccad379124d664e8049454b32323cc3fa949eb31f4354777598d9f3e031acc5cf2916ce4a545b9929cb31324943578f9cb30f43cc82c5985aafa21b281ececb2079660e3a089249b7b36f47795981829a04b480355cb912e572abdbd2812f6d65fe19e90ceac17582c48c4fdd876665b2cbdc3c532f63f72cbec40b27d565ee75a8fbaaefb2474bbe860f2bd965e686191232bf965de49192f3053a64d4ca7836d243165d67a09591123647dc4b595a8afe3246c13b8f1f2fe165ce42994b69f233e2c1738f90b2e30a74a36921c9d373a0c74d5169924e247cad2874122d2437acb7d6c5296658d477758d984f60ee4c6c548da736247abdbd7b7291965b60299752b27353ec363988f1241569ead3825f022e3bcc7cf9938b2d721c48c659699c0a429ac4bd897124d659e7658922b2cb01ec048833d039a484acb1c49522953cbe6d78da704a242cc04181bf230d3c1e3348f06b127246c236813332ae09e40299892afc3398c80497e09e4f3c9c01b91ccaf23320c9689790b1ff17bc32c98fe9d073a0c9254e9d922e143c74e57adaf5a3cbcb9d5345923e597c9a25961839206fc9fb891cb2bf0224b0f595d831a062c06a51c39242) (ReplayFast.packedGroup 6 0x4a7cb718917326a143cb748b6f170a591cbd18925192a51bc7568e912c52491464186eb0dd241546178c5d18725e4c6278c9d2e764ac46449877193255b478e92bf2a5632acbc88ca5194e546c9948f6730d94afe48d826d270e4afca078d0927ba404c90e571592465c542e387f50b861724a38971d1e4a246c13696f31f863dec7cd89170b861724730853b2c523ab4a3789249f373e6c4925715923a5ce436794db124961b6b4293cb259948769ef8eee9c8f236c72359219f96171c2e185c909762cbc48d87f5124a4024b8e99352032248425d891b1f963924c9090f3124a42443fa88530b92170c80494b726564874ac8986d124e33e4b8a971d095e12d47929207337e66f461789271f1659747169901063a046c9a2959cb37b66f4c3c8ef300920ecc83d59bf8fea3f2c42985c90b86249480494b72032248448d992121e64244995921d240e30bcac88f25337e61e47c55345a4021054ab1521d810e48746ed9830a43b48744c9921ea40f5644c9090f30fea3f2c42985c90b86249480494b7265661b44938cf92e2a1ab446c84af1e4a246c80c8921240e3f2c3fa85c90b86249480490192b2264848798853296e4cacc36892719f25c547308f25072a0daca088391122e143c9a29591124261e49e98f4120f5481e9038d171a32444cb98960f082e01249c1927720f63724194934ca40f3f2c2e38ba71c922d9c25d8b2f1e52246c3fa85c90b8624948049291166e5ba48ba97432032311cb3190911906649cb71905516de5644c9090f310a652dc995986d124e33e4b8a8c951a9a3c944908d25240e0de41b88cb7283e0cf47e585c7174e39245b3887d09762cbc794891b0fea17242e1892520124a4459b96e922ea5d0c80c8c472cc6424464199272dc641545b79591324243cc42994b7265661b44938cf92e2a32546a68f2512423494b538ebf1872313cb7599292c1a3e74711973b1f6a3224b599954a83f32949559535283e64a4b06541f988e2484bc98c9d195e55b4a6a941f257633f4796952b203a32ac9468c99228e322468e973b1a1e313c6848c3920263afc7c794072795481e7e585c7174e39245b3887d09762cbc79487f50b92170c492900925222cdcb7491752e86406462396632122320cc9396e320aa2dbcac8992121e6214ca5b932b30da249c67c97151e4a2484692921925e2422c48b96a71d7e30e462796eb3252388a9a6d34d1f7961e6c948920a80f0144c094e23992a249477e8d4d12362484b06973b19123e74caa8f8b27a6388ccda8ef3196e0124a039879240e3bbc0978d08b2ab246c49099bd1de6012483d8f65240e0dd48e78cb732a93e7649286ad12425d04cde8ef3009206d40dc907b24ee0eb47ce83651e2d5a9e5a0967d27965d04cde4ebfaee2591c9089737a0e666dab8ac4bb165e246c7e585c71c921fd42e485c3124a4024b8e9291166e424464186ad11b2325494a8b671e524a746a68ba71e4a406462389211a4a0ddc162837b06da37846178cb721163ddc9cb993520265ba46848b6f22ea5d0cb71966320aa64a4b069793193a4ac4a9a995519125cec6278c392e2a5cc4b078f0d27465cdab8ad2b91e5a407494691471a3a343ca6a956d195e3f349a893bd00925dc4b8a964732123afc5c95955993a4ac4a9a9877193261e4ab68d171a324afc423952b1f9a32aac94c91b00a609c46fa4fdf872a4bc2c9ad28b1632093cc9959219f96170c2e484bb0fea24948c6d0092af54386b9f93c31edd4afe9c392bf281d39267e585c30b921fd425d89251f0b4024a675045a2c241148dc4fcba03224841d98fcaaebb4b349e192869f9721f425d8b2f252a3f2c5b38f29253a5d7449187f510c653ecccc892511b21b548478f85123a403caf28385072230bc1c58e491ce22dec48d90e125222cdc48b850f192a320c65b918d10d240644908f1b188e349425a8d4d235e43bca3787551df64df4c0a85a51fca164c4938cf904e2648458c928b2dd245d45b792a1170a64d47ef8b7b25222cdc94596e916de2e1494a8f29253a45d49508cf9122e236444a8c471242198c33786690b9e64a45d3986f32aa2d0cb7196632f264b3482a92ad242254d4b5396c31c6e62da7efd0eb2fee06cc0db85eb1f9a5ec48389725254e5f2482a966325565e4ca9a8c9d195e55b4a6a941f257633f4796952b203a32ac9468c99228e322468e973b1a1e313c6848c392c8e2e9c11c822b04763f7c6ef916307fa51f2c9acf851f9621f425d87f5211e218ca7d86d5124a4064434891d201e51bc8778755302a16947f284bb123609c446c87f51ce2248478d952530623d04c9a8fe320f63ef492c8dc7044e08d4b4e5921924e3f94491891b1242053cb119921124e248c0bc81772b8a559c77782972402104c721900125e564867a08fbca003021c90e4fcb897621f43fa88630daa423c7c2891d201e24949fd946e9f0b12ec3fa887d12366664847886329f61b54bae8923124a236487089170a1e40644908f1b1f0a57dc335826d28de510c7e5859120013e1625d87f510fa246cccc908f10c653ec36a975d1246249446c90e1122e143c434901912423c6c7c28e712bca0e14a08992104da422448b8921037e053c11398ad1fca0794ace8f13040e490ca928f41326a5f12844c87d09761fd443194fb123609b443490191242)) (q (ReplayFast.packedGroup 6 0x63ecb7a90071d46476caaa98890366494abf8c39126da2492c48c92911e60e4416283b33122249419f90eeaff33ee433089290bf623cc32b8e792d4224926e0c64b0c9e21826e4cdc91b813aa649485fb22ee24927fbcb8532a93ee63218fb8a2733f74777596db2fe4ec27dccfb9096e65b26eec093294a037c1b58ddcb2db1914be6996d125244e436398469bbb37946ee4fb392523ecc7fb8ea920115a862e5946e9f7319144928fb92d42248caac962b12393ee67dc8928a4af0ecc92b93969f7324947dc892711e6499ac74c6c731d13ee6b508fb921922494cb688d92ff20f143fd84252fe23d52bfcd0c91f725a84cb6913902a6110c13b892511e65fe4b8496c905ba0b7c857570988861b1c13b88d90d5e5c2444b87f5201620ccc598f1f2fe23ad4947946708524bcc9c68f011d064c327dcd13932da1b1c47998469dc7320cbc952699b4a368ca2c978ea12b1f1c394918aa4af373c06a523d9d3248f2717c55d1c5d5a8689c996d123256cc4944e2f91ee5a727e5c5c710fa23cc432596db2da24a2724c92105ae3922cb6c92532da39e42e5900911e643bacb6d96d124a44e4479892104ee43247e58fc511b21fd48e58e7124ce579476189269f97246425b8fcaaefb5644cba981320f6049c6de4ec392420ecc11d84b7095e12d48c8959132ee3ef2cb6c64532da247449288dd11e624848648ec30ab252141d9960733265df48d74ec3b2da247449286751d86248489c827721920ecca92814f2c0e5294aac8923308a62e44798661123a237481387f521de5a947179191208e22e484e95912d42184492b596d924a432413b8ec31242472c49187f511e644e487790830eaa3c841d98921029e5294c22996d317263448c8812d2b224e5c84a4ec3a272249413b90c91232510c76188f30fea49a42ac99929d8744e47618924a4d321f42e388f3124253fc1d9965f294a218ca0198b89d87198448c850f0b8e21f48758ec31d0223cc3fa91cb1246248493483b31dc661144365139924a24a489c91cb12455eae30b91e8a27324a489c8925123e5eac7dc87f5124a24a446e9559072223cc9338927053e46bcac398b32bca457c0f09250a273432413b89252f563ee448e8133123e0e4449488f324ce249c14f90ef11b21fd48e590832d4a56943aa958731663c848af8de122923f4489c83f32dea47dc8ed8dfb31113ee648f8929072223cc9338927053e225c87788d90fea472c84196a51f7656943aa958731663c847dc8de12292448c0f09200a293247c8a496f52b6d4db649488f321de1fd484195a50eaa3c841bf9279859a5bd2860c5c721815eae48f8925125223cc49082c521de0ecca81558985964c02a7bd5b729ee5b92c37d86f23514ceeb03933ab0ab5e8ca144e7fa77a44aa800cc39200151c648e8c312cc651c4caa8c38b0ef225cc3b4e819d0239fc8755407ae5a501a987d72d2ee161be2f0986ea9130df4be2c2d729193c4e0aa8153308d4226b748928a003564ca38502dacae3bc2c7bc1a531ed37766ee902c9c87224c4388864aacf45fcbca550d912e5432989c9290fce4c4ab7ad4fb058a5bd44305971b2e2248a96dc6c325b55a763a79434a2c71fecb4d843110c1502e3fd841f2bc2445a6dbcdb71b7e416a98ec9191dde4c74a0558b788824f8c96e8862add702e405d9186b307660c45953ad923a2dec2fa93ac9b7b52946de54a3923a2df483994a2a8535e4ca1496eaa80f2e14caad0732c8d388e5b38ebe9f3b0a7c17f56a7af5a5e2a7dfc7fb1f7d507e49086ab1d053e867d0891ca69b511c9e553d38b96218a8f8c1a9009247c2cced99d16ce45d2c5cc92105ae425aca0c919328262e28dbc89511be46dac3cc9172a0214f49215345a5c25b227efcfdf124541f648f8e9d20f964062d18847106950d63e09434a6ab30ec8a15043a086247a702ce0526a945c62369928a1fb091c4b98242afff11b402983b32ffd4b6e34692daae432474b909664a4af495cbf89258ac2b24640a98447260d57d6afa9615123e45fc490560dac1a43f48b84e2d92521d4ca2a59bdaf765aacb7359bf923e3bcc7c59629873258a2a55c29f059e539a6dac91b009a36d4a555207af2e4b327cdcca526a20d1cb2dc2072cb561ee104987aa8e35e4cb7596abad56313a90ecf65131a4772a62c3b329895526b328fe32a91503eab28eeeb183246412798c0b337247c18c999ab0db05741278248a177248c3a590baaff30b5c23397f8af235edc99458af8dce62bcabe58ad9232221cc5658f1924236946d1939731e154ae4938443023a5a5490087fb21e655ea95fd2f302ea0a747129200b0ef432cadd548da9f60b14a4656e991e65b02b41c5132d055966b2c96e9165e4a2ac33c2710479428e8519866b27f64fc48d5631ac62443a958c5c725ee246ab14c03326214f1e04493c6b2435694abd89249d5b12dcb8a4e498766248448d8fc5212d5c5625d87f51f961724b8a887d09762cbc94a8e4916ce3ca494e8fcb0b8e35345d385c30b923c9448d9019188e24843fa8d251d5a3f2c2e185c93242402449259219f9612ec3fa85c93242391c80c891d12363c94136914d1df2564448d8921076656a4096939721293ab643586cf0da2597c65b8ef91d5a40244924eadae3a391c948891d16fa668459b826d20e65bccba18fc31ef6) (q (ReplayFast.packedGroup 6 0x2494b5289290bf645dab84cfcd2e11458e13c81a9008a225c8b19006afd34bccbf48ef29d071feca2a5555992a4a6aaf6cf2d2bd94aee95d901ca2c3224c8b053c3a7863b6a7bccf6f27863de2a99d2bd2a65523667e9387291a4f449b6cf2d26d9417e644929aa35346a482f936f2aa94d5e9ab928ca8cf4a347bf528fa57a53548128d08ae1354b48a38cfd27a1494e67e948caf73311449092a72f72522a94dd2af193254d494d9555a57255b4796968b2bdb407468e92bab2ef32dc64a92af2a6a4ae4796901d251a451c68e968b2ada4dbc94d8ca5194e546c64c836119124f2ccbb589faa6a55b495c968b2a673cb468e936d9efe4aee8a3928ca0a732ac8295387a70e4aea761d3871a215356a6a92baa91b53546884fcf993e32c2957cc9d255d4a6e64e8cb09f033e0494d5297a52e4a6a94ecf8125394a5694a929ca7174a5c94e4f2d9a9a3cb2946cd4d25195046a0884bb0f520e0ab4cc8f7125141168228928a4170c1c905596fa1e62304cb7566bacd63bc280dc4bb20355a864d996a09d13366c7445971b2e2249ac2dd9931251391e7238928a31b46344944f859f0a24a2c90d921125144be8978928a86f053ca1b5981b302246a84ad095123d64f6c9e985aa2e345c448d57ff858a5ffa924c4ad2491562619d9588a3c7478c48e59b3b366249a7becf7d2d3157ae22295eaa9070f24a414ea19cd23a82ab2cd9b2ac9605672f9814aa7f1b84a9f5855b0aa581a7bed6591ef965964918de132ca4e2a905c3032bd245aab52d6a5125223cc2fd892504f2472c46c87f521de420c49195e50eaa0e54790920b1fba0ecc7e7966f3226651ca46812d1d862182905c92512521fd42fd88f3210643bc3aa91cb12460e5446c95e52416249cb52892126da6244a0d9533313d4db649089290fea17ec47991cb11b2579449389192b664de448f4ec3b2ea24628e4d1c912314f1e12893c6aa6f0cf4961540ba8164802c4fd0d5313d5a96492891d2ab2248c1ca892911ba23cc2fd920b124e1fd48779083091a57943aa8f212d4a0ecc0299767208e3f3ca9b9947123e3ab4c23891904e23b0ab52c92512521fd42fd88f3210643bc3aa8f2111ba5794b5288b9117e55644918395241624849ce936d24b656ccaf6891923aa63faaf6c921125223cc802993924b6610c9a9536d92521fd4479908321de1d5479088dd2bca249c491848d123e4db414f95871bc24524cbc9203240210b47f295ed318541fe23193d4a713225c9c45769912e561cbb486e120fd4c9e48e88e3264d54de49180e3010a54dc6ed944cae7f0a749e54f799ef25cfa751c29d21655df644b82790766014cbbe52bfa0aa4ab27cec4531f39482eba28924b0df46a42ef986eae97247c617974a9bbb3e2ca1c8085316148d60d68fbcb29f653ca5a4ff7808a401a9cec67527395d9e1629766b197247c1c898caafe30b5416c9138a49310fc24383a524913e0e48b855d0b8e554a9eac44127a95e56617891f124231148b99794ae9730e4ba557eda5222cdcbf68f832fe23fda963cf35258d65b6b24996cac134ef4b0c9608a1531fb485456aba5465aac91a56f5957e15dc55e58f7829a63dab6ac04d200d6296022906eac0f311449097a32c0d47c67c591f11de53e4e4908f93106620a475a98a4a79b4f3448f5891a9f61b1c97754df8b8e5214a6f5405abb25012c2cd39727b5537e4018f3f2196537a9ffc14f25e64ffcc2c5977a59a5a14bd6cc3b189e5eb2a1bc255006e50da9ffd0a527fd65165c999451721399e6d88daf2c1939967328e672be939be7368e6f2be93cae6d38da92c19581ebc997b920015d1649485fb2e895fb6bf69658ac1358249e5578b985e5e2c8a19234a64f4c9cb038f2aa627247c01b83a1053e4bbc4c49204a5c74b8c1bf59b991c6151ccdc520792322c649de9206af9b24a446c96269d533aa449291cb12515b463e099229d533aa449296d12f9a24a42fd9313096e496a989c9252da23aa486484b72625496e49490ef0d8e1d5492d531392425f3449488d92626249c2fd971521de1fd448c95a50eaa1d4c7388f21232208cc11d84af096a3f14ac88fbd076665dab76d6ed19115b46b6885f91cb2397cc488924a1c32cdc8705327923a238c993574591e6499ab68d6d10bf624a2b68d6d1124a248c7548fb90cc25d1449089292b6623cc3fa891921063c848ea8656ae8b5d1449488f30fea420c7908656ada3249475496d10d8e496e49488f30fea420ca0d56d1924a3ee433089212da22474471892933225ef447987f50ea63c8492d96d4ada324947dc8661125223cc3fa88d9210657947908657290e5b447ee8efb272d3aa675489231252472c492540796fa501c48e51b78fba46da96fc6af112e20cc75a8f54afe33df49e1972cac53247c162831f2c513aa64928ea90bf2396472f9891925223cca374ea99d5217bc48f8fb9125223ccc4889212fe21564bfc8924afe324a447985ef1f72198432b8e792d422492bfcc9290fea408ca375891925223cc2f786613122195c73c96a112493aa648e8ea9123e4324bfc8559125217ecc4889212fe2249444b892911e617ec13c907f123e0e4433096a125be51bc80588d92396420c25b88692dea249cb5f8f1f1ce2377411d95e1053e401c90591db257e246478f8f210fea23cc48f84b70476) (ReplayFast.packedGroup 6 0x5edaa3dc927123204748c895092d3658f4a3d8ea2a6f724a43a788dd26f550b649488dd2859589e49488dd2c4d50b63a091b0ad4b5a94a1697d1029e5902a16d42d125224742fa89252df250b46f8891d12522494aac892311b61fd489685f52bca0e54989829d1eb54c4eb5297d1029e0954494942d123a2494aac8923262642e446d87f5225a58ec8238ead096e17d4af293b725e604648528dcf04e264ccc9c8deb2b5221aa6e7c255306264cc6e79912adf3249c46192672df212ec823512da85a5f4449290b925fe2474aac89231252095425d945b038a5dd26f8c2711f895326bf48db12ec550b648e942d2ab22492a16c921123a50b4a64891f0d8e225c49487f52fa237c489690b9124944b64908929123a236c88e89272d9617d4af289232ea256ec89654c992521fd4a6488c728023b44b7c84bb2b4a5a5aa64d7d1006e225c49488db0fea17d449183a11be246e488e95e521e65324a4e8927069a5b2ca1b98911f3a6224a6b95bb216244bcba84df1afa25a9425d938e9d8b06a4c52c27131495aa643e892910c658ec2e19494b26f12dcb64542d92425f44494942d123a1fd446d911d124e5b2c2fa8ed12bca44b4b528929285a1fd4490889729f65f44c9b95baa25b5a944918255029e04747ef9141052e44b2a16d6a52fa212ec9c74ed1918e17d446d9982afa324a4be888c71da21fecb52892511b25f343a081c92d1a514289dc3f722755f46be894fb12463b443fd8929124a42e41ca942d2d52533cad2966ead535aa4a16c923124a0e5449488d92fa23b443fd891912421b1c36d86e1123e57dc8a8942d2fa22484363891f124a248c85c96a529f63b4425d8f511d8a09c4a3c823d1be253840268f5ca85b57947ad57d1afa250b44918ed10ff6246449489252172533c3aa87532b4a0e549a5842d1d5a4d6448f9379124d5f46a1689231da21fec48c96a51242225cadd842d085e5f4448e93670392249449490b911b25794ba857d1885e10b43fd89290bea236caf2935d21722492a16d6a92d4a50b413684bb32195aa649488f109763b4449183952696385419e94792d5150b6b52892911e2248c25d942d123e3b1413899af2b1950b6b52892911e2248449184bb1232247413889251da21fec43e942d124e5f44b7b8f1f1b665a9425d8f2527cd36ce9c48167085e10941e68f5d1b6658babe8c91910fa248444b8929078a40a479293e6a85b225c49488f10976230c96d96f92b4a1d549ae914d085e443acb1c3b1096a658a7e9d47927cd52aea55891e9da324a47688fd304a250b27e9cfd3124e24a446197d10fd646bc49252c3a29a445abe8d6a509763b449f356918fd660cacc2c4b7097656ea897c92911e244bc9fd88971cb21724cc2557f92522374abf58378b86407aabfd57f12514a6e6228c9525362492a70d4e11ddd482ebd6974a9fa724a43fa8fd2a9a3249446e87170e2a53427e9c92512523f4c905983724163f4c6d18d9b124a3b4448c89292d4a5a4475697d0b06f247c1cc9837123a533c3a095a52586248ac1bc9290bea556446e91af2bca248c03f949ca4173f4cb5284bb30213f4eb5289251da2246449490b911b23f4cb1d87412b4a1d543a98923229a0e54b48826d2416248c44b9837295e3bec2fe891f22a25164a25930ca41724849a584b71d5a12d4257891f22a249e4ab2976724163b1c1d69629123e12d449488d92c761d0449183952b4a56249198301061245ac2258df51de602146f098b131664dfca164ec79d8e4e54910824725f23dec1268fe51bba4c448b593e31e4d5a4649488d92c761d0449183950ea61d548a695a5217224749fd983712424d2c756891f058a5a42c1bc897318652bcc1b4fd389763b44b545709a57a54cc7968d171a323dfc20d970925195aa6b5293e6a92b1d543a98e75acbe505a763ceef281e00b449090b1222d55fe478874f2c753b166cf8da505963d728a8d32b053e249c2cd88c322a13b4649487f52d4a3b4449289290e822364463968d12de5564c86891c9da324940b48167123224a476888f11d8a249c3f592672afe60ca85cc9290e9e23c43fa94ce9d8b3b140b2816121714a6e61c9607189e4abc94d953519124ae4b9d8f2d1e56399480e906d26ad42e6cd3891e9da3248c492892902ce05940b0816912323b44bba84bb21723b1448f816102ca669a85cc9270b36230c3f5887724ce42e4c1985ff0bfa3b1c7788e750c1a5252768c9212d4a05840b289231f1e3b1448f896f02d2059c48c89291da205840b28ec5334e247a768c9270fd621dc88b84bb2d2e0b2cac6530da22e62cc9864ec5923221f40b48ec50da2059c49488f130994aee79692ba9dc34a3480e4ec59d8a1b3c49486d52bee249477088c70e822364aa24ee1925253ec48c816502c2248c7568f5c9d8b24644948ead1d8a2494b52896f2ab2643448e4ec5923224a40b2816112463e3c1ca8ec5123221f40b481671252225c8144ec592423ab49a54ea596822d0ca9393cb036e457a8c7d68b1a3a451c956952d2a6a33f49c38d0b231d5386a2c94e0a7874f0cb2c50679a4a451abaec16702d261329a6d2cd269a5d729a3c91f0d8e4d1ac46d88d20cd41d6abe9358a2bf0d741af89329bbb248c14f83a11bb94c3643b887d27c6437ab78d32b2de14c9633a9324a147249c22990a2ad4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472448d8df107660b14138805326262494493891b23922484b1282c5076637c4c1888db0fea33e46848b191eea3e44a81968d21e609c4c968c95236a45fc623929116ce4a4c5578f6f174e649c95391752e8624647568c312cc65eeca92992f1a4a32dc7a28f4b10523c7c30c861522ca4eb45c98dc52c8e5cc49e093572546417a7a2c92122fe311c9488b6725262abc7b79927254e45d4ba18c312cc65eec25784b51a4a246c6f883b3058a09c45b78d0919f2249cae48f452c8a5974b98967d0236079cbc3917b26ae4f0475f8b2f25155e1e490917f188e4a445b39293155e3dbcc9392a722ea5d0c61896632f7634941d98b6f1a1233e44918c832ece0d1c6528b2f2f0d3e4649083b3058a09c4820976f06fa60f4ad294792366383c70a90f31f225722b12c921076658941bd891b239209c44908053294a5894cb5892719f2342458c8f75123262ec1138235124a1fd4b0d892122ee565cadd959120f63e2c08d95ab03d562ee48d91c904e2248402994a52c4a65ac4938cf91a122c647ba8919124a1fd48bb9597317641e2ad5d5ab1bee47dacb5c921058e10d484b5625924247241628919123609c48208f2527d2248402994a52c4a54944938cf91a122c648e48f75124a1fd4cb58fe311b62484029891722ee1d3cc5581c92b2e181c30291032b764464ac8889520f65fec7c5966d237a3c0c76f87ad0f46427486d92410a1214047ff966aa627564483c4f75a5222d9c9498aaf1ede45d45d39743324e09c45b78921097623c465b976f058a0eccc978df130624f9c1c8837d1a4a60f40b2816128f2248c6408c952b12383c492818f1e8a3dd48bd8b41165e5cc461893132855472648c88db1242245c48f91c90c06198c3fa88f31f06579475683b3291147268e48924ac3743cc246961b256d47266238c2f25222d9c9498aaf16323dbc8ba8ba72e86598c9bf92a12916246c138891f16de246443e91c9313e472448c891f123621f43fa82710da2500c7569040b13f3ab4c979041313e3c94c2651c99232247c48b891b10fa1fd46238c2f15324a445b39293155e2c647b79175174e5d0cb31937f2542522c1388b6f1242014c68484bb11e223b447593e9208232dc692816502c23c941d998311be25494c4f88672b22562492b93972fe2440c6e88b7b23925c4c64a96d1170a3b3c747912b29ba3bd4c3792872c8e15ccb428c39284e6064a91978b2556320c644936f193239aaac4c92107665b3cc1e951f2b8d627e48d89211be260c41d98271208205840b293e91a4a32dc0298d09188e33e44938b6729f63f9cc22983d192a248c6408b2f1dde45ec82a8e0f25563d148e09731031e627c5a0958926dd5b76b6e9813232541e64908df51f1641ea897c41b225d64165578a99122e584cc829078a4431d04abd50f1924e248c14f839127de422c8ca5357996e45fc95192ad2a6a4ae49ab5787955e247c8bf8b672f2e3afc9e092a3255a3224bc392b525723cb480e928d228e3474b4597a5192a3262926d363124e430c92690f0a97352e448f537fa5264a72c59c91f08820b1c14d831923b5421655f8abd225615e48424f9d863e3e727d6c5030dda536c80b4e5da8de182c80b965f1cb950866418cf9124e555468c884708363f34956953519f2249cbc392d1257755b4a96968b19fa4f4695e93d125753b4624693dd2c4653f2b9acc3926de313cab6973b2e6a3b429abcf2d203a32549ab542996f624749458c83188e2abc5b38ebf27925e8ca1494211f593d365578f4ca0bf342467c8927194a329ca8d917b0f3a583c641905ea02b397c3029014b1630e44845528985ae5b82c30ca99122e54b4c309891251139ae67c956d2d1654d4493989f2e1239acb0756e18766415aac1d5832dc23bca919c3b320ad4b2e1d683809e9b4f247a6514592463c0c9d58fa52289560e07695829e9b2d9c54c891726523d347378f032b364b2aac4cba730aa36cc75f8b852cf22dea763c60921dd5d6ebb2912b1e0a5c82b17d62f2eb552ee3fa900b1f763c7c20d94bb1b4e5c82b8fc8b72e3d52be1299438ac5f39ac8954f4d96ce4ca47338f2b2c1a5c1c7a64db3af2650a47338f2b2e0e591acacd96121e66562b7bc0f112655d5e24690572c464f7416c93932ead3e7601a8f9c9da34ab4a9695351da159e6945967916313d36a238f4ca16b247413781bf1b5a36bc85a89692e4148360df891f091a48329b3d4a32ddd656649381c727264c54cac4f87aeca42ca981c927091a4c0ab43d75b2d0d5e469e5975b2f21509ebdd99bd22fe509a9e4cb6715324a2c96693c9122d428e6ef90a2abaf575c48b5737af925cdc7c354e1ae6a463a905d20b191144be10391f8a9af12dc0b790409da333f4768536d83ae66ca751c8f132596416b7a99049e6b311479a89209cd3403c9fb4f35af5a5cec79a97b6a91b33e44938925192a45ec955936f193254d4ab6952d29195c6e104971aa7934f247348ea29d873cfcca4549f8fce527aa54d2cf29523b0aa1bccff1d85500667e8ec3280250dc9b65889af5a5cecb428e651cde5372c48d7652dea41b2a1bd0ad1a393b4676195eda70e57b2a00d0ad29a937ae89592869b9f0454a2c563bb2f22492989d28b1d7d422e491833d211544b647990eea10b15ec84256f9996e627abe8d7652e0d3a8e5b39685320a) (ReplayFast.packedGroup 6 0x37d43fa8f7511e60ecca2289190b8e63ccb20891d04f252940df874f1eea246c4908053207a1fd44798df5058a0ecc1c894451232171cb9e8927053e2364b20891d04f23bccc638fe31f3a63448ed569f924e246c49080531bea1fd47ba88f30766511448c85c731e60b141c8973d091a590448e8ef32c0a59fe11596e0b1e72484162831f31e656da7cec5c72bd262dcc3e87ab23795cf649098132bd25cf2a22d641123a37d41c8892711b224841d982c5207a3dd448d8053288a3e74b3f5445858a23cc3fa891712323f6ca1d86630b8e143c43e939b1d5a511484786eb0daa5a7caff95e49c3b24847c58ef31c3a5722c68c7f511b21d3ccc3891d037e23cc7c581272c0a08a4c6886e70dca63927bad03d0fea34944908df522fe246cb20891d04f241cc9488b67252666845be8053155e34246238cf9124e4dfc5d39743253e5b8c16299c1076660c448c8b191fc6024c7b78f75124a32545b788d92a062e14b2397a3284e583c490929116ce4a4cb2099a126fe2e9cba1929f2dc6311c48e907316fa2abc48d99c116323dbc5b78b852c8e5e8ca138df5058a0eccc1889252a06236464a892719f2342481e8f7500a6416c0498fe3123206fc3fa8d2504f212341c890ef2af63b646d4967d2cb65cc4ac293c12d56320c8bd8767069646fca9d93572cda3d2c3d5985133093b6649082c507662494a8187f5072255ec5578f6f16de2e14b2388d930623f8c692917f00a634246238a99122e3e2cb22907b1e9656448de90812b7620cc41487671db21eac75a8c8322565dbcbc98f711d5a65dc9888dbf2e61583e4918c812f26583c49082c50766540c46c958521dd583e9e08c891932583c6d4967d2e625aaab07c92522f632549b797a512420b146928d091f16591483d8f4b2b2246f484095bb0f1e1eacb078cb7231d5aae4908a9925222d9c94999a126fe5d0c94f96e3188e24748398b7d155e3dbc5b78b852c8e5e8ca138c3118724f04b5592af122e322464c8fcf256a4ae4796901d251a451c68e968b2f4a5e84c4892cf1ee24d9aac2c7f51d5a3e44ac29998acff093c4938453023a06fc490829f091a4364b3f9201318a5dea81ed641123a46ac48d9641123a249c939892108ce37d422082c704f2014c48c83b3325e435c8268ecb063e248c14f848d072265fcc1f8ef3023640f4c0b583f924660fc19d8de0b02f605c4934df5923637d40a7891b12423ae46fa88f315325904617891f123a09e402987f523562cbc8cc96671636311c48e907316fa2d9c557929121c22dbc5c293b925164b34b098c39189e248494999a126fe4a84bf0948b2cc6509c1d98d2504f2342467c89271f8a58ac4928c952c1a12bc25a973b2d564abc9e886d106f645dc70c8dc0a7a332dc82f953526de55b4b4592bd27a23cb467e901d2a5a4a3464c9147191634749948d172226593c942546d924651b449356678fea23cc43e90392f8a5df26faceb9123e590448e89211236245c48c86631bea3c943fa88f31fb621f47c18fe507663ab4be2903d2736423c36a901706fa5694b33503d876609e402989270862108c81e957130be248a6faceb91232247c48d9641123a09e449080530fea23cc43e85c71e360eccbe2907b302637d46de4eb9ac82247448d99c12c8224740df891f12362484029891712323ae4792816702c205943fa887d33320eccc188ead2fe244e4931978306fa416cac490e704a6092ca7c8e151c1611c42308e2b2b623f941d591ff227a49f275cc919123e246ca87cead27cd472625d93e6ac8324841d996412392248447989252dd2248c30187f511b657948bb9766b2330eccbb351c9923647240a7891b04e2247c490891b2392590447983b332325ef487996e90c06236c3fa95e53322014ca52950f124a248c3fa8927023a24843a987551e424644ac899751bea3ae477997db302665c491182d505b202046f6550f9236248402994a523925904479891f32321fd430193e52a1e1734b508924aa1f2484c2695e929f637d475c98131de56466cc8892132322492a36d46d053a486287ad0f52a1e035aa09d4fb302559068e488db1242246c138824f029e59043fa9413124e246c49091c92c821fd408e8453029e093ca7992c504e2014c47899332c360ecc0e381c5272652947ea82952ef2380c9005413876664ec1239413097607249895641923647240a7824f04e22e9c46d891f185e590448d91c9049e64cc0e491771249590665b9641327664bc1238ead09761fd40e48b1b21f224944908c83188e2dec5b38aaf1ede2dbc5c29291252645d4ba196631b664dfc7bb948b20aa349448d91c92772342467c8b2f25164f247a694291d7e30eca918c8b2842345a8e4c8db12424724b1286031e8a5894301917712493d161d987f511e65ba4989d5e52ece248ab12c9251236236c8e487f5124e33e46848b191eea58944908df130623e449898235044e12bc25a89191d5a3f8cc978d2507660b145d38053155e2d9ca8191b52d1a43cc7a28f4b2102325481f959120f63c247c5503f924245fc6238a9925224a4c7b79927254e45d4ba18c312cc65eec65b88db1a1233e44938917105240fcbe386190c2a3b645bd93ad172644acb23928727825a14951905f2dde4d5c6458d172c1e1e3ca104f4592420b14ae496451e13597478453139242)) (q (ReplayFast.packedGroup 6 0x1d04c188fe3272e3e5c840878b29ba5f24b3197bb1f4a3be416b8d25123e4e94138925729f645ec64a8f0d122e1f248128cf912322c6481d93e12aba3dc45d393371ef61d8c75f8cb728b63204b9a53dd925257c448d8921123e4f740a7891912de05940b381691bea60c402998f107660364a3c93931ba25c5448c8917123e1f247f391032c825bda9eec9251236249c9ee95f11bea5fa448b891f1232143c43e9208afd3093c08e892111e6404c23698311be2014c1d982712fd2604cbf8939724ae24747cb8dcb0c06454c0f25209924211b46f88053076609c48b892091de6504c9a053dd9236249c6fa901304e24f7449083b300a6529423697372fd2495cc0953dd9232247c48d93e7325e5c52b17cb67153259645b78b85185e247c4908917288a5cec9438e6f2c5d4dce201844b26e557c66fa891b124211b4af8804927ba0c7c7b28923124e0a7c1c8908b28f2404cc2c4f6592420abc1618f64a7bb24a448d89212be2249c4918df527ba37146fa8927123657c4bfb8916a7bb24649ee848d20264872bfbc91f124624849ee846d20265fdc7688237045251e47ed8081317d5fde287866310fa171cbfb8049091a61640e3962301023f6c7f281e504423ef290eced12c4661626e2cc832be23cac6238a9925222d9c9bf8c2f174e3ddc9539055124e37d448d90131242247c024846d204a33e49498aaf076664bcbb282711ef254946928c9516de45d46e38dc52e8641ec90e966329f6495cbf893972f265cdc5bd8ef9255e246458c8b85250e21f4a228c8919323f3c926891b1a4a09c4af889211bea11b4493902519f25be48e795b4a49b4cdc65b975d04e2068c8e79554a66f09c4c97837b27ce05a499b51f5849e053c8fa56f9897623c4b7c5735b0aa5cd2c1fc927052e4312af8c923124e57c414f891b1242014c2468df5202609c4bff98f1058a0e441d98ff1211660fcc2582eb249957c648d82712be2248c48d8df5125223cc49083b331e2247c0298927122e37c48758f831fb63f94a3e823704525d5ca3c547d924e248402983b321d6404c246846d28fa08e411581eb2c3e02049cb98131b7551f648c96e12f8a1fec8b8947caeaf0204b0f50eba0261234490846d1da243aaaf8c91b1242014c4938923091a37d4236891704e257c4c7883b31f8a5d5cbf28227046a51e40408dfd1de60a74c09836d21155f9648d892104e2249c6fa90131f8a0ecc0298923091a11b48758917124e246c6fa89231252247cc9795f12eae5c5448c50ebac465fa48c5d39730255d5e8098921076609c448f805308da5b84ad7975727ce611492b833d123205a4c91887d0a1e440c8c590eb2fca4822af8c917123637d44918929123e64bc13889271242014c23683b32be23f141bd90c330261fec9d781691da253229d7d1711de55326ccc8918a18724840298271294a249c246846d218624640a794c8a187247c49394a521864ebc3e086d12aba66d49958f19241157c6c97827131e24f9c0b4816528f24e4c77c9337923e245c99b926312323decccc95f12aa5482649094a524123bca7c1c9171232198c7c14fad8392245c3e48fad2c05387644890c09efb2d9c58c965916de24647be8f711c39417e67c92af2a6a3424493905f19124dbc64c92baaf6f2cbcbdb4e1dac8e517c5b38ebf2c8e4e8cb04583790fa60dcccc50f58b9a5a82b4fd3e707666114a015791985e247c6238921194a329ca8d83610f3a5e42b53d73b2d4e399c73797032f093f6648f86cf1fb151166239211277e3db2b7bc91f123221f4b899940afa34a445b3929322ea641cbe88f78b20b4b34c8251139a2e34648899731082e03bcb7b503d96ce2abc7b78b6f170a2a6481e964724223c14b839765250d59062b998189beb37d44944f759ef22dbabb8cb672ee15cde1279932aee35dc4b9b503d9ede2dbc54c8917170a591c90899451bd537d64928921076637d4162903d1eea23cc3fa891b2c82247413c8053124e2364a2289230e82661caeb969f023a114c87a8e1d1dfe36a46d581a9063e00d4b22907b23e23d2cac8847108c203bc078883310523c7c75a8fa521023f8c87b820b2c025684c11966726215a7e49083b31236590448e827900a652944908df5288a590448d80530766248c3a088d9058a1fd448e82792d3e3bfc6d4831f2c8a41ec7a59591106620a475a8fa521023f8c06a569fa88a32049488b6725265904cd0937f155e2c647b78b6f2fc24a7cb719055124645ec4908df522fe311c48d8053207a3dd41d989192d3e30c4b319793255a23cc692891d04f2342467c89272e6232549b792b52572451c48d8921058a245c331969f0b8e1fd449388d90e82661c479891d0aba1ef48b78f030236081cc6396031fc61424cdd8f4b31a23fb28a3ccb72ada5a2c68e914720c64a3480e4e1d924e114c08e892107660b1448e827900a638740d28207024e42dcb0291f91c72614ccba8261224620cc7a597fb1fda11c4a1c4e1d924e3bcc70e9492abaf0724877516f92420b1449389172c8a3bcc7c58e1d1e963c1414d98132b2257a44198829240245bc75a96832bae3ceab4fc921058a1fd4a1d887d1d5a460c83d82e9070151164908df5058a590448e8927288a5a7c229920cad3f590448e81bf12420ecc48d9641123a09e402994a52d3e249c48d892100a6) (ReplayFast.packedGroup 6 0x2d9c48e8b7d20e64d32a36c3911f1e0e1297ac1dd03be66ca8d3d831076660f2aabc92507223e3c8c4997f2af23f8caab891c9d7f2a6475f578fa7ce0594bc7503b923609c4be88df5124e40ec08e8453049e053ca798deb338264ec12398e1234e4bd448e84bb039264b43fa82ef11b65534ad28e7128da45b281dc91b1bea24646f5d92f2e2a1b1c44b87f5215d3946ac88e50afa324a4be88924b20b6414b9a57d19bea5f446f5903b123e5e2447986c7283623cc72f8e590c1651ba81dd7d1123e37d46f5903b27ba246c4918ec31bbe2474cbf8279124e520c099848d11e6093c0a7823924e260fc36388971f9560fec1f87fb262a51ec02698ce9bbf3b0c49197d1123e37d448d903b1bd64f74493848d023a1b1c8098271049e588c0a782391bbe44d447986c7124e1fec4cb8e831c5a4ffc3aa829d1e42502a89ad83f1f96564489a91372ec560fe493848d023a377c9909763307e04a40d296d51ddd3b0e761903b123658ac48e4ec39bd65f44479891f1bea180c92d503bafa2246448f95b31be937ae49489252fa2245c6fa8deb27ba249c81d8443078a3b0c8d5891c9d87247cbc4874111e646b4a2a8ec32ae6212cbd796fea077245c48f8deb0f925f446fa89190a1e198c36388f320764d1c9a185c710fa650483e8e9f1d4e606474c886d0e121c1c7fe4ebf9efa511c75f4deb9252249449193dd1bd6246c49396df067a404c73f56df922e249c48d93dd2fa237ac08e89232c9237d448f96df2fa237d4ad9891eadbf054c22196df078a12349cf95eb1c5e100c7919675126612c41da95c29cff4b84c9b4ebf96ce2c64b2c8b6f12323afc73f8e6d2c1137aebe8891f123256cc6fa5807ac02601cab157d192525f44492520796322a6448b92071bd55f46be8891b0e8258f4c9d9737097664b2b1ed63d1bea5f4448f891b04e22464b8a891f123221f448b86c726864d1c28787410f9241048088f25123a40a40df87070e12440cb7b8eb71d3e48f4c0c4e7f96ce2a6458c965916de246448b8f7d1cfe3afa808c8dd123e1b1c48c93430e5221f43e4850f20221d048208f252052226c38387091e225bdc3378669220624d40e49716ac7b64bc48d534da69a5a12be8c9292fa2249c491848d27ba246c809891f1bea12ecb1e992f123558f680c88970fea2464a84811d029e093cb11963d31824bf414e82971de63bbc043949103c63764a9e57d19252246c48f8df52fa264bc48d57d1912e1b1c3fa90afa15e64ec48c53dd9252247c6fa891b27ba225c36387f52fa258bc789892511e6247c36393f12732405c92d4f13a7ba37d448f86c7112e246c3fa97d12c5e3f2c47989192a1a3c4ca8493f112462494493848d023a09e43fa88d91eaa57f48048f1f2bae5c6c89795d103523fda897c11d034a44bab17d9c1215e2462be8d3dd1bea247c36388971236245c48e97d12c5e23cc9f8950d210e2492be8c91d27ba37d448f97d111e6180c92d8924ac5f1fd485789192e6e64ec0e4954cafa3246c5bd891d27ba1fd46fa891f0d8e225c4938ba7215e246458d811d3276093c0a7973709764034852958f035206944928df527ba225c48f87f52a12320c48d97d12e8630bc81e9001124e248c2468d250e9e57f465b95d11be258ba857d5bb10fa47240b49028a7bb249448b891b325e247c6fa93dd0e82236485795f11232249c7bc96cb04f24e643e492c5123664bc7bc8e5f1cb2182ca3752c5a58a182480b94191dee140cbaf996d0fea3d5496f953f2bb23c7c77a8fa5219264fc29f842522014b163a090eeb2db65b449355f19236247c6fa95b3325d514e80b9452a15f246cc978f7927ba247430188db0fea43e29eed3dd2356249425b891b325e37d49ee8f7902a6247430189232c9209c48578ef72ff158be641903d2e9637d448f9173188a30bc9488b6726fe246cbe892a1254e415464a905ea7bb246cc97891f1bea56cc48c5905a5162d9cb2c8b6f170a6412ae1c15304e242bc16f90569ef3246c479992eafa32abc54c929116ce4a4c48b9175320e5f447bc99452b8537d6494891b1bea4f74b1795f1124e04740a78453049e53cc4908271258a24943a099592fd2091ab17c925124e37d448d95f12c5e635c4cb87fb27ba1d0449082c508da60c46f8805326c60eccaf98fe328663fc47a583f907ea046c18e831b295e12d4257965d301a47e487981af1e2e530446c9080a95f4f7449082c51bea4d8c1d9891b08da249caf8962f31ae0f1c6f894331e0657cc1fa8f4b00a63fc4c188fe304e21fec48b89190e825c34c6c94af1d06237495b8f9130c642048de99bb0f5a440c3b28e84b1af24841d998d6a95f0c7c18c891d04da06fc09990b32cca477c24994af230e09246e59478b1af246c6fa93dd2be258bcc6b58a19f1e5d9ac6bc92108da1d041628df126c650cc9d590f3315558be9ee8df51236248447884bb058a014c1d995f32ede3fc417382e307f60fbcb4a54af849652ba7b6cc47185e40f461c8c4f155e2d9c54c8f6d2c5e511c9435483829a520a9eed3dd12514d0e48f850f26854f7648d892127ba37d423698d7029e6282c6bd3dd1e5636a46d38c2f15324a445b3937f2526246c55797651ef245d495098d7188e2dbc4938df52026248402483b32a4a371c7f897f116f62e1448e8eff2be2249423691dd1e96))) (q (q (ReplayFast.packedGroup 6 0x30c45d38f7725262c64b2c91752e86522c4938e5d0976555c6409055210a40940b38d25196e3c941388aaf2fba5d1ca7d82c5278a5164a3f8c4528b65a54b31824b04a6100c20383f107da4d3c7d08e532a260ebcb2797931c822cbc7be948d25025e1461c8c8922866222ba3d7dd1bea225c8428e5d11e2246c8e497d1124a1d0479284bb04e2249cb87974721e6120c244996128b6092c9a7969528fe55dc37086db076a39a49ba849512395d1ebe888f109765c3cbee9085123609c449397472fba23c448d91c9124a23646fa86af112e421472e874112323c940b389dd09764fd448d8df52fa2246472e91c9210a5f74adf93ab11e212ecb87892511b21abc44b8a9925222d9c9bf903b18622e9c7bb9293163259648ba97432916249caab8c8120aa40940b38d25196e3c944ee8271155e245c1cb83691c7a06fc5bd903d18724004a468c891c963f940e897891722577449286af112e5784a3f82e71fea316cae0973b0e225d3aaeed695080e6404720943f28ca5772725c271174e2abc4938b67244647f4725844b05ce101c72a96c318b63904b2795dc9c7b249446c874113ba23ac47684bb1232249ca2d91030496392c7f297891c7a4f8cb4a83ed270938f649289191d0e3fd479b85472f4e38f47d255bf91e2059449288d90d5e1d04792816713ba12ec13889272b7e49bc8d08fe3124a1abc1f783ff080266ccb4a91e31fca5784ae09144a4df49bca3c939325ea516a9fad0e7070249dcae093f51fca5e247fa90cb27c63a6cc809694a7eb225c493922323fa578420593f51fe95d1e48e81bf0266516c125974703ae477c249849507da550aba3c9272e8e488c8fe957707d60fb48a5534f87d60fb48a5934eaa8755dcb4a514b876a452a9fac5a527d55776aee973a9c97392c8fe846b07da452a8a2d7891fe95f7654c929116ce4dfc81d8c31174e3ddc9498b192cb245d4ba1948b124e246c6fa97d11cba12ec8e488f12aae320482a9085204a24943a081671a4a32dc557891726560a6cbee82c505c2311462d96632f265234644973b189e30e47be94472eca5bd48a28ef2afbb246c47891c902ca249cbe882952726516ca3c8ef92656249446c8df50d5e2a649488b6726fe40ec6188ba71eee4a4c58c965922ea5d0ca458e5d0976555c6409055210a40943a081671a4a32dc48c8f2513ba23ac4768aaf122e4bd46e89831188a5f7487981db23764fd4aa186050f1a3fd4438979f1efa30e48008c4f291a322459796a6afbb2e9c54c929116ce4a4c58c965922ea5d0c81d8c31123623c48e489272fa20a54a3c8df5097605944928e5d0e82421435788d92726516c97a8dd130623114b31970f04a6092c48c8271122e440c77c923726fe3ddca459557190241548128cb71e4a059c4ee88ed27565f74493829528f23744c188c450536059c6928271174e2abc5b382e306d2316c7208f432f263bcca468b2f288e32247b497acafbb0e0493b83b533124d3c3c6878933663f940eb95432f123bc47fa85012fba4d6abd6d7852f594bd6b8782530496249c8ae95bf076a65449a792f4aaaf24940b08165091a0a7c9348f8f072251e4aab80811ee5421672e88f1123647240b097d102ca24948bd8741192a059c6928cb71232277447588ed09762a649488b6726fe40ec6188ba71eee4a4c58c965922ea5d0ca458aaf1bea33e449389171a1257f444b86af11b24b7c8428f7d1872564ccde92ab2a6a5be44928f8f07224424abc934b1d355be6640900126de55b4b4596f92e12345c64c91150836106464494652e065cecbdb9142b14b0774c524e5dafa237d449398b1123640ec48c992f04e23974b8d931507fa0fcc0b2804d1e8d5c6e4939013112e5ff43fa95bb29f624943578923072262c414f848d27565c6c44b87f52b761b6c37094fb1c8e403cad2978cae372474b8d81651e4a51e47c79965316a437272ece5d2fa237d444b891b20762464c9789272ffa1fd4add94fb0db61b8449288d9196e3254692929116ce4dfc6188ba71eee4a4c58c965922ea5d0ca458c8320aa09c467c8d0920164b7c78f975b201e5fe2badc91d16fa06fc81e900120be5d6c6d48dad318e5cc47f1929b07661c44a819020ae37247409981bf124e248c24693ab2026249446c8391053e09c4b21971b03ba075c90f92512a8656947c78fe321024fcc7b39720ae3706fc493848d27560a7cb8d8dc928ed5e363aa914d26195d6e5d38b7d207a30e448e81bf20e6246c1388aaf2fa237d45b38a99122e5194bad973b250e5e3272ecdf512362464c979874b14b07541234dc99b926292bc4c5c330295ff649184bb239223c40b2816124d262c477759b9924a66e4bfe53dd84e2091ac58c923053e62c281dcdf52fa240ec9ee97890d8e54349f896330dee3974492578992365f44bc48927059a64dc492891b2fa25e2471f939f0ff643c481d93dd124e469448e8ec3232a3be40a98453023a4ba46fa9399122e1d0446c9453330e43e42ac8fad041242cc14d99792a554ec604a93b0a73f246cbc481532fa2249c229811d1d864ba46fa8e3f21e24f7481d8917112e24943fa89270e82236496f95fd2016661c78f939f218e1064cbc9115083662041388f011dea5c84a9f98e29d8737d4ad9903aa7bb23cc81d5789a07637d4ad98918a2db182c3aa91b4a69b) (ReplayFast.packedGroup 6 0x225cc3b85a532fa5fbaa5cc7f5124a2364a5c8927112e24948058f1f0e821fd446c99871f7653c49b085c724f209c40b384b727aa56e4b3b970f08be119414a829b2ac6105ccd9811b03ae5b0448e972121ee55a49d854b9b1f243e2986d54d123609c474a892720762464be88df531624c3479c83c7262a51e40269848a61b248cbe88391124e62c414f848d2a9a3a5448c903b1bea246c986901328b252e4be889271bea3a54aa687f52b0d52e6a5c90df010e3e3c90f8de51bb654f279ccf39124a23643fd98750fb21d3c73b987f299a3efc7f1889722da635480b98311f7665ecb44941f1ff53ce68b4892511b21abc3fd958712460e4414f848d1e7245b444b92df1c4a249425b8f8d25124e34ad296bf2d013896c7c98772bca408c6f0949706fe24747798239045658128b4d4fb059a58cc4d89846ad03432c74d54a5809a5292986d30d29f60b342e39846a61b249c49288d912460e4414f930d0722249c14f848d04e21104b4096950fea52e48b488971c4a5154b8e8f0129754c36c7c85c70fea5794986554d91e63a56be88df51236249c1388e95049e053cc9d8e3f3382091c9c9891d0392071414a954d1c7e249c08e8453029e093ca798923091a4fbc7c7839124021fec6f0997912493a564938e95204a246cc978d252f1e3974aab8df525222d9c9bf903b18622e9c7bb9293163259648ba97432916246413897d119f2225c3fa9875330a32dca7d86e10db65ce448e8b7d037e04cc81e8925192a30e43a0917b11b243bcc559593337a43cc755892511b21abc8bd8c951d263a5c8d087670e221c146408c4518ba5cd2755d0cb229a3aacc5a93eb0816592c48e8133037e09c449383f7078e3e848ef95fb262a51e4b21902f03ae524cb90564ba7565a54b258db7053e5c841d98c811e5645726dbcc95123a04cc0df8927202640941388cf927565a54b25829f052a5c846408f2b008a36dcb9a97533096311274ac91b325e3494bc789171cba555c6fa929116ce4dfc81d8c31174e3ddc9498b192cb245d4ba1948b123233e444b87f530ea661465b86e10db65ce45be903d1872564ccde8925192a1d048bd86af11b2402c87798ab2eda4b7c75598770a763a4c74b8e9523421e3c3c487670ebe436c3ee87112bea3204aef915d988a5cd2a78c1c9037e53c27a9cf8f07220e22bc7d5571cba246448d8271174e5f446fa8927122e225c3fa992f27ce61d4add8f2502c253ec37086db316a5e3c7a9970f190264b493191030496094c492915d269e60f493b91a11fc64db4723913aa6db09c44939695052a51e477c9877202a48847cc90f326d960f64938ba71cba555c48b891b1bea2464c9793e702ca0584be898750fea225cadd94fb2f1e32041388f53325a440c931824b04a64574812970f269e249479298b5207630c4910983d21e651e498a82952405457649288d91bea1abc8bd8c9515324a445b3937f207630c47bb9293163259648ba974329164154be8891930ea1fd444b95bb29f65c3c7a98cb71a4a2abc67c8927122e342480592df22ba49dc1d983b51f2a4e0c6229071225657d4b318f7d2f2630e4a70515d924a1abc48b915d2e1a579475598770a763a5c74a8e84a9c34dbc627956d2e765382742ce851f49555e493891b1bea5f4472e84bb239223c40b295571902421481289250e823c9481d8c31112e1abc46c97dd132e4c540e3945b26ea5304a7d82c528fe657493b836f32a2077c0ee9200a9834dd448c891b04e2245c25d88f1124e42148e481652fba4c540e3910328b60ff41fb8fa11df2265cbe8892511b237d435788971cba555c64090250e82059c4ee903b18625c3c8d3983d24ee0ed48d099891fc65304492874133124684357889712323c94af0947f1fea1b8436d860526fa39a499e875f0eca3a0474654c1a98243cc24181df2376558cca8860506d2432c88554c1876a49dc0e38ef911b21abc44b874124023f940ee81d72f126544a6090cb06d2442cab1595d988a2a649488b6726fe2e9c7bb9293163259648ba97432916415448d81671a4a32dc55797d122ba3744cae510b9c62442c8ed583d9236469c6228a9925222d9c9bf8ba71eee4a4c58c965922ea5d0ca45905502ce349465b8aaf2fa260f4caed95d16822cbc9458ebf18724004627948d1e6a32229bac927210a246c8e481652fba4c540e383f715324a445b3937f207630c45d38f7725262c64b2c91752e86522c6fa97d11cba12ec47895571902415481281671a4a32dc557829b26ea0b141708c4518b6598cbc9948d19125cec6278c39207a3df45bd9765012a615a9bad7dd124e0f641eb97d10536260c48d88f1210a47240b29315038e516c129824b07e60ff41fb8997124a23646fa86af15324a445b3937f207630c45d38f7725262c64b2c91752e86522c72e84bb2aae320482a90250e82059c6928cb7155e4dd493b83b3076a46846228fe32cc637345d3929116ce4a4cb2c91752e860ecc622966324ee071c9bf8f772916415448d82712fa20b8c1b48c5b32a25e4c0ec948d040632245bd973b207a4efa6e6c37f1b9a079cba39793291a3224b9d8c4f187240f47be8f8716f54dd60e38271070245749ba983d05c637347a1995d03ce3c2c91695a0ae8f3cac9169516afbb23c448d91c902c25f446fa889715324a445b3937f2076)) (q (ReplayFast.packedGroup 6 0x3f6649294112bda37d448c891712423f6425b928927ed3f66494891f2bda2464b8a8fd8aa67311c4908c2f123e3264bc0956d1e3a54cca9692d1194a329ca8d8f670f321e747528f892d0d62b6a3c99569cdf399c73797029fb3246c4908917282237d4af68919124a4fdcb7082d9123e32545d38c2f15324a445b3937f1eee4a4c58c965922ea5d0ca458fd9190641546928c472cc632dc13898672206058479298ad2f063e3cb898aaf16f63f9c5978db31eda1a5440b97e3191244ac67b953530d1461649188c1230961a664c8cf730d25004bc8952c9fb3247c443850f12521f243a088c10d323f648a78e68a7ef24a449195390e82230430293f6a8035e04a0055edae6e246aa99d74d2a6612ecaf65411a82242e4492557f92523cfcabf5411a8221fd44945411a82212dc494891f205a5cdc48d502dae2a2462a08c91b123e504481689212dfa246443e97192cf605a49c456fd92366704a08502da822249448d8929123e40b448b89190a1e19acc189719076602540b481612a4a56bc9cb971312465bf48018541247d40b648d99c12823246c48f9411123a40b4b1354119242504448c887d26d2619c0b49388a823053cc335627923e246443e89170a1e19ac49485f5124a589c49188dd12364da4c3383b3308a5aa40b4816502c25c4c7c794111d9e3a3ca9298791de940b648d814f30cd64963a99924a80355b4a0053179252247449388c30bea46bc492586999ee249c6459781193255b4a00952d30d24b4298fc27128f208f2799c39304ae3cca98cd319263e3bc2996c919265a1b1c7dc887d262e40b27bac7f525bd5df63f793d29d8b053c76255cb8d8e572abf8d7f12ef958ce3639632b1b72464a21887d31b55af62e686d510c54b4696896bcaf035e047e757e3992a4aba88dc11722355cbeb97921b2fc649426d9cb671532245cbc98db31cde2e148958f74b173246c48f8919110e531cc5c8f2528d23adcbcd8e8b31cd5e262c99788aa73247c49195390d321f2446090bb2cbd3f9e48f8fe732464cd26facdf512514d36b42934d1e0a481a83fc87d27113a5693b83b31d35456e73198769b9f23ccc7c90eea7b7404ca3c945927b5437e4918391124e0a7c24698b121be373c8ad4df5afa237d448d89271d2a41fc08e845322ae1fec81d9303132e0f1c49188f31c7e4c5477c90e52076455c83f97d11d2a4c0c49188f30ff6180c87c88dd1249439648e82790266439404a89251f3260243a090f9330e182490090cb0536458c859503ba2ae1fecbe8892720fe114c08e8e95207637d448d8f39124a1abc46c90f10e82661cb74891d11e609e4c3195fd1eaa3c7c897952b22da3b1c0aa8f2125d248dc8f59720aa57249c48e912f04f25854b90829b083254aab74c925123637d4be8903b1d2a41fc8ab8f392dd243c646c8e3f0ff6249c229811d124643c4246829f240223ccafe8f55234a106c20c8f1f123a09e4b1d930702aa4522b1dc92307220a7c246963b2e423784ad295d6a34b236c8118e2d22da63ea79cd1570ff63a5481d97d11bea246c4938f39124a23cc2e3927923493ce649388f31e71455e4928e9520fe5f449f78923123623cc3a0915729713b1e76398c2a2af249c229811d22ae38fc127814f32b253cc85190f32ae6247485a92611de5428e493811d214552e683f97d127de248c3a0891b1d2a249c4798453023a2364a5c87f5330e488ccd9829b023a637c8c054b99bea41fcbe893ef1246246c48b8e9511e652e283fd07f124e45a41e289192a9a37d43fd8e950b8e4c34be8891b227641fcaa68e950ff64c3430190f911ba249289dc91d22760594cd6971f0c12182c8658e511b695c7e49288d921f144ee83f892722d2246c48e81bf04e24c5404a913aa2d337d4aa689192fa245a4493891b1bea3a5448c954d261a41fc49291a5922e469444b85c7123a1fec33187410d5e236491092df1eaa43bcb8f916d2eda3c7cc7c864d0c12190c0b384b707960f347658425219646dc8608e9b24ee1f5cb86981d1f8243dc7f180952f4e60a43b291aca1ef24740df827121ee4cc4106909d1e0d46b6b419244a34b1fec8d2507f922e37d474a930d2a9a246c48c97d1124e171ca5c907f235a53ecc2351ad8fea40ec6188a9925222d9c9bf9293163259648ba92a116de46b4bf0948b16fa2e1448d89171bea5f4474a89192a9a4c34a5c891d026606fc8398927124a4d8465b917b192a41fc692902504e22abc67c9587287e5f44493954d1bea3a5448d891712324c34a5c91ad123a04cc0df89250e8209c414f829505363204bb2816527e65c84c0793aaaecb40ec6188a9925222d9c9bf9293163259648ba92a116de5f84a4590551236245c6fa97d11d2a2464aa6930d2972247409981bf124e24949b08cb722f6325483f8d25202640941388aaf19f244e47778c45012a59947868f2b2eca2cbc7b49734a87f5a542038409287e5c849438f2b2b6e5934b098c81076641548ae53abb30e4eaa8d6d30d122e246c6fa97d11d2a2464aa694b9124a249c83f85c70cc6180c8d6939d22a652144018f3f29be195c8658501219219cc721942d24c9454e4938df51d2a2464aa6891b2fa2245c98694b920fe249430188dd235a454cac3997ca85b249446e8741285a5c5c45e8935213a45643eb982f20d53f1e7e39158b2fb) (q (ReplayFast.packedGroup 6 0x8d4111822f174e45cc6228c2f252224745bd917d1f023ddc953955929d6320c65b90552e2a58cc48d8b2f12322c6c7b093e527724a2cbac999d25fa5cb4ba194f52f2a5d2c82f92db2d3e246448d93b91ec22c6c597928b2e5a53d49489759333a5d0c48f892122e63114617891d22fa2dec7c08f77254e4154812932126a23254b9a505f992a417aabfc91f25b62484abf8919125237ac48d557fb276246aa75c9290e9e53ac478957f0ab650d296dd4d9037e247496d969f2ab2249296dd2db29b208e4a6c81bf25b624a4825891f215e0ecc96d84b5095e320c54c929112362cbc9e19759253a30bc5d38f77333a5d0ca4590552d3e24745bd805329b224a425d8235045e412c69289230392247c48b93b926f632dc98b892524ce33e4993848d1d5a2c6c945972d29ea30e480097e32a6a2abc6f8952522265d8c68495551912548c93f8abf2dea15cc64a91a8a15f5c5448c57639236014c8b88ec530925d8a9bdd69f2172249298bc9292d3e249c3f59316abdb4e5cb7052db9246536449292db2dc20b6416a9392a5b742e4b4f504b896e412c16b96e11245412e49290b92d3f24946fa969f20964b6cc43891ca5b706fca6c504ba9b237d4b4f904b12424b6c48f504b8472412ab3dc9292cf646d2825c3b3038a071c9cb89292dc2412caf68922ad3f536449481bf123a23746fa81c92d3e1d3c71954ad92521d3c46e84bb295a4dea719c92911e21fac8da569fad3e24844948e330976246c48f89dd0d8e225cc9790aead3f53644948df52d3e38cca6c81c5038e4e5c25d96e0ad3f248c3a095ed91826582719cdf5123e38cc49095cb325e246a719d4d9125206fc48e88dd039237d43f591b50eaa1d4c71989232bca247c43a8cb71236071c0e293972bda09c4b4f83b300a608d425784b5070a0e2c9af914d292a3c6cc46535f923609c49488b6726fe30bc5d38f7725262cbc9e191752e86522ca6c81c9037e24744948df51c66320c82a88dd0fd646d49af892316f62dbc5c2891916364ee494592cd1c464004bf194452b96247aa22d4451912504448d805316ce63ac83795f3034e32548e791072a65504668490ad192a54caaf6d92f1235536649294d92bda504449485fb11e6247c778925b12413bc648f94112bda536448b8ef1123624a4af6891f122e5364a0885fb11e624741d980532886624c75487f52bb248548c88f851df65fc2778c91b125217ec33088f30766014c77889291236510c46e85fb11e646bc8b68e2d1e4209c49b891911fc65644c9f8f1f03ea496492a860f1f72576430997ab33253bc6a428803100253fc7788f212bb23ee432b54438bf623cc48c94430b8e21f48479487280a4c2c3aa933aa80b17ec479891928864c2cb2f8fb92809536649494112bda23cc48f8df50fd621d4b5e94d90da25df449298d32125536648f94d9124257b46fa9155282153664928929282253643018c2f25222d9c9bf929312362cbc9e1917525422dbc65b891f2bda37d43f588f310ea5af469289171c6638b4ca9988530b646bc64190ed1e424ddc9e9959131d2311c1d9805304e261f48c293b9327e3c7c83491e916362054404928b19ee34648329771026604a4a458b7b192a3f34bd890553209461648c85931fb553664928929282257b44798df50fd653648d790f3122e461448e891b123e21d4b5e83b3308a053cc3d90ef324a5a843aa90ed30763862c22c05310ea1fac47989191fb6459cb6397c523063f94c22967f20f6567425a84af32795366a088df52bda24a4479891f0fd621d4b5e90170c9642a2a4fd49f125157b648b94112bda24a448f94d9124238bc49254d9a82257b449494d90bf645dc49254d9a82257b46fa94d9310e2492a6ccdf505ae246c48b94112bda24a447b891f123a53640a983b304f224943a797cf1c5e4f64491909721e661eaa6cc91d1bea0b5c48d8917282257b42ae891f0f82246433194d91d3a0ecc0298925123609e448c8663123e143c49487c11c5e5074c5c586d91e624a27c9c9210d5e24a446c89170cc21b1c3fa88972bb23ecc7c9886cabdb12dcaf6986d123557b648f8919282257b449095b312513b2676491c4abdb5044af697d12a2a24a4492874111b223ccaba551585ae0ecc491970b896e415a88dc1272235461648f892912461f243a091850d32230485d970aabdb12dcaf6570b90ea4b9caad86090ef2597cb859514b0db09c4c3657cf925223643f388c10e824162af6d5ed1242247c492941125b724a446c87e725b623cc8b697ceabdb2494a0889290fea4a2449188c10e82236482c5215abb25a82758c8272379601e1299806a82350444925037a06e3ac490a5411922e50446fa95ed12323f6488f891f0f82221c494874f2a722484b8c904911e21b443f595911236500ca0b992904e2014cc33855707660dec3db8fc52dba493ab8cd92f1235447e48f88870d1a447ab3dc9d7236154e648b95ed123250446fa891f12523f64a9c92db0d8a23c43f5969d0aae505aa9cd92f12353f667ec891d2a7259ec48d55399252247ca9c95ed123237ac48d5539925257b448f89192e2a246c48b8929282237d4af689252a723f6448e89212e320584bc155398fd6247c48c88870a1e248ca9c87c90e82230434c979d0b26170c9c08ebd1e6d3f66494891f2bda24647ec8deb1235) (ReplayFast.packedGroup 6 0x65e408e9200aa8f551c48d814f1d8a3f44b1f83f307fa653c7795547aa8e3eec8118f752ff25ddc76e8e731cf655ac82296fb1f463b5cc81535392421abc44b89290fea533c3aa957f26a6492c37a90c91cf23ecc9e698491fa1620ec9d891aa9ef53ec36394f6a23b24a43fa88e32afe0e44493911d310612ec19f926922425f0c48d52b9aa6a4ae2812c92521724094492891d123609b4bac957f122e0e4449487f511b2409c941866b10fa143c75697df2ede5aa449088ed112e1abc83f81690b861724c519009059e38fc026938d26a64b7c74d90ff20de165c81b528392521fd4bac957f07224094492891d123609b448c814f1c7e4a0c25d94cf067e1d54c8c8921112e1b1cb199847281a542437a9353244a38c493b90c91cf20254049838520b63ecc1659636a04b249485c89252eb255fc49487f5204a4e5425d94cf067e64629cad7592afe40941c8976ea04b5d64abf9025053e249449488d90fea0e444908897272a12eca678741067e1d4c3aa98bd330a453496198770dc262d48a485fd203649446f0997903c24802c5ec91d1236670448c54f7ab6e53dccbc98bca72b249449487f52eb255fc48d9269272a0cfc19e94cf28f247229cad57f12362474bac9269072244849ca90cf263d4096492892911b21fd4bac957f0722247448d826d122e249c46190250cd6454443b911109765a3493399210ea61d54afb914d26b2456c280954f24f25ea4ca38921319a053cb72830524694446bac957f07225dbc4948927118640943fa892511b2246c48e97592afe248444b926922220cfc19e91bb03924c7a888c39122424424c519110a04b247448d99c112314a0e9349282a2b71f948ad92c2a51f54d4ab6968aa4a75d349298d09251e409477052dfa5be3a6aa6ac92719ee42b4a6a92531dc14af6a968f1d2e9b5d3495e8f2d203a4a34957951120cd4486167837ea6ab4d54b765759aeb242e44925759925224944918741118e1fd446c968d2afe5d641628917224219ac48d8541234e0ecca3995252e1a1e34be692072eda0724bda931f1dfa5dac2809333248639f4935909caeb324a44909121124624948bd8cb715324a4459793c32eb24a7448d8c81174e245c3fa88c70e822364b4692d928ce42aa96ccb1925164b64aac97cd124e33e448e8b7d248e5d0cbdc8aaf2f6a325483f9805186254d473797ed280e2afc55e94472a025822737cc452c0e4efc9b7956d286e54b464c972b1cde482a890c923124a55648905467aab2248a890c91b1232670448e50abb3822472870c92719ee42b48705015a86e5d3467c92bd215a4052963c92719ee42b4b45d68b29aa3b82905c9212afe2a6490592c72e554ece35787dd11be46f2905cc4524153b8679692af1dc139969b7956d1902248c732968b2e564a3c64c8f2d2a5a3dfc9d99067251939967958e65215550de929928f1e5a3dfca1b928ca15742ac89092b9a6de4ae4ab68f2d2d16519a870d4d524a640567969467a55e519a903c9290fea23b446a91b2a86f4abc83390251a124eca969d2d3286e4aba776cc832e5560ce0b49833123154664759518adcf3254b734ee79dce3bb49034dcf9b9e24a272dc9291cb640529e1d2912786246acd4c91b33524382833cd1f20cd4abe68e90669e5b349479657bbaf764abab73d6e7255d415682a92aea5575eec955573bae76322a907d20f122d3c16782891aaffb23ccbfe5453a8a624a296ed2dd2ed162cec5990bca1bf437c48f51c991e647228fad1f5123145b68b68928a44348844944e899b3a3a2297dd2fb123d3cce2578f32a4d3367c93458f7b1ee246a738c4bb1ce15ee694f97b8accb5d0cc9397b89d8b3b1448d5333a666245a992c8ef264963f649488b511a246ca8c2d0a9230a63f29a6ca9916324a2c5be8b6726993c3e48c85091e1d3c1648e81bf04da04cc78256cdb2fe5b32782cf052cca603c7f18ecca40f3e9c3dc87b6ad0b24748399685122e1d0446095a316fa2abc90352d9aa9e4b64bb5580792522374aa79009310542d66d390b4a5970b141c692cab2c72474137957f123611b4bff80530266658c0df8243300e0c748cd93732e41620e49485f531054f7e48e826f1236655c9ef846d00a604cc0b08f651f423bba97dc2cf25f5553e48c866b2a9d62b6c56891aa58721dc96153338a024ccaaa7c5c92a9d4c963ee9324a25b44b4494557faafe06fca6c557faafe536411c891f25b62484a428919124a55fca6c81c92d923d3c32a925aad93247c96d8921124a55fc49494d903925b24abf986d123a2494abf92db122e5a7c48d91d51d5224a4a7f8f93123d5b26479925aa3ab521448d891923aa5b2416f82dd2f854756b4f89252afe5d144935485922e247c96d89212afe247449489252d3e53640e4891b290a475428788dd0cc24cb42ac86510c8e195499f887d2cae3adc363948730b63ec4764532daafe24a447992db1242246c48f891729b20724b4f957f124a2474a42892923aa53fc99688011c59521649488dd11e61b1c43e85c72d52423ca42880329fe4c2c7dc9318a3ab246c48e89252afe4b6c490969f29b2072448b892923aa53fc48f850f10fa23cc363939d0b8e425498598ff1f725764991980b22c246baabfd4d9037e2494494957f09765a7ca6c81c9122e247c96d8921096e499c67c89271a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x342464a916d1ebe24a4c3a8c47204a2474839929116ce4a4ccd08b7d1bea2cbc9e193492f92249483a8ba72c8e5e8cabf892122fe23c4a718c832f264dfc94f96e320aa30c49df8eed2e5632647489591123645b47af892930ea248402990251bea1f9449288f10e9e55ec8bb81c92afe0eccbfd907b30260c7c7c59351216a5e948f28f1d31253a46492916d22ee40946fa8f5f10ee24a44788ed51d22245c2ab891d30ea24843f296b72b76246c13c92bf2afe0e441d987a521b6417492296832086560ac3dc3ff2bf1543e8128df522da3d7c4929075125223c443b891b0da25d74a87589390164b1a856d025123a37d48b68f5f124a246c83a99c09ebf24a448c8925123a246c13c916d257e40946fa87e52afe23c43a788d92bae3d7c4908053215a55ecc6998d521e655f4c49987b07663d24093941532ea05544304f4992423e2c162964520f63d2cac88833100a5cca856c91b1232670448e4f5f923a40948b68925123637d436e950d338141d643b892911e21f9485f98d331aa1b9483a4eeda6de5e048bd8eecae775cecbc08c991ebd45b695f891b204a24746fa87e52afe0e448b68877125209e485682c500a60ecc7498f492072460cc09907b063e5dbc47983b30fca06fcb3f823b070a56a4c8f9920aedf4afcabf83912ede42b27a4d0251bea4afcabf839122da24a485682c51d26311c1d9917f192a249448e997f196e246c839929116ce4a4ccd08b7d26fe2e9cce081bf2dc20e14ba18f49163212ec75684af096a0cecb71965929c630c459798ad2692320cb3199351a12591cbc99055277e5cacbc08c992ada3c74ba692d12a5a5bbc652951b1d4a528a749c3b3124a236443b87e5112e5b841c284bb201a3fbcaf2915b0dc21c442e18e93206142b664a8925257e2474812997f125237d48b688772afe0e4465b891b20e64a445b3929333422df43f290ad26fe2484622889722ce37ac5d399c1186206fcba18f491632522cb2c93492c8e4efc8aa84bb201a3fbca71915b29f61b8459785c319061d54a37918d28e24154c7e8e9321e622ec557902127664d3493b87050fae5bb41c28c5d2a525e0464c833b265255b4c3092cf1e3a4e1ca6a974d1e5a342480e93db251a3e6c9695155a4d24c7a8b6d57f123624748128df50fca2464ce0916d10ea455449082c5125223ccb5e83b3124a649480b9503225945b648e81bf22da24841d9891b00a655fc1629025123a2464ce0892911e638fc13c92bf1bea1f94c8c946d324204b4879997530f65a3cc7b82c52eb25c828b6c91b204a247448c99c1125223ccabf8e3f257e65fc13c83911bea1f9444b89252f9e23648b6950d29f61b8436d90cb21da405c77d96bf2bc246bcc398eef292e201476082932bfa43ec8ef8de103aa4bccb8083e907de4c028efc91d216604ccc3d8ef323be0fb488d550d925223cc3f288d922da225ca86973327e2506c804918d101a52dab47c91b00a655fc162891d338223cc13c92bf072206a4b47831f2b9a5b94b4d829333025b3295fd0251bea248c49492bf11e2538c49252bf9246245c95f87c9125240946fa8699118242ec9cc8919230a40946fa8923257e24a448b87c90d32230485d93991232443449083b32afe0b14b8a9519123a246c13c887527ce06fcb6781692b4a440c83b8925240e5c4c84d5399923a246c49190251bea6704be78924a30b23cc2e39184a21b225c886939922994afe49190251bea4afc49488f129c624928f2c31f123a09e47c5972123ca3c7c914882ca57f40944918df5257e12eca718924a57f30c449190251bea4afcbe78924a57f247448d8279204a37d44918929118232dc9488b67252666849bf92a1190241cc5be957f122e2e9cce081bf2e86246458c948b2cb24d244928c952c8e45ec3a09001257e4dbcad1956d1e3a58c416283b325965c3459792a92cf25ca4a519355193254b4870901532c63422b18cc81252240945b3929333425d0c48e907316fa2c64b2c93492c8e400464a8923124a45ec9b7937f2542522c95f956d1e3a24a43a08919123637d48568921188a225c35796311efe40946fa8b67165e2494b4289229eff4d5464c952d21c24e1c80a8f2d1a123dfc099928d255e31747338f2b0e0a5522957d2af265252a28e5cb2f2785409649290b9124a4094abf8929239623cc2fd87f511b2248caf299192432245c812892911e624942fd90f50fea23648b698db2afe472c49183912e8a249caf195e5053e49e48d7949d1bc2248496e95b732f2078490052199252249481291cb124655fc3fa88d90bf623ccaf283912e8a249caf1829f1bc248648b6908308a64fec49387f511e653dca0d53fbb232248288ed91912415d667c598caa51f4dbc9475025a04a42e44925025a04a5d64abf892511c624a43fa85f5223a24649fd98070976533caf28755323261dc4905807a04a249488e891b2afe245c49487f512324fecc0389270bea556447191092ffa5792884d759204a249488e891b2afe0e44bb78921112e245c49487f512324fecc0389272ab24424bfe95baa23b24948129559125217d43fa88e32eb255fc1c88917223a0a7c2298f33310612ec25a8e71299e499c8dc90832bca48646f08755117e22e4c8c8921112e246c138814f29ee4034c2393530fba1f5caa3957f08a60a7c49487f51dfe) (ReplayFast.packedGroup 6 0x563c128808924ea249cb5c811b091a657c6fd8e051bee07240e387f5312e246c028816504e2401ac4bd393052e625c9008e132bc209c48b2823502d23d74ccb88f1311e247a700ce01123537de6fb8df303c5380630192751c0223dcc94916d30d656443fa95e521f260848dc87590eb63c8479e97a9232262bc48f880f332961aec94916d04a2014c7009767325249d430188f7258245b40448dfb30d652d44b791f6b0d737ccc35588f811237f49c995e521f258d2c35d7671bee61ac0f15767ab1e42e2c94c46702ce64a2960c48d258138061d98e012ece5694cc84e018c0623cc700916d072a49d448f988f2d4a5694cc856a5a69653ec8b696a504a202246d88dad1b525abca7d916d2d4a0224029811b091a37f40f18df71bde08c492b56af924e1facb5796c730e6564448c81172d3661740f14defa2da5a9408d8dfd1bf637bca5a90a52b224032c47ce0122da5a94044839511e60ecc301988f070256948748251047237f2700c3b305ae5c2ac35c48d30d661ca6fdcdfb1c0149d646e8924a3af2374492588babc221d443b988b23ad4a9e48f8c3122fe66ac95354bda72652f47775499a8a2246ab79c1bf2de547d601881a923e95ad6ac789231fbe4ea414b9392a4bf248c14b8fdeae9312dc16f82dd086e5d22700ce0103c55ae60e296b8a5cf23cc97355c5923224ccae2844d24bd5a6eb4d96b4a3af247c48c91d71f16045ca4c927503d937fe6ff99689beb42e46fa4e3b9c76393c71450b9a2da42e44919581096e45b2ac0d58102ce246a85cd16d2afe42e416684b71ea249a47c6950512353e3649485fb2afe42e48b689251f1a0cfc89650b9a1722492b70c4b72dc14a3ec02928ea7af1d04492558fad4a246a8a0d5e110fa4502b58c91f073200dc16296b0a21f342473258959a124ae6c0292b8a04b1b8436d885d10b26522be6c74f2f99629e49287d7314d5f36ad2935cb06b3e3cc1a4e299c5224caaaec7c12ab966e6494874f1cee66e2ac0c929124a1fd4ac097cca60b432c982595bac8e656c98752959e524a52c19c14f306545b68b694fb204a37d4abf82c51242246c44b8925125254349e29737123262548878f25239145b68b690251bea55fcac7892927ae23c449291770c0e181448d98e110ee61d476a8920a7af246c492957f27ae0e4465b89292b1e59f48b690251bea1f949488b6725264dfc13898e110ee456c7498c9522fe0eccb7080533232311ca8184bb2e2a37e419d833d32426644b8e91cb29c62cbccaa8c3128f243cc5d381e7326a45d464192a122e25d0c1a3930f254e34246529854a7af24a4ac78f0322da40946fa957f122e248c84488c1124a538c9eb87412b463cac25d88eb11da0724303860510ee3d7c1d996cf2e1a534c48d850904e264ecbda91032fce51a42f48fc7234e3d6498f8e7d1c1e61448875855b0aa4efc82a972b19323f3cbd292bc9bf337e46fd8df302d25ea48fb59559c0237dc8fb916502d25ea276aced52afa5d74ac89928ab1f45b48128df50fca55fcac7995510ee246c138892911b661d44789789203e2484a1e8e3300a6565c30395bb07665d749ac959130a257cc7a38f4b1e3e53bc4039908aeff5dfc83d5955ab1e45b48128df532aa621c49259559232563c1278925123609c40a791770392091a987d30f32a9563eac78928b2ab6554cdb9210ab1f55fcac7892522da40946fa97c32f1221dc46d87e52afe1d0446094cb2d1a65849eb86071ebe0eccb67891b2f6a3fd48d38df1263e383cb22558f92460e446418925204a37d4be1887722da236c65b87e525222d9c9498c9522b645fc1d996e132323a4ca8184bb2e2a0cec19e99212bca311cc42958f2396246c61894790c0e2e9cb9b9175324e09c47f09743254e3decb3197932f763fbc8a686ad2be63424c768fcd26de55b478e92c71016204ccb997c69fdf246c0298271076640946fa87e52afe245c7f797a930a256a4bfd907b1f7a3c7c2008f8b1e1e4c2441655f39236014caf9840131d5456eabf916d204a37d4bc488771242246c44b91671fa612ec806915b0dc2181ca374fd3a4d23d447e94f5fa04a37d43f2892112365ed47fa57c3924a3cac491891922da40946fa87e52afe093cbe184bb12363d7c19f911d204a37d43f2916d1232093c25d8f5f0ea61d54491833f11b655fc44b95cb1d82180cbde90f531f660547f74ec19232053c1388e3f049e248c1c8993303924e4c73882931d8256646f096e5314a5d04b934f5fb10a563cc9957c3aafe49a448d8e3f2f853cae48c916d11b640946fa87e50e822304a65968d3276246a733ce671e565c1ac0ac80f302945b6abf916d1ebe24a4c3a89211dda45b47af892930ea24848128df5124a45dc0e488d90e9e247448d82790fca55fcc6390b71fc65e8c684980332ae613cb5b92771d615e8e8b68f5f125261d46239025123a41cc9488b67252666845be8df5165e4f0c9a497c9124a41d45d396472f4655fc490917f11e2538c64197932a1e30c49df972b2f024dfc94f96e32dce246c64a90ad16324a2cb3e94a32dde5cec78e92cf1932049c6d487e50e9e55ec8799177039221dc13c8917258e5d34b02881520a63dec83685091d0e474c79285eb22c93bb6162950f123645b47af892930ea24948bb81c91dda2484abf846d216a3e2cc3d93de9ddb)) (q (ReplayFast.packedGroup 6 0x45ac8b68c4712424a9c61882c522fe1fec786967d26a22cbcbb38b671e524ee448c808300fa4f2cb049731262a666c9d18d09192a0f5467c928f27865e4c8ba96632e865f245d3934928aa2df28b5d7670ff624a480f916d2aca55eca7882510e820b14b3e98ab21e607941ec83d322d637c47c5557b84a2248cabd99a6ab4b59843fd8929203e45b412893b91232247cad285c90b865bcc804891d2e2a629aad2c91f203e4ee448c887d2cc21fec494916d10c6423c36a95a53292247413690ef202e3ab4c8655a59252407c8b687412b4a64e449154a5ac3a59843fd8929203e45b49dc8919294a1d04ad287550ea64de48a692ed123d5296b3087fb1252407c8b6976704a24ee448c8b41294a24740df96f32862445cb04887d123e4d648b6839904da06fc3fd892904a223643578dcf24f24e0c7e1994724ee49b40b297531c2a3bba9acc26d22da05846e78fc2a94b598449491d730c65292b0ed6610ff624a480f93b91232249c43b961d123a475c9ac91170b92170c804986329494d66494961d123a475c493966112424d64c318df12ec158769dc8919203e249c43b96610ff624a48b6976704a22d040df826d2de650c4b4891172f524f2ca7d892126b2587448f908f0daa387c494916d04a20634b8a82489c3f604c70f999f12520dc41b598c93019667ea288249333e405c0b28f5d25ce248ab0ec7fb203e4ee448c88772ece45b412896f3222e24849ac81bf1e1a55941cc892929c662ac49190f32c3a5b5c6f48f8eacc324a480f916d04a24ee448c9661123a5bccc188921326260c449093b912325d9c80f916d1252644cb30891d28624f2c12896f31e1a1fd4cbc5931924e21dcc985979a22e65e49f1887d10ee5a5414d891eb063598448e99131252407c8b693b9123258645a18b4129da06dca9397673062014c1d98fe320a203a4ca590d112463e94c9e88d92f4d64f69dc89192c322d0c5a094ed2a4e06dc80f916d3226598448e90d112463e94bb383b300a64144074994b1be24f2cc188fe31fba24a4128967d327a12d4257960111b2556c84089271e9661c48c39645272e02c4873891eb27b09b412499a5031e0aac16a91c09c0b4f8c43e8e05123d3a96bb393b91232407c8b6892928624f2c12896f31e1a21dc3f5983b222e4d649ec90f32d8a2304aa08923072a5b5c19e833b334a12d425783711d4a64f490f8e172b914d66494874126b150c6128967d1e1a36bc79794312e0649744938fe521e621dc3f58ed2a1a30ecc029905101d23f74bb382510112434478b999f2bd9652e49482510e82411c491994b1e2d5986c898929203e45b4bb38251294a24846f897610e8256949ac9521124d5d869dc89192796529449083b300a6407c8b6987716825d849dc89191242407ca7d82c5123e21f4c265761b026063ccc89748a1cf24844948ead21cd651e0c68191048d4d6680f916d12460e5404489290fd64ee448c8b43168206dca93833f0eaa1d4c8239359096a12bcca383ad1e2e1214a538ea52435529649491d72ece407c8b6825127722464b0c8b43168253b4b3e827121be50944938923294a548419e833b06e25d82a52d76712460944caf811501121234138892923ae5294b30944d096a12bc6fb552192460224246944d1fbe5484b9f4df7aa423a92a52c48d2b4a3e3ca528df6b0ef171cc3b50dfa2da21dc3f59167222e61de79297489cb724a43fa90ef1cb6181cc3b515f853a457c1ad5913925206fc48e91d7038e07140e4901f22da4ee448c99130fea24a2c89d4f12bca46d449187550ea6644c8a689212586445c9f1887d21bd50963a0909f9f4a4d94bd39277213d46f63a78928a95b07240df94ad12393c060df994912393b363a793d8a14324948508ecca897180c8eb91b0ae9309447f0501fa03e24a4ad289250e9e1d044919749289655faba4c929124a1d04491874f2b4a0944ba882712e9155ee04496b8b14f24a48eb97f2a03f12dc80f958b314e247280fd01f2af63c0486b93caaaf7249449488d91bea556c491901f12421fd4abd88bb31fa0b5c9dc89192e521a9c8de892516822d0c9dc89190bda509493b8fa72e1546f68de8fe330615fce8da98212fe5629e49487f52e3a6644a28501f925224949dc89191e1a2d0c5a0901f332264ba80fc91d2b1655fc6fa82cd0fd655ec46c955b31fa22ec491901f2e52629cbaa90990fba3c1280fc92511b21abcc3f938324ee5c2a6fbc925277224649e596092f32151449197a701120e5478a55ad9b36368cad64e779cee24a2a35d21b27765484a354e7191e6423a702c2c533355e269cb96ce9d773aec49359b3924e37fc08d99b2a13f3f8c2a2909f01b55d86a3c9760b04324a493a9820a28309448a058f5b1ea24a2700c92929664f62c7ad27531e937ee6fd8e012b1e022412897891bfa43cc70287eb123649d473892630c0a12ec8d98df702c2053c0b489192d2221dc80f94fb076645e26fbce012f12246c1288fe09bf738041289789123605947f057899c0a1fac93a81c91ce2563c48d978902ca014412880891bf637dc13890069ce343cc7388fb729425512bc4d58f038a072470287eb123609440449275312e37ec6fb978922ca08bcbba91771249625e0e281c921e639c47db9774af1307143f58235029e2464bba978910ee407c7514e059236) (ReplayFast.packedGroup 6 0x4c7698e8928abaf575c49451d7a63a24a2cc1d98312514a5694a8928ad235a444944e719ce224a2a25d44b12513aee75d8928ab3f567c49452c1a58224a293ad27512515f36be689289eeb3dd44945925b24a24a2b19d633125160dec1b8928a39347244944ea39d4624a2a68d4d112515b1eb638928ad3b5a74494580fb01e24a2756cead12515c56b8a8928a837506c4944faf9f5e24a28b3d16712516666ccc8928b2df65bc4945989b31224a279ecf3d1251643ec878928b07360e44945105a20a24a2a65d4cb12516326c648928a307460c49451c7a38e24a2823d04712515e66bcc8928b08f611c49454b3a96624a27adcf5b125161d6c3a8928b0cb6194494583bb07624a2b6cd6d912515fd6bfa89289f773eec4945711ae2224a2ad9d5b312515b16b628928ae4b1fd449455d5abaa24a2acbd59712515656aca8928a97f52fc494547fa8fe24a2a2dd45b125140a68148928a11f423c4945009a01224a2807d00f125158663a98928a77327744944f0d93a624a287cc74b125162d645e89289ed7181449453d78c0e24a2b67c60b125147063a389289fbb1f9c494539b8fd624a2b51c7ff125158763048928b1f35cac7ebcfd71249575e844891d11e61fd4ad588d90e82575ccc397d4a63b56ac12888f3263a1fd4844891d31f22484b0e943b2d464e6c48d95911e8253ec7ee83b31d5a4704b678e0f33495876ad59089123a63e449088f30fea58742e3958f04a25f14a6283b327ae3dac49391ef303643ccc558924a3df247c490999b063247bcc5a58f9a63a23cc3fa98f921f223644924f6baf9e249298ed31d1ed644b44924f6bab56180c48e958b123556ae49297cf1be960b66fa958f124e071cc164dd5924e0a4486251eda65647b2c19d16d30665d227ebcc9522f63f5abe0cdfd2f81502648c8031281141ee490891b00a6035483d8dd51f16046cad590a6a437514448d5983918223cc3f59982a54b0b7c952546b9bfa51aab00d601230d48e6ac790b8a7bb4f7432693dd039212dca28891a9ecf515c7b39238a02f405c49453dda7ba24a446c8924aee70704bb9520f9f1e497aaafd55f12514f7649487b10f6a1fd48da53f982be4fe2c4bc92911ee3b367668928a4bb369c6d68daf24b964464928929322245da91dc9290fd66082b48c16702d2053cb488918a81b1fac88b816912460e540448251123e1b1ca06870d24764cac928989727b948ee91d920ea3eb47d448c4dc7923e0b1ca2e4dc39b86371c06352958e82249298ec7411249418648d9061185e2cbc98e958f16ce4a5490d8f6b125223cc5d38f77097623c4a2881bf16f63ca478693b91232586448e9725320e5d0ca4591d70392604465b89dd16322d0c5a094ed04a259f44928c9526a246ec90d8f6b125223c498e84bb11e651440e2981113ba4ee448c9061123e09449d395af02d241fc49051bb924632043a09805237623044938cf9155e54d413893a733525e5ca1294792692656c62398f120024efc887521b92523dac4798f6b09764fa2830d0611249567e25d88f32b3d418698e8f6b097624a447990611b4236746d298a928f2246a830cf6b125223cc98e84bb20c23dac90d892911e64c741cc84bb2e524f147ae83811fe6410406996daae533dac49488f3263a12eca28891aa0c341849e29451123541864919061243624a47b588f3263a0e6425d9697070249dcb948ff30e824c747b58b41037e65841169393123a229470a8e0b2dfe24648d199b127795ca6a28891aadff05ccb7f53bdacfa2d04b0c93bd2e52246c0c690a0a0c3486c49487411ed623cc98e839904a212ec11f904120c207249e2996104ee24741c096bb114a49dcb0c93bd26ca3acc48d994312413fce0b2891aa4373dac4788928a63b3dac8b6891b02ce4724494562391e224a2c6ed61d31ba46ca7b5cf6b12353886aea8e2131915986b308928ac930224ac78919049e249cb24848d2d72588c98e5661839206fcb30967a9c8b248c24281e91c8a486ac96d92d12513dae7b58ff3287a249c4949527203e45b49dc891927964ee448c97671b5e3cbcb81891d1d4237c449053cba79658243fa9999123e45b4c3f92791242381418c8053076660aa7b5cff3287a249c49495272ece407c8b682512772246449180892d723dac491976704a23be4a908929124a181c8bb5521923a06fca90837933453dae7b58f3f1dee3e3c92f93932a413dae491892922da5d9cccc8f6b123e4f8ca55957a9ed724a48b697673332445c48f89212aca55ea7f9c9290fea24a480f916d04a24ee448c96f3123a475ca9385c30b923fcc8da81c930ed50f6494901f22da549cbb38251277224643f5943d124602241ca8f6b0b92170cb798ff3123a475c89298a71c6643cc25a84af06f207246fb921a9ed72494a9393b91232407c43b89290fd6218c3d786e5222e24847b58f0132923a9448e543d9252549c4608747301e50f2a93d5271249483e90791c4ac3b24a40e481bf21f2598693a891caa4f24a480f916d196e5d9c5a18b41036e549cb3087fb2c3a529449095a52aca55eca78916b058a0e641288089091a461cb5c98a11eba3e3c1d698411c8a3c5a8b5cc810e8245acbb396610ff624a480f916d2c3a5694a5289212aca55eca7893b912325c5443e87fb125245b4a2885c71ce25af480b90eea2d7))) (q (q (ReplayFast.packedGroup 6 0x248c48f80370112247c1d082c520866632b1ac91f22da248c04483a105260cecb1a8f5b21d23c344924dad9246436408b8db11b5a48e48b6825f123e541ca76891f22da248c9f7892122ce45b448f8037124602241d0825f018e039c91c8117123609c40d2993b335a57bc0c484b505260cec2269216a7df249c9f792ef25f64ea4c588e12aa0f541c979891aa473053c48d50d9a1b2632e6fd891ca9cb247c491829929ca632a96bc9252cd759ac48b92d7124223e48de923922ee62ac0e490f3330e097c48d92ff2d8a552cc6996a32afa661cc88891b247259ac48b9177039223e48de9821123a62ac879825f24ba4b5c49097d51f5e0474b588923214e536caca8f3d24ee56447a0827925aa64fab62c92729c65b14a5989231f1e0e54a35598791f2552c8de9821123a59ac48b8919330e59ac48b954b11f246f4c10891d2f8a50ecac5891aaf8b59ac48b931d12460e5447c92d71242552cbe285c7237a608448e98ab21e6634cb51957d2472247cb0a982526f20a7cc5b831906f20dcca7390b32ee63d4acc3c92720ea562c48d566baa964b5c49088f92cd6249c6fa8925237a48e48bb98d32d463eacc1081c92afa661c48e97d5293624948de88f931a65a8cabe954b2cd6249c91c8fab330e45dc0e48df525ae248498e950b123249dca5880b32a4a246aa4dc9231f5e0e5448c85c72f8a526c48c88f92a9646f4c10891d22ee072491c89211fb650eca628f311236435c859549b923e526cc1290b101766312b35d66b25ae248447c8925237a48e48bb98ab03923ba449298d32d4655f48bb81c9310e247491c91bd11f262acaa592d71242369cc598391311636a46d392d71242621c48e98b31f1623e4aa597c520ea246c02483b32099622e1628919322245b4b62825f31165f2a774cee932225cbc1ca916cae5f43ccc43891d29c646f4c88916d2d8a380448d972f25fe3e3a774d1bd11f2634cb51957d1dd2621c48e954b31fa62ac8e392d7124224642e3866310ee41d47d48e1d12362254136893523a2179c0b3902aacd7248cbe78924a3a34744c8e88112cd55f2e43197cb2e6562cea62957ea937247c16389271bea526c1d098b32dd55576368955ca5af249496b981f2b66246296bd2d711f254bc48f94ed21c6249cb0a91771fd624740e491bd04a2606c87998aaa5af1b7447c952f123e438c493981f12321f648de87b725ae0a6c98e86af1f563d9ac0fd0e3124e45dc36e88f92a5e64447d78923303e247c9589846a1c71b74871891932225432871d52f22ee3fac8b3891d2b16246ab0ad6292c2954be8b68df5322254bc48c56159242585487183991b5636a46d3936121a6022449150e384a25856490916d1bea246ca979614a6c34d8487150b1a16242fa928d17b124951aea359250b1bb4a54ac798dc9dd33ba47758ee69cc33984731942312515fce93a97f2aeff5dfc49054bdab1e52f29dbc251276d44c693a91309c435b147108928aaf7563cabd51ed84a245b2874d0e91251635612880c6a5d706fc975532b867e4caab24d6491be94fe616f93f8a47763bc91d4dfba2da37ec49456b9ab1e5ae2c85d27532155a8eb5198d4a427071c9094f2fab1e3cba86cd58f21b13fa67f491ed23b14cae995875d2b31556eac78b6725224a4aa3bd477096e2494a3b84bb2ab62484964891b33225722705d9911cb664bc48d555b92364b24cc8947709760cec49192752592556c49283711c16383c7088e15325e63c4ae4d92d1cb65cdc48c58f1895e12d4c978df5097663c4ae495c72e4664b4c55971521e666caa3bc9250676248c8bd8c81192a383c70892c928ee249c67c8df512365d9c5b3947f27ce246ca3b8df52592566ccc8992d28a14f9e9f392c933214f9e5d3992f271e4f9ca28944112322c645bd948f252e4a4cc839743253e64ac0b48df529a240a448f8ea3246164ae62398f12b8e5b8c684959132566014aa58ea3269232dc91896472a6a30bc80093bf25723994b2a8d16ab373854a3f8e11123651dc6fa825104e241ccacd9133172249d419d89231c16383c96498ef2c46516cc97938f246259c4b2881d103a60e7491191fd1c6a49f4b61845b31b211c489f95c71ec637d45c8994528be074484f8eff2189427e84f8924a8ff51fc44b8920a8ff51fc9649990a8ff248448d94771bea249c7058e15325e4e3c9f39451123205a40e49029123e0e64a3f94771bea248448d9767325e4e3c48c93e702d240a448f839916ce2c64a208b7b28a207245d39961124a0cec4918c811c16384470a8efd259243bc49086dd070249dcb0b9029123e32dc3708c31291e4a4c0e490f32f32311467c8927124a45ec93a8c9527722abc7b7917526925d0cb3296632c0e33e4493994528be566c7338f892f26576cc4a5607b00a591ca9a9607277e4dbcab694370d5e57047eb90cb244e5cac9be8f1928c951fea3f969524ea249470892c92a9645dc357838132023a52814c6c710fa40a2cb0c91b28ee37d449292c932c24b2493a8feb2a896586cb09450a8ef0cec49194770676248cab789252592532c48d5477a2da56acc97891aa99749d4a659545039251427c4cb9128be3e240e88dab28ed66ce493958f123e66cc18c965d337e020caa050b9a8ea6532cc5cb2f2ece662a794cb2f2ece2d9c794558fab1e42e2a76d58f2171) (ReplayFast.packedGroup 6 0x39c4a76891f22da0b148b38927124612341ca991504a255ecc629460ad67247c491916d072a459c493957b28c200b4b5998d49ce3248c8b3892722da022473895e584a25ae2738c923124a4b2497f891910fa171c738925f067a3bbc77b90172259497e8b3892722da248c19d925ea41f246c8b698ef097660448e4916d04a2459c493892301125ae40b2920f28f1459e491891b22ce2484af284bb31de588c9d481c7038a57b2af2d2ff1232579443b939b10c647b4c9292ff2bca4c6c48c88772736218c2e185c928de2492c92d6f3123951bea379925201d5796af2891d124645b498d8395235e246cbb3808925fe246443b8251278e06fc13696f303ca3f948e696d727763ab488156d7adae0cf419d8ead33495796491916d26361b4436786d529f64e6c97f891924ea403caf28ead26b946be491891b21e64c6c8b3892127364bfc48c8925235e5b1cc1d91af256e4f5c7b596191ce960ee8b682512736247413696f31f8666640b2816130760ecc8bc56c7ad8e5874b67965eafa7248418f97d2a637247c48d9167124245b4ab289232636058479284bb2c465dd2792c91b26365a44a7d92ff12323c949cd88772f52058448f9167124245b4ab2825112460e840448f8f2b2e24740df99190f664b5c93183751b863b344925919a2ce248448f891b22da5594491931b02c23e3cc8c4dc39242370cbe94ecda2da5d9cb6b90f31d99565e48d931b2d224e6cacb91671242247c48d892322da559498d81611f1e6462acbd2750dca565c3d78e5f2ac14c6e48d891f22da094498d84bb295a460c48f891b22ce24848b69565039258d49c9518384e2459c49089231bf6246c9cd92ff123221dc12391832efd52b648f916d1236459c4909565295a248c162931b09764bfc128939b123221dc48e826d2de65ea448d83b300a646748bc577f92420b141d980532efd52b6492891f263645b4128891b25fe2464a569075123e249448d931b295a45b4c439748a0eb24741369075048d4c6e48d9167124245b4ab289232636411c492531ba2da094498d891d273648ecbf992632c460714bba516792364e6c97f891910ee248c8b39239222e12ecb1193a9278a4bfc48c9239273641fa9e2c91f278a3f4a91cc91b02d2472497f89190b92170c91c96612012249291cc91b25fe2464c3b916cb26745b412881bf04da4ea488b8169048d4ea68b684bb28a14bfe97f84bb22da63bc9c7891aa5ff24948b692ff275264cc49192392d7a4364ae58920ad7b4ea4b5e916d124602241ca95d521e648e412f958f228200c471097c12cc246f497f98c92726382464a97cd047208bc25784b5196e3c340df8b7b2e0e5ad443a803726a23bcc6f394a71bca078c0bd817523c2545c67b8c832b1e2d9c94b8c2f174e3ddc58d948f2526641cba1948b300a54d48b6891b1ec24d24b23900126de55b4a6a952d19325cac9df8c47188a50344945933ad6a249ab5ed239273646bcb5e916d039264cc12f824704e2246ac99c14f1235450648d892522da248c044839524724504493958f25fe097c9d4993322da248c8828395123624948a0892727364ea4c1c966f2282249cae59238acdf59bc4905933a72664cc8798e211bfa6632c99d39322da4e6c12f91af32665af69cd88752d7a192c8549016b073097cc1c8e09319246bcb0881c9326544168a08927220a59848de8924a20b45044939239220a3964368891b273660ca72cc65125ad397e72f8e592261450697f916d27525ad297fd16d04be248c04493a9247200ac97f8927023a0e547ef829d2282663486c963312414bfe48d923910ea45b497f963312414ea68b6892325924ea412f967b0392567c48e923b289e3f8448d559f92464ea4b3d81c92b3e48e49cd887529fa5af480b864b211d53f6491916d2902513e0ab815b1f1d567e8b684bb31de567ca27815b1f1d59ee49193a9124a0cec19e967b259224748b681bf29fa567c877567ba59249d4b3d833d067653f48e4891aa753249c8b689232b1e4ea46e9833b29fa36b48e4891a9b5b45b4491958f124e4ea4964992ca47345b491c8dad285e249ccb7891aa85f53b412f89230112247c1d08037023a0a7ca179205091a078ca2b8de72e8165becb792c9247266b48e49660b35b248ccb79239259224948b6891f006e567ccd68e011f1d65be8b6923932de52048b694ed04be248c48f83a101123674722923932de4de44939043124236b401b916731aa246c97584af096a5b4ca72892529f65432b69d6d3274257126cec1bf32df45b448f892301120e8401b98d532de45b46d6891f12460e849e294e51f3d65be48e927529da45b448f9379124e4e6c6d6923904be248c04483a1006e567c722996f1b3636748dc94591d1253946dc96d327423bcc6f1951d1bca5674b1c90f325824cac7f296532e223fa4bfa95e11e2e38dc8f9596fa2da097c4918089123e0e8401b80c7123a65bc91c916d29da567c48e891f26f2249c9cd825f124602241d091271bae63d449180c9224d63d612398f521e63884ad351b9a2da097c01b80c6b2df45b4a76825f1246247c1d080891c8a48e4acf927526f2249c9cd9043124236b401b996f31ea4adc8dc93d71eb608fc1238e071c9a12bc49296192586395cb698299242d3d6e8b6803731a94b0e96195c51235410e6d6916d04be)) (q (ReplayFast.packedGroup 6 0x3c54c219988b06b368411f816f1f1e60d4490933927ba5a747da80cf01924ff48c492e0a9af535c94a936aa673497c25b89231b3e4ce2777d16d24be12dc49183952592094448e90fd04924b5cc42816f02da367c4938eef053a422a99cd16d01123e3c777933901a2484ac1ad16d24be248c16b9834a0af63bc25d925f27d2246a6d0d16d1b4236940e290b8a37b45b4491808924be094448f83a1096e0b348de905729d245b492f8923096e49a41668f5128ea55ecc548927123a4b2491d54e9a9d200b495952e5a2da4b94bdf51bda4be4b5cc97891aa52b12cc13a9040a5934b2494a8922a5934b2494a925ea59345b425b92c9237a4a946cf891b2f7e45b28ded1bd1249610e8b68395308640cc9c64d9fa2da367c6d282dd1eb94b5e8b692d727ba662a7eac91b1faa24948b6892121aa6274cb38927058e119cbec92e52d3246f4a4f94e327b2645c49190f3052606fca5f8f8b22da09e46d393912e420d14096998e9fab3f546d7916d1faa2484972989d29863b2c49192731fba24848cf916d313a24847ea94c31d9643349649699293e248c132825d3002371c044827900a624949ec81bf21e6487c6d890b32a6245b449080531b624b94bb38ef323ce3f2471d8dd12a3e59a27eed16d12423f54a6190cd1b8e3f74c4e8ecb1246022496480532ece5a644928fab27b206fcb1c90f3216636c490f5273924e49cc7c754bfa2da09e41038fc9297e44a2cb3d16d053e659c97b50d5a2da5a64490925f33165204ab28161124a538c6d7892721aa4cba6d7d16d33160de4a204db192420b1c6d88daf1c3640d2866d16d1fba62744908ecb1246119c16392c900a65d9cb4c90cd1ef6097c4928fab27b24f3cb1081bf21e6405c1d9989b30265f4caf350cda2da62749649699293e022497282792ece3e3c09681c1219a5c147c5c921058e3e2c1d994c6a98745b449082c704f2014c48c94c3088e00dc08b82ff06323e2c7cf80930766035a7ead16d2d3224847ea998b25e23b2c49292f729c6249a978d16d24be4bc4c4e89273192625c4924fd5a2da4354bb3969912426274a408251037e497c0a7816902c251e4aa591c112323f54ccc945d124a45b4aa5892129c662ac49390f33036666c18c82ab2bd257e2b4cd16d09765a64a20516da2da12dc8b6891b325e55fc2e3966aaaff55fc8b6891b325e56ac4918391059a246422399111c7e0dfc7c7923307a2609a919c919123645b4abf82cd322248cc4908897325e37d47ee89251f5656ac491839106fe4b2482c8fbb100e20148968e612db159ae8b6891b325e2494abf82cd2b56248c1c8966b06fe4b24896916d123664bc48b8663310e24848b6891b325e5874b678df5112e4c12b35d16d123664bc48b89250aba59aac43d57f22da246cc9795ab12460e441668df51fba24947d589170766119c0299887123a09e491999112c42625c879997f1dfa0cec14990171bc239dcc8e97d32fd65de2cbfc925237a246c13c916d325e56ac491997f233e0ecc89c97d7232e61947245233a2da246cc9795ab124655fc1669232b10f0ecc8b6891b325e56ac491957f059a37d4492988720ad4c169828928b37366e44925019a03224a2800c9231902400493d58f9b1f2248aab3c91f1862559a93dd27b124951260df84bb28924ea2cc5d98b123e246c92f916d263a4bdc49397cf1249662e92f998b2122249293dd17b24f54aae4928c952555662ecc5925f21f25b3c8968924b317246cbb38b6733163ca492f916d1e4263bc771984d10ea21f44938cf92c9224647b092f7281234248ba8c2f2542552c844941b10c224745be8c4720e64d24be496e32cc6514c65b916d12365d9c08e95cf19025644490825f24be09e47a083b332ea04b4093918b2c5a038407197312c1a4944bc98c95251d462e490808300fa462c7795453a4be4b5c2b0945312493b8e36a98ef24be514c4925409a2da578443e9408b1f33204c7c5649924a5d9cb248919124e047494a8ee331de37d48fa901325ee247c12f954b315644b47d595d7212243cc80b98dd276e60b46ea93b49dc737d448c825f029e3b8c25d93a69dc737d448c814f2e92592494a992cac93248cb24925eaf7751e4ba452aba5565eec8bd8ee2a4bf497c491916d072a5d9c8b3892729da0a7ca2b98b101125acc0df95e5322a516292fd167124e246cbb394ed3162497c8b6892301125acc97f8251037e5794136947932be518c8278246a9db53b4490891f241e4bfc48c887d2c655ace48e92ff29da24849079167124e24648b696b326f24b2472d8924ad674bfca768921241e246448f887d2c655166a2c96b2a9db53b48b3892722da248c7388dfb123a06fcc8a4e71924645b4738891f0742459c493829f28ae022416296b29ce345b497f8919241e39c4128891b22ce249c49194ed091a02241ca954b306e66642e185c92de6247493a97f3226246d41bc908d03924de4aae946a9ce34bfc48c916d22ce249c7389379123e248c1ca8ead269539c692f9167124e248c246916d0112483c97f891925920cf473882512bca52f49cb94612e3b45b4aa597152e3a5262a30d16d04a2563c8b38927124612340448395123e58a4a30829f0632515cbe096b3037e632a738c92322da0e548b389271ce2247c14f9457058a0224c628dfb2d65631648e81bf123a) (q (ReplayFast.packedGroup 6 0x66aec77916d3356588c92f971501120e540df89252aa25204a2095370976246cce0816502d20584bdd89191f1e662486f8928b313249c246829706b61e44cc4984729f649b2b11d62331de45b4b8a81bf1b4212dcca6816f086e3d72b8ad8ef2e2a63bc8b694412e3a516ccd58fd522da563cc7792d7124a5d9c61893bf124645ecaa88c95190206fcaad938b174e12ec25b94e31cb6249c67c98ab33423cbc87997432f725f5480098052c1a55b4a9a98f924a55c5648c99c112355d9ebb384b72e295d9ec77944122d95c76ac78b66a8b73f5462259ab92423f5648d916d31de562ccc598ef22da3f5448c99ab123e249492f955104a206fca2d971cb35745b4c77892524be55447ea89193356662c12881bf28b65c72cd5d16d31de66ac12881bf28b645b4c7781bf04a2249492f97672a96538c910892721e658a4bff981ab35763bc96b916d2c4630c4cd582c522fe249492f95512ece2d9c7ea8b19291e4a4c48c8d091f56662caa58ba7165e418412881bf04da559476d9449048e51448ba94e32366058425784b52e86249c67c90f329163cbcb1497313036666c702844b3266311cb3192ab2a6a5a2cab6927b2ace320404498a1075a58027ead8ef3382662cc77958b22d95806b0098eea5af32dcb11d62322da63bc96b8fd5313a246c13696911f8562768b698ef25ae06fcc4e891b3382514448c971531de246c136892722da63bc96b958f338224647e18169037e0944121837b313a59cc49191c11faa6134c3a954b2bc22484ccd96293036603c879968cb13b63bc8b692d7313959cec7792d7037e246cb3998ef22da4b5cac78dd904a206fc04494c52d265ab448d9451072a45b4c77829d1242563c0df808904a2461c102848d096a0de41ba84af06f60d6c8af8e1b08c2470aa62d16d31de5ab4a628920ad5b63bc8b682512b1e02240df8dd92d5a61d448c4dd9b1de45b496b891b04da3f540df8251124e5a441234fd58dba3f54368891e9fab63bc8b683991fa963be8b6958f31de248c044925f1bb23c0c9648251123a49d4cc890f31bfa0714c968ea32b5a217442896e12ba6248449286af1d29664648e92c93322552cc77925f24ea551495b84bb2c465d446cf57bbaf7645b2c77c91b25922474cc8916d259263bcba4947731de053c7058918ae9364b4ba44e0b923a4b247058924b1df45b4a3b84bb31de588c9dc91c927d24e3cc08816928f25a5c83f891ea8ef45b44909477097663bcb1191c930223694a3c5477a59264b48b694771242247496492992bd2249c1d9827128a25cdc48c892522da248496482512b1e3ab4c55891f21e60b1483d55e9a2da563c6ec892702364b24128891d325a552ca2897372e924adc48c816102d243cc75695e91bfa37fc48f91fb00fa4804706940ea8ef247496499909bb3376448f891b28ee12ec9fc92c9331664b4b9b9715123137668b68dd912364fe448e92e1259251dc25d9299124e4bdc814892107660b14b8a992d2a9666fcc3b91ee9bb345b4071958f010640a4490891b00a609c448e92e1259251dc25d9299124e09441d980e11bb264b48c35477a7f2662c8b69029124251dc918891f0da2486c6d2904104e2246a820d0412b1a059448d5477a7f248c448f947710fa246c9c7d16d1232662c9c75477a2da246c90d902912420944a3b93a728f25d74b118da4aebb5d7448d5477a7f2662a6d2c91d1b4a51dcbc4521ba7f2662c8b69811123548c68b69029124248c48b692d725923a8c90d5697a2da2474a3b82cb2d2d40a648d93f9259240a425d92e51232662cc969736a5cb4b9448f93f9203240a69fc998b22da4b9448f93f904a24e9c9c781691232225c81452e5a2da09c497293f9335e64bc8b6891d1dfa0b2ca3b97b32c4666e2c97d98b2b194b96492916d27f2247497092c909764a644938e5b25ed4fe69fc891b22da247425b92e5325e51dc96b8f56a7f345b49fc92e12592094448e9275123e12dc48d816704e25efc9f495b9321e368c6d2947705ba4b5c971989932362484492979924ee4724c85884f1096409448e927525925514c5a93252e2e4fb4cc184b71f623aec7ba9005268a592432d85df1dca3abcb055025a04a618c91596f1245d4016964891d24ea5514b8b98b520094b8e8b687bb25c54fe6970891b22da01349fc992f23ae24626cfd16d24be248c25b8d9f04a224740e48feb217243f46cd9338aea345b412881c502da08fa970d2e125ae497cc97891aa17345b40e48feb21714b868b6925f12464b84ba8833d123a51dca3a97252392246ab92d25f096e246c8b692c9123a5c94bf952e1a4be4b848b6923b124a415c7cf91bd24be4f7449152e1896e4b8291dd16d12460944044923b124e5ae4ad6925ea5c345b4491925f1b3e0b7cbdf891aab5b45b425d98ef086e56b4970523ba2da497c9648251123a49d491d8433086e08fc0e496611c6645b425d892324be367c16f97bf12354f769ee8fb505ae5a744905057a37a415c8b689251246022492f92c9123a49d41ca84b71dde07240e281c72cc2618c8d8892721e6492414e8f1528ae3f7c1ae835f1c4e51dc7c7969528ea3bdc21d94d725ae4a2449097a70a8e557a777d16d24be12dc492892304a23bbcc1a916d124a497c25b8923072a02249648251123a4b5cc42944b2512249c87989212d72) (ReplayFast.packedGroup 1 0x5c74cc5916d31de562c48d571db1de5c74cd59061174e246c59799c125223b6c58c928b261d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000000000000040004000000000040000084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000000000000040004000000000040000084000000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000000000000040004000000000040000084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 114, 158, 174, 231, 235] 0x88000000000000040004000000000040000084000000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

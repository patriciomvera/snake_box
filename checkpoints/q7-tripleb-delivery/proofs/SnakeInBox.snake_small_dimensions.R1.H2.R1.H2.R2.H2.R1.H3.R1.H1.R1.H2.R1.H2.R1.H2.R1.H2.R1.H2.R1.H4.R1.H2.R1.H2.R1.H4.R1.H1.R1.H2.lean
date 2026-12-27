import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x116a2b)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619430))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1161a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3945686d)) (.fork (leaf 0x102a03) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x122814)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c638a7)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc7d8830e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45582b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd7da8248)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf1ddc256)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x6a054)) (.fork (leaf 0x1822844f821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc4581300)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de33c5788f)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12781e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x132834))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x123896)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d5254)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc638a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdbdb035e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca19431845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x108139) (leaf 0x4f01e)) (.fork (leaf 0x14227c4c821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63bc758ab)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc2d7e23c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xdfdb836e)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c244)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12a8a4)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc9d8c240)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39833) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235469895)) (.fork (leaf 0xd219422825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d632c5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc658523e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2d4568a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e638c69873)) (.fork (leaf 0x11318f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4246)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb5d64234)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcdd94242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x129822)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdcdb2362)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1d432863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3ac718ab)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e80c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdf5b736c)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021f43d875) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xeb5cf252)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43a839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac5d8ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x128820)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235464859)) (.fork (leaf 0xe21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb8d6a236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12c828)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1dc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f80e)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb4d62234)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c31847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121892)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668cb)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe75c738c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdc5b1360)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x103163) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x5702e)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d638c658ab)) (.fork (leaf 0xee1cc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc357f2fc)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2bc4f88f)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe05b9370)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021fc3783f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd2d9e33a)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10716f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb2d5e2ba)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xed5d3254)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c31847) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12222408809)) (.fork (leaf 0x16a2b452825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4748d1)) (.fork (leaf 0x11e23445883) (leaf 0x142854))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdb5af24a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35469895)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758723e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de39c578a7)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e634c59873)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf37c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb6d66234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde19c23827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x1111a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xced96242)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c728e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x1622b4558a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12681c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467891)) (.fork (leaf 0xea19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846e8d1)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45588d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdf5b724c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1171a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x104a07) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122894)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c53867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeadce252)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43a859) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe45c1380)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61d439833) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb8569236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf25dd256)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469853)) (.fork (leaf 0xea1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x6d05a)) (.fork (leaf 0x1c22844f821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfe1dc33857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc4d82302)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3545a895)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12789e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd45a1246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437869) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb4561234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1141f7)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d53a8)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121812)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c7250)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6789f)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdc5b124a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13e25c4781f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x5602c)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc357f23c)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b44682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe05b924c)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd259d338)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c63867)) (.fork (leaf 0x10416f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10914b) (leaf 0xb255d2b8)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xecdd2254)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1a433863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba354668c5)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12581a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xba56d236)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235469855)) (.fork (leaf 0x1ca1a432845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc6d8623e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3945a8a5)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe35bf24e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21c434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c678af)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb6565234)) (leaf 0x1131b1))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xce595242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1298a2)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3b4758ab)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf85e925a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c48851)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xdfdb824c)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c69857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd159b244)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb155b2b4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a824)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215422815) (leaf 0x120890)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc3582f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21c434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023c4768e9)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb956b236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d434865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x73066)) (.fork (leaf 0x16629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11f88e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe2dbe24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c437831) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcd593242)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc838e)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b43584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb224a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x10e1e9)) (.fork (leaf 0xfa1d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x10a163) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x5a034)) (.fork (leaf 0x14227c48821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc3d802fe)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x123816)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce31c53867)) (.fork (leaf 0x108a0f) (leaf 0x139842))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10d1f7)) (.fork (leaf 0x114197) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeddd4254)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d452825) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be35c678c7)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x13623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdbdb024a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35469855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc758730c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1622bc568ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe3dc037e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11b806)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1131a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcf597242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728e3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12689c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41b680f8beca0d7407c5f55069a03e2fa2806d00d17c5419e8068be0a0cb40345ef5063a01a2f72830d00d17b540468088bc4a0bf40445e1505da0222f0282dd011177d41668088bbca01f403c5b35057a01e2d9282ad00f16c5414e8078b60a037406c5a45015a02a2ce2828d015166d405e80b8b2aa017405c59450079636401c8058b0ca09f401c584504d940a1e12825ca050c7541265028596a08f280c14f504593fe042a821c9ff00fd41065018056a07f0e94509503d942e272c81dc78111a140e65048093078e034281bc81314260ef41c65035941a1abc54886aca0670c447ee50318c6a1ab2817c6b30c4a1a52816c60b0c1a288a76cced91fb940ae0698a08a05333cc3c18cf4a04f333c7f58cd0a04b2f1c3168bc8a047065450650219412034475780d4a00301dc0395003914a229c7ef501197723fa45dd500d97ae2f64804d0090c72048c50b500982422832802cbc714962f22809cbf317ea40660a4815514161984506501f97ca3fc45f34f4196d63d0480e900f1742407c5ac8b6716ee3d045d18b7f1715407e5c98b91169e290c5a84f419e82407c8078b69203a2d6c80c8b4d202a2cfc809900520124034808900320023a247438acea003400456e5003a0062baa808d01115e940368068b02a01340245895005a00a2c8a809d0131661407e5b58b7a9e832dfc5c75007a00e2bdc7f28af8a00f401c57d500f96ba3fbc5af501da03640645a5501ba0364074807900b200e2c7458f8b1716162c345838afb1e822be280ed0171659406e80a8b3aa033406480b9013165d406680a8b3ca02f2c947f68b26a02b2ccc7f38b34a02740148078b20a00b40248028b10a01340348048b00a01b40448068af2a02340448098e871d0a2b32809d00115b540468018ae8a01f40148058b0ea00b40248028afea01340348048af0a01b40348078e851d062b2a807d00115b140368018ae6a01740148038afca00b40248028aeea01340248058e831d022b22805d00115ad40268018ae4a00f40145769007201239fc73e8ac4a01340045695007a0062b82802d005200e3a0473f8ac6a00f400456a500595c6400e5018adea00327fc5684fff80122a240054ffd80122a1c0054ffb80122a140054ff980122a0c0054ff7801229f40054ff5801229840054ff3800a28cc0034ff1800a28c40034fef800a28bc0034fed800a28b40034feb800228ac0014fe9800228a40014fe78002289c0014fe5800228940014fe3940a280450f4fe1940627fc50e4fdf9402281450d4fdd93fe280c50c4fdb801627f40044fd993f2002a7ebc9f700153f564f9800a9fa727c40054fd193ba002a7e7c9db00153f364ec800a9f97275c0054fc993aa002a7e3c96f00153f164b6800a9f8725ac0054fc192d2002a7dfc96700153ef64b2800a9f7722140054fb99106002a7dbc79f000d3ed63ce80069f671e6c0034fb18f32001a7d7c797000d3eb63ca80069f571e4c0034fa98f22001a7d3c78f000d3e963c680069f471d6c0014fa18eb2000a7cfc75700053e763a9800a9f371d440054f998e9e002a7cbc74d00153e563a5800a9f27195c0034f918caa001a7c7c653000d3e3632880069f17193c0034f898c9a001a7c3c64b000d3e1632480069f07191c0034f818c8a001a7bfc61700053df630a80029ef7178c0034f798bc2001a7bbc5df000d3dd62ee80069ee7176c0034f718bb2001a7b7c5d7000d3db62ea80069ed7174c0034f698ba2001a7b3c5b700053d962da80029ec716cc0014f618b62000a7afc5af00053d762d680029eb716ac0014f598b52001a7abc5a7000d3d562d280069ea7168c0034f518b42001a7a7c59f000d3d362ce80069e97166c0034f498aea000a7a3c57300053d162b880029e8715bc0014f418ada000a79fc0070ad6001279ec0070ad2001279dc0070ace001279cc0070aca001279bc0070ac6001279ac0070ac20012799c0030abe0002798c0030aba0002797c0030ab60002796c0030ab20002795c0030aae0002794c0030aaa0002793c0090aa6002a792c54f00113c8e2a680089e43152c0044f1f8a8e002278ec54500113c6e29280089e33148c0044f178a42002278ac4d700113c4e26a80089e23134c0044f0f89a20022786c3cd00113c2e15880049e130abc0024f07855a0012782c2ab00093c0e15480049e030a9c0024eff854a001277ec2a300093bee13680009df309ac0004ef784d2000277ac26700013bce13280009de309840044eef84be0022776c25d00113bae09980049dd304c40024ee7825e0012772c12d00093b8e09580049dc304a40024edf824e001276ec12500093b6e07c80009db303dc0004ed781ea000276ac0a900093b4e05380049da302940024ecf81460012766c0a100093b2e04f80049d9302740024ec781360012762c09900093b0e04b80049d8301c40004ebf80de000275ec06d00013aee03480049d73019c0024eb780ca001275ac06300093ace03080049d63017c0024eaf80ba0012756c05b00093aae01580009d5300a40004ea7804e0002752c02500013a8e0028023000d3a860028021000d3a7e002801f000d3a76002801d000d3a6e002801b000d3a660028019000d3a5e000801700053a56000801500053a4e000801300053a46000801100053a3e000800f00053a36000800d0005) (ReplayFast.packedGroup 6 0x415682a9235246e405480b9233200d48de9138b46a46b48745aa5233a466282458a8593162d48ce58a91ad162d48c66608ff5198548be6808ff31a0548b668787a91a2148ae9158a091b860f246e0522b9b8221fc6e1501b9c4224e47115113a226392c8dc8e48a227444c50a52299cd63ff4736501d9ce63ffc73a500fa0ae2de4807921d203a2d6282bd0572452489c80d5229a43a2d5a913cb41141e2d0c8658a06a05333d48148a17053a33ca912ca0f1366488e31586eea44304540d1819ca43f28340d38047216548765a7809516a1486e69f8d531aaa35146a38d3914e234c290ccfef1fc1485e31a86aaa42b1da43ef521390de21b451152099fd60adc90452118fe21fac7d5920f8b0e3f8a906c9e1126a2472905c947125a2482904c27504dd481e507862b141e26cc39986f4a40b248c55b891ca4071bd450752018c561bd28ffce0708ce38228fec8031fc547ee490898f123d47e644891f7926224828faca110b8621ac8ef51f38c8222043c451f18f4a24bc49051efa35e1f9a8f6d0bb1fbd47ae3d99124a3d3283c4da86f0a3cf3ea47d291dea3cb283c7c28f810de1478e5078f591fc63e247c786f0a3c328343548f831eb23f8a8efca1123b22ae441951dd94123dbc7bc85f8a3b7474c37e90eca3b320ac50851d78dda283a8eac1c714413e0e506918f1f061aa28e9c7010e0a428a8e8c08b1fc1473e63c8c7b0e12283a8e6cd951b2e45344348a10a39728348c786a920123e0c82551c9933e2ae44d35033861a40ca8e3c91d154624928e2c9cb1136267a8e1c3531e020d628e0c299088146fe44988951fbd46f63488a0aa3770c7450951b9937e283a8dbd08d007202fa8daca130a720e428d9c1c902b614e41268224a36304740f551af8f5e1ec47ef51ad8b2a015450651ab88a611547f051a987de0fb47ee51a790fe28228d2ca090bf63dac2fb51a3905a28428d0c4fb07b213c28cfc8ad1429467670388e31c11466e84b8355233321944358fe2a32f2194430886b1fc646563618a22a32724bc3d5891ca323041c871518f8d4a28328c6ca1508aa041c212518b942a11540838426a313281c7f680371fc6031405f8a3d1f5d461e50b828f08a646162258a4f0889460e08b81ff03d94606147837306a945fe63c820518f545f636786d3144545ee85388d0a2f3394428f8e52a22739247259113136e28428bbce510a36394a8bac6ad151a1aaa8b9c85d10b63f8a8b8ca4d033544264a59108a2df43dc4cf516d913e22747ef516b985e31128b4c02f140d459e06b8a08a2cb20d450851638f02256c86f516188da28828afca0d21ea293c859515d91a62ac446a515ba1da1f62893d1271415456633186210c31455e7b48f710bf9455671a8ff91c6d454e7b48f710c05454652e8226a29f282412680d8a1f7092c87d514d9b2a0da46cb514b9c0e382447488eb1fc5452606c8a08a28f3f8c8a2c7691069450e5048a3f01a54506509839114ea0e3289fcd691afd44f632f89550f4a446a89dcdcd1fee373a89cc955124d44d672a9134a26f284c187838ca21b443472f5135a21a397288fd11f142144ce46e88db144544c632c8637218144be4e389c3144544b639f874721f544a61409128a257279c4e3874313f544a63b88a14a24f3e3c7c5868ca24b0e3c50951239eea3f8a890d1151441447e19c8a63067544764aa891ea2372484561891ea22b3fe488a51199a4a359469c8d4ea22f381c22b8e08a22b123422784a309b1444e72485011c9544463f88a910fdd443e3eb8ab30fa9443672c8ffb1cb5442e50690f52166293c4ab8a17221324dc3d290fca20f24dc3d28669123d44163db87c10fd5440e37486e71fbd43de40b90f6a20327944fd50ff94ee0e3a87ec9eb1136249287dc1cd044943e632f8926a1ef20547ef50f5833e2832879cf771f163f8a878c6a5153e1a9a877c38d142543b63fb87f9144543ae3c18a16a1d30e4450950e794161a3c54f868ca1cb27144e48a22a1c710945318426a1c331e40fd8c7aa1bf1fa455987e6a1bb282c34687d91f1e428a86dc2f9072943663b689b11159426684c8a10a1af111c5348448a1ab14e429f90d3926e197c4aa90d18f4a247a867cffb0a4d43367f190a30eee1fba865c07d0b8a2842864ca15084210a477284531fc1431e506811f0966408a862c4b3096a1a9284ac077212a26d450850c3941615f435b8696a1833fa4371861f0c3142fe08f8440a17b1b8c4da89a0a177283431b86a4a1733fa430f86650c3142de1178a5f045142d61b383631fc142ce0cc8a0ca163283c3fb87f90dde1bdc4d789ad14461bf4857c6fb214542b6507861f0dde42ae3978731144542a63f58ab10fdd429e45088a31fbd42963718aa71fbe22844d450a38ff61fd47f150a18f66252c3f3509f8afa1fec3ed509d87a613c284bc853212d426e18c831b1fb942667d78831212f215c7f1509580f21bba849c08d03d5424631b88a30c31423e50686af153a1aa2846c0dd01be3f82845c511012207aa844c809101a3f7a843c317062a3f72842c1f514a207c27d7ca11105a3ebc4185083860a0c047ee5081940e0eac83fc077017941f618583091fb941ee17782f11fc141e673d8e8aa04f409c66d5077a04e336283ad02719ad41ce8138cd4a0e3409c669501fa03e2fc2837d01f17dd)) (q (ReplayFast.packedGroup 6 0x41e683c901d245239c280ed01d1cf141e683c901b245239ba80dd01d1ced45568aa8e33203638a28aad1551c7948ce9198e312036389a919d1551c75413e8278e2f20363892827d1551c71402e805922b1b95402e89d8dd6a0a341449158dc8a0a344ec6ea5227a44e48ac6e25227a276374282dd05b244e40a467f5227a45e343282dd22d1a35418e831905b205233f282dd22f1a15418e9168d18a0cb4194831902919f5418e9178d08a0cb48b468b506da0da41948148cf8a0cb48bc683506da45a3452813d02720da49cc65f506da462333283bd07720da49cc65e506da462332a83ad07520da49cc65d506da4623322839d07320da49cc65c506da462331a835d06b20da41745e79064a0d7404c5fd521da43a41ac831905b179948768098bf8a0a7414c90e922720a2402c8279232a72f18bc50753959132188c37192daa72721fc1e48a08a723428c7f187dd1f4a1fb28cac85510a2465484b51f390d2465a825d009119e0a7482591f320994e3e5048a0d0e7a17ec7ce86a6a71b3fa40a7811901f549b66ca8d97239a49b29c5c14724814a0e1d09282a7130e8450889b125054e1e7f385bd0b71485e50686b3242d4e167fe89e113e94e0e49b90d0a34f0e4c1e191a6a7033fa41eb810101f54dfe7f3808d00e54df60e4824d0a72056c118537b9fce02440395191942a11548c853799fce01dc17f8072a6ef284c43c8394a2033fa40a6811b01f53ffe7ff9100a6eb21fc89b512b9ffe44aa817d02f14154dce4d98897134142467f49090a6e31b040de8ba7174a182493b80eb140d4dbe1ac8a6906b54db67678ec306ad4dae7628ed306ad4da61ae8a4106ad4d9e1138a5704554d9650786f715261bd29b1cff108aa04540d1810702694d863a28fff12be21f44fd5143a286459a8abd1571411438e8718a14a263228c898535f9fde02aa9aec6a914194d6e3578a0ca6b3110450b53578de6283a9aac6f1141d4d4e37b8a0ea6a33fd43aa534f8d5628329a6c6ad14194d2e34b8a0aa6930cd450853479fd61d729a2cff912e14d0e4578a14a683235c50b533f91a6285a99ecffb13bd4cee7f987a0a673234450b533791aa285a99acffd0a914cce0608a06a6630e5c509532f872a284a996c39314254cae7f785e4a65320cc5085327905e2842992cfeb04dd4c8e04a8a050b994c864188a10a63f3fdc443531d8842285298dcfe901f54c661998a10a62f0cdc508531586722842989c33d14214c467fb83cea61f0cec508530d9fce01ca985c0c5140d4c2605e8a06a60f02fc50353058186281a981cfe500594c060cd8a0ca5ff3fcc15952fd8852285297dc41f14294be62128a14a5ef108c50a52f5884e2852979c443142d4bc62258a16a5df112450b52ed888e285a975cff909b14ba60cb8a0ca5cf05dc50552e582e2282a971cfed00d54b860b68a0aa5bf05cc50552dd82ea282a96dcfe90c314b667fa8262a5af22c450a52d58d26282a969c68d14154b4634a8a0aa59f1a3c50552cd91662852965cffd13e94b263778a0ea58f22ac50a52c581a22822961c5fd14114b067f385b8a57f180450452bd8bee282295dc5ff14114ae62fc8a08a56f17ec50452b59ffe1542959c45908ba288291bca0b0cbe24dc3495015807e15fc505505da0ba40545d78bb1174e2e945bf8a0701ca2e445cb8b8316d648da80ad01516fe2e0c5b59236a563093411851739b2a45cc6cb52af82de282a956ca170a32285c08f91c0a5570ea487452a9941a044c0d190f4a54f27b41c652a59412095c02680d0a54730a435d8c2aa5430be485a833ea1b3436450a529f87ba3f7294ecfff0a5e154294dc0d514114a6650380e3017d40c650686b320614a5e506908f1f061adc7f1529590be219c5115293929a4a464918ab5123548ce9198b18a227444c727528fa226393280ad0151739489e9138b44a43b48745a9528d85720af44aa891aa517024c12b81eaa51328443b6887110594a1e3538a0ca50b12f42548a20a50728441d4876d10694a06715894f1c5949fe6a282f31a8d49f66ca88591b2d49ee8108fe0a4f3284c84183a1072949de36481c51fc649d67f98fe0a4e732d41288cb2a4e332246328c6ca4df35143fe8d46a4db2184511526b871a284a934c95d096a285a933c11f0891499684d84f0a4c7146404581eaa4c307cc0f584491d8e46aa8d6d1ad0b26282292fc93124094976854844914d2111a92dc5c310e2485685192151fc5496629b8230a4af06745065255935e26b451152538b7e17045088a07074202f2928c2f90725493e1c98a6b071949364aa91af1235492e42a88511445492604992478a3207aa922c7ad0af61f5a921c6650cd63f7a920c235044d48fe0eb81d51fb948f6018816ea47719e433d8fdea473111450b51c189824702803cfe50aed3d0633a866f1fbd415e3d2892f0fbd403e50786f715361bca808ca0f1366403631186eea03f3b6c77c8fdca05728248158a4101b140161b28361144148d691a9005203e403482f8bd52022403c5b5905716e62dfc5c3500f96fe403c5c58b9f1e822eda802d01317fd48d66098c11246a30048028c02a46b417c5e8906720de405e8098bfca0bf417c80b9015173e48d48078b8ca02f2ed480a8b9b17222e4c5d98ba7148e2e9280ad23517122dac91bd05516dd48d682a905716e9) (q (ReplayFast.packedGroup 6 0x93450454e585860afc91f54e394264cb45369124a9c3196432e8fdea9bf316463654dda9aa2abca6d54d98afa5362a6dc58912aa1fb2a6cc93729af1f6455587daa9ab16244aa87eaa9a716fc96054d1926e282a8b1c59122c5415e8518fe30ed6415aa67c5c3106d3e067c09364a99b113c25592eea9973fac7ef54c994260e8499654c7a33e3e3496654c5844a295411554c39eb246f2a60c579200d4ade95f8a95256d52fe505862526ca3e3c968901921f552f6497876d29771f5c7aa87dea28f284484c90970b86451aa5cca15125e2224a4e54b78b964b02a5ac4a5091552ce32f86772482282aa58c5bf26a952be1198245216d52b61198243045552ae94594a720124ce2a54ca0b1fda071436a54a78a32047c94554a59412093496254a3938246e450854a18f7e1f1c966549fa5923dcc901549d942a513ca2f5467a152519aa4dca11137a4a22a4cc7c10f764b328fed1fd0e061c1ca4c51fd8dfe1c1c384870323fa288aa4cc8051fc5525e4a38929124952560f78a4d03e1524e7ef947b200d52460e981d12835510ea219256a91f18a447992c6a91b2294801923b200d522e0e69424a913251ca43c92b12495216394865b0e49520e503803701e24c1aa23c4fb288d520650592e514924b9aa3fca1104fa0d8c989547d82b60574819547b8ce219b47ef547982863f72a3bc09501264af2a3ac7610ee64d1aa39ca0d12921ae49ae515da2ba285aa38c7e70fd63e9c8f0546f8cce198c7ef546d8af6401aa35c3d707aa3f72a34c67312aa246aa33ca17023e146495687ef0fd60a742619358a8cb022c0f75463a01207baa30cfe321461de43f8545f942a4b3496b876b0c523f8aa2ed2d71f62467aa2dc88d111e3f7aa2cc765268d515e39486690e49515650885c326ae3dec9905453835a06cc85a545183924e32a27c8df11c23f8a9c3c5c7270d51364d989a0a8972834a2190c6a89307cc52281f4a2e328348b890b2a88f46e44d054458cd224c4493529f87b64a7aa21c24704b22882a20ca11286a50b403d911ea87f00c409d9302a87b0a54992543b820e4b72a1cc1d303a23f72a1bc277264950d60d181a7216950ce08c931aa8630fac1f48fdca85f4b8452992aea85b068c0d38fe0a8570ef41cc54298cd224dc902542789f613c2a12c24b046a04e41185185a30a285a8dcd1b90a022852a11ca0b0076069c96f525f8cd2497aa10c9b111222682a0fc5e7258150761d788711421506e16282c71fb9506644b88991fbd505e3bd9346a82b367c6d0914d1b1235b46bb5413942e114428392f0a823281c9858a3d260d503e50b8519023a4d62a06c07b2665502e6f48dfca44f37746dc9226a81336646d453aba756362aa03cd731b1550166b98d84a807352c6b0522da45a34d2a00cd211a6941966908d3aa46348c4832522fa46248ba800cc7f19254e6e63f8c98a73f4e6463453a398aa31a2838cc5518dd416682c8c44a027404c610506d980e3082839d01318354eb66038c1aa75f4eac9d78d86a7574eac9d68d74a7574ea49d58d62a7534e9c9d48d4ca74f48b49d38d36a45b48b4839906d20e23392916d22d1a4541ce9d09073274632aa9d0d39d274232529ced39d273e32029ced399273a31aa9ccd3992736315a9ccd0592732311a82cd06120b230c2830d01320c2307283ecfe71d2641f48005013a0d2404c60451b79d3a3a6c8db8a06a7ff3f9c03b81cb00e549de36081bd24ed45667f488990dce45629fec7311ffa21bc4a189bb13e94fee3a48642a7f3258c36d53f792c618fa9fac9630b314fce4e8863ca7e327bc47b53ef93de1b5a9f6c3cb00b14fae1e582caa227133c2665229899e0a1280dc543099541562a0810ca0bf417c82a521da0be2e5c90e901b175941a682f906924522e628aad15522254ec69d89112a76b45549da53e9a7624ed29f3ce051c254f967018e12a7c7381470853e19c0638429efcde31be94f766f18df2a7b736c480553d99b2636929ebcd911b494f566c98da2a7a736446d153d19ad236029e7cd6b1afd4f366a08d56a797350c6ab53c99a8635629e3d05b1a594e969d28d2ca04f327c81353c59942409a9e1cc7519154f0663b8c8ca77f313463053bd989e318a91ad23518794eee91a8c3aa0ab2e5c834505fa0be41545b8505f96da2e1283cce6320f141767309078a0cf398c733506f9cc2399a9dcd3b91849405e9dc8c22a46b4ee491a8c26a0d741ac60553b9a772405c837906720ba417c5e953b9a0d6303a9dbd06b181941e67329078a21b395c88651139c8e444a9dace4522254a3e721928ea767390494751559c3e45529d8ce1d22a948ce70d9232a4573864919504f9c2e413a805cdbf201541466de9050a27736ec89d922b1b8d44ee89d8dd2a75f35c49d6cd5f275735249d4cd33274f48b468f505b99de416a9d2ccf120b5418e6769062a4e733ac831506599d24192814cce720c948be671906ca45b41c4916922f19c240a467b522fa45e3412916d22d1a25409e6589026a0ef32bc83b5075995a41d2918cca920e541c69d190712462329c9398cb6a46348c466253a399224e8663e939f98ce4e76629939b98864e666169059983241868098c04a0d32eac90e5013a036404c834906117962ea482c5013a0262fda80dcb9524532db45c05053960e414a80ecb0520a5) (ReplayFast.packedGroup 6 0x50740e690dd0452283caa89559118e2334aad8a0d2a7619dc8c78591235a56faaacca5d14260e8c1d0941d039a43741148ca32aa2147c6288a0f22f2072c0e4956d142234746ec8c411b4e323caac851f141e54ec08f955b02a2130cac6957eaab343bca0d8eab2afe3bdcadc8a0d182a19dc4aa913d2ab2282c4978a151bce24e4add8a0d201207948c78591235a5292addd23918ca56ec421884b109a45943de87f0ab77360c1a980930116077450491ab18f2164401b8f83231e4d740e292e1021256ec7f691992b3e54f47f155c1942e226c4a589cb138e2684aad89e1141a54ec33b90ef28363aacaac957f12563bdc1ae8353012628242c88f83231e4d748f988c92b824592a8cd4ad2a32284411d82352b4e283c86e8a0b2a5e24dc38094bf2aba28344a9956aaa33328c9b38227045654649b3822b141a0934a598955141221dc2c887eb28e23e0c3fd85c929d64262a8cca0d182a093c1268d83296625545048b911c5a16447c1918f26ba5464509941d074e0e6c1d08a0f141a25548c790091f062844509953b21de1224755913d1416050488d95c3119e1fb485187bd0b86468aa8cca171bee226c6329519283a0e84a9d8a0eaa3343bc2448e15227a446c94991f11416300c499892b13ca28546f3951920be47346ca8d97229a465c508505fa0d6405c82f8c1f246a312461c8c4b277a317c63893c1204e4f1c9e6913f27a64f6c9ee8a0f18a24ec4506859118f231ec8e786ff1ee6288c4399470a76331648bc8dd91aba31b49388c9b20ee49cc6948d3d1aa6359c6bd8d8d1b3e36b48288de11bde37fc9f293b1117a261c7048e3f2ae54ec6aa8851109e2320c2798c97144241d48ff90291c1a34949158d392762353c8868d6520de35dc82e8d89226a366c9478dab209e44ec7058ddf2b8f37ac6fd55c5a9da48e2ae1c519142224bc50a94ed24723bdc14e8fdd0fda024485187bd26de21ac8b255c18f7a1fb2adfca092b7b024c96255bb941e28447b985c323d156e6ab2955aa1bb283c508823b046a569ca2a8a0b2a5e189449b870125924374aae85bf0af6279480189a0aa770ef45048a11141a19dc4aa953b0b223e0aadbca110ede27fc14155b58772560487754fda9fa4b52a7dc23b046a53eaad9cc290d9230aaad8c51b0a1a554282fd06b183e30cc61a8c2918564eb40b29371203a417aad7c98b130e246aad6d1ab25e1569ead38a0eab571e0c1ae54d192e625d448d892727165342ad4d549141d569e50882352a92282cad2c7fb29b1568e8b391c3211956861298228ab3f2844ace8e2d2ad249bc6b68d311aba385489e8a0b180654648359017183e48d461c93bf18964f0c62e902718e24f1c64393cd193644fc83b93d324e64f6c69493dd1a7a354c6b38d7b1b1a367c6d690511bc237bcaba8e3f1316261c492891b0d3a3d043f685bf2b315676452958aab374024467829d2b0d46666ca91991b2d56663de91a29ee73dec7b99320aa2f4f64a0a93db2a2d565e4a88ffeab2b24dc48e531f8c264c7aac9ca0f0c4a1cbc9015591a2ca3dd48d1558f942a22443b6892f298d563614a9358ab171d8c9a3558989862832ac3ca170a0e114491c5517a7ba36b4aba95171bdd561650b81ed25de11448d5844f03f22882ac1c23b046a282c49b902eab030b0c15f8fdcaaff07240e58fdcaafb1fac55787ecaaf7161c3f55579846a04e4114513d926e44f2abbcc290d8230aaabaca171bf2445c9f08dff2ae73834a77557199ba44a466f556f9396147450b556d9b6a50746db556b941a08d4a978a0b1f0a3e3c32f934caad333743b78cdeaa6b283c506814702ba282c7ee86b31fd64d343189534aab3556448f54ed88a253b2ab2c94b2aca047c50b5567874250748a35565942e255426193591dee3f7475595639d52408aab0c76d1169557e63c870318f55576507823b046a54bc5058f8b1f1e1bec49b92c925a24e142df90ed24861d8c3ef555b82a604e40aa8a0b270624dcaacc9811241555e50a8891125e18a486c5555847208cc51055538c364b6aaa8c9a51586268aaa7d393077a42a42c38a08aa9b4f64a0a93db29f336b49ee905129f1552e8d59009247154a6a948a16aa93284411d823528aa282c7f189372a8f1da43ef8fb322c955167f192150ed2550e54587dcaa834e4c1de87eb2a7f1644504553d8ed23ea48b2553ba7260ef450485910fd6428c2e19539a3ba4c82a9bc62b1415480611a8a0b047648045075535a3ca54ce2df8fdeaa63432c984552f941e08ec11a92030c4a282aa96cba7174a03ac0788fe0aa574b6c7ef5529852a4612a93cf8d240554960da92eaaa473f7c30e92daaa4328442e191dd264d547e6c68d9eaa3b01d4986551b9b1a367c6d65519979204245e34f519e723cd47a891e0aa2f41446f055159fce3f72a89c1530449544648088f926b9543e028943eaa1b284c1d1912505760adc91f550b80f646aa788cf11144154268518fe30eee1fc2a83c3a1224954163b587da9ea74b3c7a992d0aa0724b449a8a22aa03490c48e54ff9266492a91bd23729fb2a648de54fb941615f449b86b7237953e69f08de129de53de6f78dff1c1953d61e0926aa9e71e044a587f0a9e338ac2618e2ca9df4fa4915910d276641bc89a905ca9db113c51054eb9ee24ae2a66d4cd142d53a612a8a20a9cf)))) (q (q (ReplayFast.packedGroup 6 0x3174504820b246a4efc11d8ca51a624e4c6da8dd91aba323c68e926f126e44f488d8c17275a30d46248c5918e649c49e08c9b278a41dc9d293cd18ca31b49a2949f2a6e19f433f8de7185645ac9d18c85192e41d48318d291a7a354c6b393d122ee226c4e589c3138e26846c189e126a21fc4a6b88bb119628446b78e091bee45346bd93d329f145de11d8ca5046608e46ec8c8f142e047ca7694cd230a55541a7917f1b0640048bb923122314d1611a8a0b126e554428f8a09141e08cc11c823b27264d1411a8a0b126e147c5078233047208ec3fc90a30fee54bc89387030df61f0c9c2912f142e047ca768ff503d94d163f587f10b0e567c44d89c31176271c3be94611342490ca97862513c2449c7c786fb259240549a290cb1eb63d749828a230c264b0a8dcce0127ce53bca68ce0d1c1e445c6fb8dfaaa3737bc8c28de1069e41446c1951aa2fb28243fb935121da45f430290f5235a4ae2994c2bb056e55faa7ccd8d27b6367ca7c5351a1da476c3029350ab3f567c50b4ff5869a4612792c75f268d5486a8c91252a424d9c1138a0d091252cc4aa911b126e284ca8c932d2726548411594e329724d9c50694b3224a25541268a090b2251c41d887eb0fce3c945058227028208ac1269367141a28242c88f7123ba52cc244895522363f049ae918f295a24e4755892f12661f043de87f71fea4ca4a6891b92b2e283c92a91db0c0a3e64995809527fe3f7477a931d021242c27fad1652b4e4fe4aa88511284d4fe6804851f1192285cae2c29d2b893dc67b88f6925715486a5c8a132a32538c9969393224a0ef41d883bb1412073452e81c9039608a4507941b1d5655fc7f58ef51dee5484abc8155141624dcab2911aaa4328344aa95410b2219dc89e911b0ff61fd43fc87e728e2463c9ae8f83141624e449789330f7a4024a9094a3136a4c749a4931302c604248658343068a07b438393531f321b5439a93f90e6d54868048fef14165544a90884d0a3e2324ad39239142e41348d594ed0f0e06fc7fa93ef0da955964a595650a32285aae1cdfb1c15426661481b7185553ae50b811508aa435aab5d2a3182e4eb2aaed4ed297f13f486755a789fe4cd2acfc29d29da4612addcd7720a736246cd55b9941e4d5454c9356a43b2dfc90e54b9942a2244a5c95b9047608d4a9b8a0f141626cc4989207293e517496b8f931fc63d4ca599019141a092c11255b9a97228544489519224a4d9c1138a0d091219dc4aa91f0a24726cc50754b99426546499683bd1412285444894e32726449449794b9039a29740e481cb141e506c4d995510a3e448cadc8a0d12aa414a891c229047608d4a9b8a0b28ba527c89e90a31fc628342c39466a0a719dc88d55a9a02a4c22a9bc2352a6e283aa5cca15125e2244a8c932d1e6e3cec0e68a5d141e555c4d9945f297255447c98f871f22147ca9795a90452283433b9034a03b407480a9052a713349469c551798521b346155177942e45dc6be8d8d2a2d532e50581392b695446a9891e8aa774ccc984936b1d6a3f82ab3c91712222682adfd3331d6a4c22ab7ca1100f60d9c88f55a99422283c79d8f37142a2244497862928be467c9aa88f32252432c8c28341261d556e61481ab185555266ca83791b2d56d65058fe1285a00dca4054dd8ff65372a8cca1307422844a8c95b5077243bcaa489b5141d55261d183a1283a552450694b32ab60b041dc8a112b52089c115824d141255bc44d894d2526446c4f289e1126e24ac50581412b024dec048807926423ebcadf8a0f141a0e8450895672a7556feadf8a0d10d647cca888fe2ab7f56fc1ac556f87460e84a0e9549141a52ccaad95a90772285cab7851905320e8ca0e83a114222854a6594bd27124a241ae8865224556fe288851f2aa154462c29510aa7746549ae55358a320a641a98a7b06bd56a6a7d95a8aab70e84508955b136a283aaadc3a114220e8ca0e9549141a556c11395352ade563aa9aca0d129a18d4818934d14163e3c7c481412b024deca9a8a0eaab7560c507556f942e0a6428c83a307425074aa48a0d077252b41d3839b0456093ca768955298607a41a9956f141d55265089549136a283aa9ad0cb23d1548e8019522a9970e8ca0e83a114222854ac794bd212e4e22aacca0d0c6a4cdc7c8934ca1234024a615567939628341d08a110b0a162cab38635269a3e447c78f8911b247a4848877f2a6555be115824f07460e84a0e9549141a52cca568a11074e0e6c50b956f2ab2285cab7822b049a2824127822707460e84a0e9549141a52cca568a11074e0e6c2c2858b2ace563ca7694cb142e2834a59938b02b611fc50595350d663f9c9a69003201218c49768fdf0536562aa65d11b126e282c0a28141298640240f4934d1f1e3e248f485c50b7e4c348018fdd25b6532aaaccf83231e559c80494bd298653b450a556faade143caa854c3942e48e453392eeaa9328449b3824b2af208ec1128a0b141e055449b95c12a9215f4a6194d8ab83283c505823b2a5e18947c792d0a1bb282c31286cd25a156d650981c9039656d2a8cca1307422844a8c89b5141d546650983a324de34c41d08a112ad25074ab68d6d1a3a0e9c1cd8b6b1bb231046d38d5d191e546450983a3283a0e8450881cd14ba07240e59551141e147c86e82292b82297450983a30742) (ReplayFast.packedGroup 6 0xdc9855685823a4c6ab41c4791272446ab40cfdd20660a541a9567fa55e3adc96e567d829a05447ee567b88f224e488d5679823e07cab3bca111fbe59943b191a2aceb056c0ae8fdcace749c46288c58ace31c1c3818fe2acdf0ee4877566d941608d40a392aeacd71cfc3398724a1d70a748755669a60a28d499956678efa562a990d32715564c82b32c80f10223f7ab31d6591e0a3f82b30ca1105f242d488f565f940e0e8c0199308acbb16444ad87e6acb709440f8565986da0dd451050cba196283ab2bc53f13d24d9ab2ac2b705763f72928ca1307424942b29ca0f0b861c148eb565182824902b27c9e928d1593650883a1223d493e9278a12ac9728446b7914d2b75592628c811f03d9591e506873f26b55916125822cac873834707919d1bf237eab20c24d045558fe80e94f120c245ac82c92a3182d58f6506824b2c77047c92b56398dc2073c125822ea1b7284c1d090daac6f4a0470094d127ce4ed49159635a21a4ecc89a961eac67469c5095631a476246ab17c7a30f4e3f7ab16c9372a0158ae29f8537239158a63d28920ac4f238c2318a16ac4b284c15c9623874643fe87f90e8ac430ee417c8352a46b24bc492561d8e52283aab8d39322814eeea7893bb2ae23054812961d246955c680b9234a04b556c60055d79bb222a46ed54f1978e53c45e38bc92bae409450755d78212282aa78ca15272e2f22940d281142e38b4a7895d6a03b40745035569aad255c4508556daada281ab0fce6920f1587683593b8a9f708d4a7d865f1415586e50b935924723c8ca7655e9828a57a2b0cc1472c2f12c42455615940e08d40189308ac274a8c6015611942e0a642589358ac1f1b049a6560d847654dc964560b9332263499c5609828a5792b03ca110b8621ac8ec4f639eca3d8c95e5605864a0c849845603808a45a498151c1a382285ab00c8f311e23f8aaffc4c30966247aafec15302aa2472a1dc1a3287557ee14e829929b71feca6d55f9aade51fc7f0536b8fda3e0c851536da6da4dac985548fa91e2852afbc4c309662492afac28f06c64da2af9c775268d4cde5d380e5174954bea979336abe30e841cc55ef8eca467aaf6c29907720d72aa3d547142157ae50586b7246f197c91b55e9809e5792af3d32520be0a5c4aa87e6abcb00c49815507aa0e284a961d2c31e9a4af2a2fca151fc6517c3b58fb50fbd578e50a8a0f0c524d547c993429f5b3ecc7d69326abc328344aa85911e8251c2aefd16900864c0aaeec3b92726428caa79460abb712cc245558f942a563c49794bd1eed57661dc89552a81575e4aa8a0cabab24dc87c55d3941624fc31590e6aba35724506811f0fde1fc48d684c32045573e4999384ab9b4bb40f392f0ab9709dc82f55c992aa16443f351cf8fb23eb43eb53b1941a014450684c1023e054481151979416197c81755239fbe3d0431895229f174b247c59356a0bf0a4c99253ef806a4c0a77ac09127fd43c68788a0c9ebb1df47ef4ff5941a1acc31a9286a24f46ac86b551d810a5472a97cfab26714466281923189e613c2a7cc6070c0a288aa9ccf712a7145de11a81470451418e50982c122fb0ee49355505a14654147f15351a6b24bbc1478ee91fc155168519544aa9b35946be8d8d2a9955ce24a8a149eef428c7f1876b0fbd550eaa187dea4d349a43f555978a1e13c2817ca0b0d6618948178a8b26955596041951caa433dc47b695b8a973123451055138496544aa8cca132a324cb4a7193932972548411d8235047208cc5078a0b2aca0ef41d883bb1412565c1dd83b1049608940a990191eee226c4a5893712413dde50b8519023e53b491c834d03d5565e50694b312aa55042c887e728e2463c9ae93f91ee21ad4acb8f6d26ae26bc4d690ec9edb3db47bb92b8ab8b285c28c95c4aa372724acb559f8d663f8a9a2c6b526b94e961a1834123095596a908235141652e4509951929c644949968da7077a0ec41dd81c90396506c994913d141a072c0e4820b2aca49bc6988d1d047632946288c41046a282c5079025180241ac9dc901d16d62e4490e906d1872312c62e9235277e44f460b93ad186a312462c8c73278249c49e28c8f193641dc9d293cd126e38540e68e3f22f22824105820d046608e49c98db51bb235747169345223626bc4d989ad136a379c5088d6f229a55c489f92731a5234f46a98d671af64f549ed93dd18ca31b4acf951b113624944f289732ae62824507935123b619f49a98f691ee245f43f19009023e4ce2ab9d4f30fd61fc46c1877d1b1a490c6cf85bb0b8e36b4960905116fe17ac6f08ba71bde41649d18c85192e41d48148d251a72353c6b28d771b12366c6d5913b1bbe37ac8dc551ba2f2376450b95750a3253b4a8d559f9c5a49bc8bc8d311bb2567c93787fb2146557ca8b8c8322d6325c9d19075200240a49178d25280234e4a018d511aca35dc6c794071b3e366c6d68dab20a244ec6f08ddf1bde37acaba8e0122964f9cab9559f8fd61fc42c3959f29e651848a58d832abe545c6c68c8322d6367c64b93a31b5a41d48009051205248bc6f08d25280237bc69c94031aa24f8c6b294ef1aee3834a038e011b3637ac6d5913b1bbd567e50b85192b3d4d160e695510a3e38b470a8e3f22f2314462082351416283c8128c0120d64ee480e8b6b172248748368c391896)) (q (ReplayFast.packedGroup 6 0x40cc1de91c324f549869308a16a017402cb4453dda0164f7283ad0752051405e80b8c36a7bf4ee461c5689ad124f7aab4d6891be149ce939956920b634babb8d2731a555dbe9398d28a0a336bc828576da29a28448cc86c70d8649b2ac4c9612b115daebb58241140d5dae5058733141d442e89e910aa6a34d4450b573f9e6e5cfa8dfcf31237d4a067989280aed3253444d95d4ab8308d4ae05559aab2285aa2ad455141d421628c808b210a3b541ab55cb857e0c04ae5574b891a5d2a81dd03b142d3ffe4a98ffea67f528c99f554d8a7e5532a1dd43b141554de11a823b2a6e4b42b33c7a32ccd5d9e50983b9056a4cbabb2c235047654dc967553daa7a2842acec7ab2b3955061dc9540aa9f0ee4aa7550d94be5432a59c6732965522e29b948aa83f1b7c2df941ea86f0f5414a9436a4cf285c2879266a0fb3a3483e572d809a5cb2990d32114215d8e0e5831126f5546e43a951aa4130f54186829524113c2650b8eff1e12110abb0c6dd0c3e198c96d575f8dbe171c2dd941eaebb073c80c871b0449410e8659042a0db4edc836540da81a281abadce9f1d3242d2bacc9cb13515d5e9c9932caeab26d44d257538dc22682ba8d3251fb95d3e8d49324ae9b1db44de8836ae9728542478a0b0c56250486c57499b5a4142ba3c8a721795d162c8918eae8728344a68f82ae7f5cfc50a574180a24c0ab9fd44f0c524d0ab9ec62325b558ae44d962aae732834b9c95c8ae77226c4a5903cae731decaf057378d6e4d3a965c9bb25955cd612894c4aaa718c4aa95733839a565ab98c3df07c23f72b86d70d14295cbe504929b146e459a9edd3db27b95cb609d95e4ae57418482c916b2ab630528a4ca09253628e48a457299112252ca22513b9b365a2eb458dab2275567e35b959eae4f3e447f157259d423a7ca968a06ae47445c8a58a16a37f46fc3b39346a44f35145388d46a81350249135721a33a37ec6f38deaae3f16443f5571d8cf2227c48d571b8f4a24e449257198f024282a51d4a3141d5c5e50b8455022e530ab8aca09049a4a6a81dc94b20755c4e0a081451fb959a6b348a06ae232534b87cf4112355c363158931233d5c2ea7680e901de46aab84cd5d060e356ab83cc6d1905438650b84b325da29a4b735069940e2dfc83454f7ad1253da910d22114193ffe3a28ffea2ff45fc8708a20ae0b4d6478192eeae072854313919eae0300cc8b054b9892252e2b7fca0f136a170c8eb56fd85fa14448d056fb885610b41a956f987ca50f28b0d3031fb946c628c91b0a3ff381c70491ff22c15bde63c967118f55bd6505823525c95bce0df81c314414e5e9cb862d14155bc6047930ca67f26d499f56ef9b5a37fc82896edad1237bab75c72b127a4b2ab74ca1709664d62b73ca1709664bbab72c46111c6285ab71ca1104fa4c5ab70ca0f02020414505872925915b7e8759368adbb0d645328356a62f28449898a3d262d448e13e8fe0ab571dfcad5533f94224cfc13f912314294cfe50883ab26254d0650b9341153a4cfab6dc09306b15b660249142a197432c50356d78dc226d44d556d59fda0dcc7f056d38dc2283ab68c9b525915b3e0238fe0ad9b3e149a756cb8efe4d1ab64ca0700720eac98256c7a93e5802b62c1bf03864012b61c937124d5b0612896c0abdf28547ef94192bdd5b0604981ea9ddb3bb480256b1ad62283ab5fc25720455af644589cb13555ade507810302025adab5dca070e521cb450596b9806e4c1ab5bd2c913662852b5aca0b272e4b7ab59c7290e5a4b92b58c6e124494e5e084939714295abeb52902123863f82b56d26f1a9d5aae287851f134d5aa6504929b2286021c02491aaad4f284c1d0830729c53ece3ef94bb1f663f8ab52ca0901ba022494d4ecba6123b2c98356a38a7245da9a2ca0d0e7a4d12a5ac48d296957c617c83b92be15a866148c2b037a5a7e0e28fe0ad3b0f1cb4dc09306a53b869578ee125c95a6607080e314415a5e088931aad2b3c2c7f054858e7e52129bcc09126f155d66fc93e127d24434aba8dff1c1a48ac9d9913513d6587ab49c145255d41a690e9069266e2e42b48ca132106541a835c5e90cce1634a36554d8a6e50827aeca0d12b642ec7ae90dea633284498c8a732691575e506811503464c02a77cff11fc546e650990db14de4942940d41928b1590eb2192812371590e50a92811c024f9cb2194eeaadb4a04ab695d71aaa359c6a7954ca9e353c460b8a0d1416300caad906b183e30caabad2812ae94e7694094eea7b755b49ed5227abae55b4913504fa502413a89dd56d22754edea7893b6a45f55a49175029aad240a280ed4f1203a4e7464c5273aad249ca9e3d569278d405ea789016ad1f53c48355013a03a53c480953b9a9e24ee29d3d4f12ad240749d3522da03a53c4ab4922ca73f53c480e939ea75f4074ab494f1275d4ea680e94f12ad24ea46b05073a03a53c483953a1a9e240749d0568da03a53c49ce8c92a0b353c480e9058a0c353c480e9060a0d353c480e9068a43b53c480e921ca73353c480e939918dd4efe9dd93bea77b4eec9de53aba9e255a480e93aaa7d34a049f45155a50245529dad281276948ce9409232a4574a0491553dfabae4f7a9eed5d727b94146ab69050a01755b46d9900aad17575c6ef5689abae3782894c76f22522842b43ca0701be) (q (ReplayFast.packedGroup 6 0x283ac40c53f0a6e26a2c3fd6ed1bfd5c1e6289706b0fb19cc9495479829651e2c3dd001245d61e604882ff27fd61de7ee908726f561d62c787ecb0e71de43f6587186b629141ae586f9f4e3ed49a054658a2251927b3d869185645ac9d68c150d421a7ca97586d98f207fc63d5865827208d4b1c585f8406314463d970798b25c1ab69cb6b039e30fc7f996d330be619450356d3a2d630a461592a314b6282c60a96a12e4a41645c898692da6284cc368fb1308961b6c368a17129a54bc7bf89a91ece4932c36caa90a7e61ae12694c4ada75b4c50558698d361a64a975867940e01ec1d59668ad4709340a382350a6a08c27dbcfa91f6e4d02b69ca13028e09340e785392da60892c30ca1727260ee44ad877926823ed43f4579d94264cbc537932cb0c7073c554853d2a25614e29c9512b0cb615c9d68c151426285c4a6952f0d3e3dfc7f9986514262534c2b93ad182a614cc3195d52f3a282c51a813d2c72283abcecb6b30ae4eb460a8a0b027a284c4a689272f3a24e450a986120c22e4412b96a30dc2283ac32c94d039e4a4c29f9425141e282c3728937309a2482c31c1cf155214eca89586194165c94a96942d020e4b7ac2fcfb13089617650985372a0d616e8d7957ca37746ec87758598a224a2ac29c915309a3d9c4d4585796d641a2c27cc5b18da5f6a7d8cfa51f624d02c22ca17308a283cc27894d2a5e3dfcc2b899d0dca5f14c269346b0a3164443b87f2b0af3ca479687ad132a5c42be6c0932f99613e507984526823edcc2798572682285c37298511f6a614c7bf894d2a5d614e5088a1310e20c3cc295857933a4592c29ca13234e538cc295855aede34f2c29d62f222161462998a12b09f3cf450b8f392682513c50a8535039e5bf2c26c7ab0f5a3f7ac25cfdd309302441a95847942a24bc96658458ef2285ac21c6dd0dbe3f7a961d097107221049615841929a22244905101a8624402c1fc67925b560f61cd90e8b077052c0a1909aad27282c0189692a9df0dcc43294eeb073405401e87dca19328547f0827d219160d650380df2fe15a6e28c969aa247448c85a98351fc15a7614c85192d3960de1b3808926dd60d68d592feb0674e4c3f5521b9aa6486c6a28d472fba349440096f7306341d46418c96b05f3b9c7f04ed79dae07aac16d68b1bd560ae8c89828b02b60544cf5829a16a57d41ac80891fc1609e75d9166a5f72854083845525f560969a48ecf2625608e08e9380a0eb4ee483a522fa77248ba83bd3b920ed4f169dc93c4a04f4ee481353a7a7724e9a916d3b924594ea69dc93a8b04328241de82f901264dbc81090b4b03f285427d83d325f96076ac09160b0370a648885817b02e2842c0cca112196605e4da91a2b02b2a9c4d45813839246c2c08ca151fba0404c06580f8a32022c1ab54efa9de3f82c06ca1528d646ac871580ba1964b043728a0eb01319cc39f935ca4d312c49345671ace25122c03c2fb300b0a1c992580392aa3d0449358019136252c49257ff86b20d5c9c990eb0fe14e766fb8a172ad237fcb2193e71bd64e746f3919d1c195ff612582249f1318c496d8f890d615fee27a84f92f315fe601b81c52de95fde29a9512afeb43ac14a82912cba285abf9c0932e295fc6503803728215c3e4aa970eafdf047c22657ed86ba3b241a957eb8a1a146c4d354f7936a202c4d153cf9a4a34fc90d93c91ace4f3c6bd93d31b1a4f6c6cf93e12e9253dc9ce57e9912a5cf2bf3cd771b1e4f649ed93e127d24434b0f9135276648ac7068dff2dda5d246cf941524fb49f46c15627a14648542be94d69eeb3dd441488271f655b96b7296271fc15cde50685892e6d5f96b388a0ea69b283431a86bd26995f8e61486d118555f86aaf8a0eafbf28342c8873f1f055f766a288071a8d5f6e6428c5127455c9e7a9972725a15af64d896bca6974d2c54592d0a72f4e5c50757d9941e16fc37292c8afaf162435b935cafab3fcc7f157d38dc25212be8c24d1dbf07c476f81eaa57b172c95e57cfaed64b22be6c24d03d55f2e50b811f2dd15f260aa90faa293021c8a457c7a01242e2be2c6e30dca3f7abe1d77f133d5f06a5184fb134d5efe506824b02a6431abdec093077a0d4a9dccca52ed6328a9efd3df27725eec60f53b9a77230dabddcc291856305c52d8c14af733574bbf8d5aab135624bdbc94b142d5ed650789b325915ecea0c952aaf6314ccbd7c3032a0d5eb650a862b0eda5eae9638abd233d5ea6304860f1fc55e9e29c9140af4b528c26d89a6af47224450a507f940e41fc7ee57a185124c92bcfca170a1e42fabcec94d125e249a9a1ca1526862ab496b579b8bce17a47ef57998352069451057978f524492bcac9251542246abc9c53902a608c2bc8ca09077a40828e0ca172382130414c8a7f25e55e3e7578eb925d15e36601906d141630cc61a955b182a4eb2bc5c23522a15e265068251049a54fc9ae5151a2a208a2bc3ca13078256048a05785941a3d048c757839b36367493e8d8328095e064aa90f8aeff0c4c509577d9c1648cabbdc1af036a42d2a80c9312a014f069e08c6518e15de650a89b3233d5dde50789b3293d5dd60e696409d2f3a4474b903305220ee41a957738bce17a4801505b97222dac90e502994260c34b375443941a0d941b0943528855a2650a9133144626e49a1527b9412) (ReplayFast.packedGroup 6 0x63666148c2b2d423fbcc6c593d9a7a325c6a99075317634949e88d392ad964be6c18d7d325d64ee6c4913aa3a30d741ac828b23a164e664b9074b26f45ac62d8c6cb26b0d74bf69694b2670a441a9593181265f42c97cd8d27b250549ed974927c25bb46ff8e0d245658d2c96c291264964ae4449234a7434e849175929a196468ac93c08f2589649623784711fc1648e44491f0b24343ac1a9591f9112647c4a58aa52469647e4a591f0a1ff43fc50953af8eda26c4ac852d58d66189c96a57d7afae2832bc1cd791b125e0c9d78d9ab23b60147ee591b847a4b92c8cc0892e5d645ebcd8fdf0b1a401ac8ac89b13d2644e33496c2b20b1db44979904b2231874319983eb21f0744c3051d3a3a6476ac86c30f07460e62c85c09325893dd61d1892f137a526c94185bf309a3dd295ecfdf24ff172ca0f53a7a45a4e9ca01927f1a3963365048a0d319a164443b92bcb2130e9c5105907913627a44e596d6b20b18a445a5401a802500ac81c7632d953e967d48fa522c9640650785c31ee656e2c7fc857264160f61d8983caea726d4ba95223941e26f491158fd98f2080c63d58fb839e093411258f9a8aa3f8abe9c9e92fa563cea2a98f2b1ef093411258f5951a485a792c7751e4963ce7d78fe2ad871e94b615297a06228347f18585252d629697e92f929466292a69c09529a563c61288224b1bf3054c6f8a0cb1df402481e500d937a4032a0bd1af282d637e83998deb1db163c80358eb848608c2a0bc7671126505ac74c767282d5df69f096ed2ef9639e1018fe0b1cb55247f098e39b2a0dcc6cb58e1925e1e9449356bd90165af2c6fd16b2c263dfabbecdff1bd638346fd977d2c695b566ca8d972a925b548cc58dd8eda468ac6dc7670efa4d1ac56d0093159636636086c91fc55b367c796ccb19b46bcc6658d798f2320a7abcf4d1eae4d72adec3bd2b79635648789151341634e94a9320b1a321cc3f558cfa06643bac66ca0d0b2221dc8d29738acdf5dfcb3758b7b16e3f8ab3bc6e30dca59dac57c505246145a68b498aeb19748b4a0158c991ca239c51158c78fda2a3c3f858c590023f8ac61c24504514ebe8a68d6ca7674ecc89a572b89e613dc510531da63a284a9e7c30f20c541068d69040a2f31464bbd8a16a0d32dac83457b9af7245e49e757e7a2f25f9a9ced17927393dfe7bf8b6b2e5555d68bc9574ac8745e4b215637a2f258daab6d7b922f255b2b1fcf7f16d658faa01d7b9280540765b58f7f20394f46bdc93d0a27f5ee489f501396d6404a916cb6b1efe48b29cfcb6b1efe4e7a9dcd7b91efe2dac9dc93aea0e72dac83953a196d63dfc9d0568d96d63dfcb46505996d63dfc82c506196d6418290ecb6b243945ae7bf916aa7333dfc5b59398a77f3dfc9df53bb9efe4eec6268c62a7575ee47bf8b6b27724eaa886d179221944d68bc9134b1835ee46b258bf9efe312ac5ecf7f189162eebdc8d66a27319cc49789e911221e9489c58b9a476249ac5bc77928c22a3c3f658b590ee161ca8458b3a14655f2c58c8770b1a1f9a857cfe92135476e8ed90af21d962be0209302b15b283439f98ab8b165e12c54c3c121dd629e080931ab14b4e5c96458a390ee57229d4c10f26354c761de91369e234be4788931d1e2e4be29d3cf7f2f722dac9d39403244e4ea2b1ad179276a58d2c50c8a91136576c50b589faafe5092c4ed6e51fde5802c4dc93925c962661b58fe0b12f26cc5075895adca4bcac49c5192f9562463119778b11f1644c46d1a528e1622e7bf8b6b20e645ac8129058a527226c9495889941a16444aa935cb10f1604a60539ba73641d282dd009231d5b4e505803d31093d9e49c891cac3f26ccba95885941604049a0c49f255d61a6497889112393ce608092ae9dd70a541ab4f0b9e163bac7f053319d5e3ae48af55f38afa3f8a81fc11f2891611644892349f63282c11a892f12722854a1d94caa44f489c69853bd9efe312c9de527198e649c2bbdc9e91136269aa29d4532ef64012c3ad47b0e7e1c92a93cf932a4d3ede33b813f141943ce96490f326ad618608094329eff30fc0e78c40ace731946389672b0df284c1d19124b0b73cac2c7985ab1073ae47f05709ae122844c418a1330de285c4a6952f1efe61847db977f1322599433a984d252661d41608a130a7243ba7dbca1330c2285c4a6952f1efe5c24c41986f1f6e3ec48b29845207e57cc3d4988121d157ce4a68a132be63d047ef93310a7e43a415a9874a663284c4d49711251a0c3c2999330b08b3ec47db9709140e4594bdc8a17129a54bc7bf9883142661bc0e79845309a50744d495f3155214fc7ef8fe51e7240ccb288a0b0af624dc3ed58758ef261d2b84ca132e120be479c83a1140d3ce650998613106369cc378d471f6e365c0e78c3f1f62394c79e8f39142e452c6fb932d2f3a4cbc70a87a9129a14fcb88891b2f2a54bc7998775268e61a433986770d3e282c6019341310a30ac6478c152d1e3194a2797670a6e307c80b8de71a3a38fc6198c4b102a203c62493bd1b0635bc62f93c118e2409cb3993c7193641dcbb793cb227e4f4c9ed93e127d24434b0f9135276648ac7068dff2dda5d246cf8d8d1af6359c6a98d3f1a4a41d464b984f1ece5b4c82d8b7d049a08d41175861877a61845045885a49a46bc34e87ecb0c31644c3058838dca))))) (q (q (q (ReplayFast.packedGroup 6 0x41d464b955f1905670615f984aa2275d1c448923532da6132826d0eb20993c4e50982f9073a4cbab42cfdd2afe5a12b11d6231425410e5058a07046a2854ac4849f007a46347659309059e6264b5c90431e26020488984c6ad73282c11a8139230e56d2c4cca15093e0e8c01e82b5231a41ec16759a3acaa4fba9b4c28f26d15ee67a091af223566269e98d8d33113c8e1478fe0a45b67445078a0b2b1214349168a13061e14dc0e6986b14123c8c29b81cd2b1222a41e98a15125e53141258a0d2f72281a791d733136a3c8c14c99a29e471e945038235284a5e2ca5694c5141a3edcb3d82511e4616448fd918f125e402450a918d284e13dcce490eb2b8a48e41d8839b31325c2cb5c59c9941a1644c6399c926d53f5e1d1803d0f961f44a9891a2af731e94a598920a26b163c9b5528f8b0a4afac2fd16b1fe6617cb50504f912248d29b8d16b26e230aa8aad155209e44349479067226a41e2c97ca151bce445cc97522db3a2282cac48437039a284c187853711361e945039241298a3edc128922d2521668e28681cd0a6e0ee4c248a0724825944cd1522d932a5462cd1d58133454bde1d88a20a5fb285497e8a4925ed5c26b798fe0b3a3283c50b99d12e12226cce157119412024cc8591ad2e215c26ce889e9142e67445038a1314165c24a458a0ca003170c4359320b24364849b54fbfab026592b84c89b30f95c461a996af21d63fc485187eca17b127427b83a7047e4cd2c30c13730c166468d6943e9e23285407080e31e224232ce8ca171136300cb4793df277a62fc6288c5d2782323c81390692f1a62f462c9271193641dc9398b7f1416281c11a8a131bee285c5078d832b123854ce881cf3322282c50b853f0a6e65b485e984d30ca2834b339710b3234904b2894c526ce3edc0a28251332228349489033275a1e9449099bd126628546f3986b136a26544f2898514122e4463297091c7e55646d38c6d3342325c83a97711f7e282c0a2903305c245f27dfcd3124de5e2469e93cd26e2354c9d198bb27a23efc79a96f7200248bc693922d174e18245d24fbf941a5db42c88da71b0651c47f195dd10e61b0c928924f1f7e35b4bdc59d19416281c5098a0f337e674409c978ab3a3283c50999bf1416281c11a8a172b1228348a88fb70282051494890330f4a2484499892b33a209447eb94c5039a26d44d1851f3396634450483bd33816746ac48a0f337e08d48a88fb70282051481987a5124224cc9488a1733a2285c50690330f4a66f450a9589124224ac49992912eea07342888a0912f627944c395592a320f7cb98987732963bd404890cb264262248f997ff3392428ace8c9b513ca268c4e1851f339667445068a0f0b2262248c788c9318e4dac87691db0b863e649ab59d194120ef4c35824d33815ee668e97b8b39f2e9c5d286110c2644bace6c23500625854a98832d302d63464e1873d151a43b4c68912eb3836704c8559cb8282051481983b922fa0b6415f9982b3931ef43e09590b38f1da43fa87dcb38b45b494859c393d25d4ace0c3bd2f7a43bc77b8ea92afd66fe29f8537136a2682a72c3b929ca44da9ced1ad0fd540e681c8a08a45b37dc50b8c03141634e46a7956d3182381c7048d7d11d211bc6c698d924594dc66019371141548667038e09229611c42379218a45b48b49ec941527b64e72cdec92f308166ee7f997a8b37352049739397233d642ec858a08b36f5c4c11359b598f247f463d59b398f231ecc73c1ff31cd557e63c8c7b2abe07fcb6a590f826e643acd8c3bd265d66be1de96dab35b095c96259ab8126095c96259a382820514cd19712ab7756ecb4559a198ca320cbed99a12ded66a663c8c7b2dee080c0ff9274b34f0ef4996591b834a646ac62d5691bfd64361dc82b532193efe7038e0911ce3efc5115049a35a4122a01d40314254e76ba4939cafbb35146a397dd318966963be965cb347421cc9659a1ab6645aa788c1071e21667e6018a0b141a305caad9966ad5b5ab4c60599d8062281accdcd3932dd6266c3897ed313166664f4958911221e9491a595d877a6572ccbcd951b2e66561b7837714414d06505803d2681664e17c900506b9664660b81911829663e076970aabd30b0caf45371a2d63dfc9b88c28b31b400ccc5cf41252166266cf93db2e925bb4aba5987886210bc22a9934b30b326c83b5983828a0504c25598186f253bacbfcc33317965f648f8abf12355e8e49c849f2f46248acbdd655287965e60a09822b09740ccc255977849a08bacbac08932e70de41aa505f853240cc82f984ab2e349dc6155849862e6122cb7cd4f318165b64da86e5134165ae01e96f4a073095c81c5623856a588acb4ca092b6a4234c8c5967a75a45aacb2ca13061e45f68be8a12b2c7405401e87d6b2c336546cb98e506ee0dbcb79595f85de4bfacaec08f06a5656e4908aa51249647e3d2991eb24b64947045959877a493acabd16b18b5411e8e1835321d6411acaad7130461654e39f9744b2a345ac9d151d185f242d48e8594f9b2a365caa494eea8070ef4927539da73a500cbc1968ab29b349c69c54ef90d653baca5c511142614dc1dc8091226e0b641a951ed941a3d048f6594985f24cbaca3c7af141a46bc31b9784b28b416c0f759439a9e63046bb59419e1e3c5496e58dd93626372c9fc76d308d) (ReplayFast.packedGroup 6 0x40cc3d2911b125e285488b8de7125624ccb3d8d8324a2493c6b68d1d227e5dbc69e8d53317635ec6c693d927b655d428c843507aa660aabad18d2aea024c77a986aaaeb283471f8e1514122e442c893712aea283471f8e1518ca613c64b90751a4a34e46a798c11aee50546c497492dda590c6f5968b1b365b54936873d2e8555d6aba96ed2e92367cb6a993d24d93bd60e59680b27b1cf47c1592f94165e2c7db8141028a1e9488d892f142a445c6f38139141a300cb4793df277a62fc62e93c1191e409c9388c9b20ee49cc71f8d831c2a4a44454889b338237e4698926f279a64bc1de954114122e443fd87f50f8e4dc4b7b8d1d1b4e41c4641993cb25f34c4505978b1f6e4a4444d8df90282051481987a5223624bc09c8a0d136a323c70a992f21d60a54b89957f1fce024477a94c520064dbc8008251226964be9378a0b027228346d3992eb27b5dbcc9e5113940e284c505823533a214649168a0f2b1214fc8898a152abe5624507922d142614fc8898c032d1e4f7c9de98bf18a231749e08c8f204e41a4bc698bd18b249c464d907724e62dfc50399d10a3226d471f8a0b1c2a674c6fc99d51a621e9493793cd1b4e673482f8fb7027205040a28217043a446c60a9033275a3f5c1c49541287a1f043de97132ec63bd4c944fd7941649bc6988519325e10f414a9713012207aa82fca0b33a248b45038a13141e14fcac4911333aa369c93787a51a62674c6fc823520d2146471f8c8f18a2385482f8a0f33a2323c916851918a241a4bc698bd18b2300cb4793df317e31749388c9b20ee284ccea8d31277a4f04813927324de4f345058a070a7e56248898da7339a1e94ce98df9142a14ac7908235136a38fc70a85911fae4e4c53b838907625504ae4943d0ff61ff43fa90eb2dee586c50a8a07141608d4834803133ae5824a40936d1856636475881bd24ee114c97f91232001586eabf822f3046094412582432c363f74a76900903d25d8c77a951d25fa4a1c1ab90cb26423c64a778f0f2ff13f5e50599d1245a281c5098a0f0a7e5d1cac4911333aa369c93787a51a62674c6fc8a1520d25e34c5e8235136a38fc6478c511c2a3f5c452953b21d60a3c14a95fb318e1ff43fa98d92dee675cabf822f304609441258fdd20663f9c77a8f4133925ee282fca09012609341de92c5045e5a94a9d91ad03960724875828f2bf65a043f696a10ffa1fd4b7b99d6aabf283409c824b2c7208bccdf81cb039222a444d91872abe410cabf96812066417a821ca0b0272281c11a8031290205fca169609070e3b2ac97ca0b028a05048198c032d1e4f7c9de98bf18ba4f048139271193641dc93993cd142a1464b4d998314122e4490493711a3a41c4bb78d3d1aa662ec9e8992f3182353c69c8d2520ea325c63297dab3af300cb4793df277a62fc62e93c1204e5e34c5e8c5924e2326c83b9273279a285450580312902060460a93ad22d641c46418c9720ea5dc469e8d5331764f44c9798c11a9e34e46928d1d093e0e8c15d82ceaa77283cce88c8f245a146462890692f1a62f462c8c032d1e4f7cc5f8c5d24e2326c83b8a1333aa34c49de93c1204e49cc93793cd1416281c29f95892226369cce699d3142a14ac11a8e3f2a76283c62899d1245a281c834978d317a284ccea8d31141614fcac491131b4e323c28c8c5918065a3c9ef98bf18ba49c464d9077277a4f04813927324de4f34ce699d3142a14ac79082351c7e00c4a408f1533ae283cce88c8f245a146462890692f1a62f462c8c032d1e4f7cc5f8c5d24e2326c83b8a1333aa34c49de93c1204e49cc93793cd0a7e56248898da7339a674c2958f211c7e090ccc98d6d2086347490d59d7845e675c50385192652436c82159d79a3a675ca088ef13325675e6b6921aaa7754ec50a851904862974c11984b206648241a9835d1a3a07a4b0d921b06c235b2a9dc22f03960724abf9681206648240f2835d287a347490d9239070e35b42298455065a54ea821ce8d140e0e8c15d90429faf300cb4793df277a62fc62e93c1191e409c62c9271193641dc939926f279a1e94ac499d30a7e444c50a852b1e42282c11a8519136a38fccdf996d2e1e24940e78feb2b3a08bcc1190eb0486612c01894811e2a664c6b68fd71a3a486ace6d26f0f4a5624ce98df90a7e444c50a8a07141608d483489b51c7e300c70a88a9086a66fccb6970f124a6194632959d182a31b43b993ad3342325c83a97711a7a354cc5d93d1325e63046a78d391a4a34747eb803d0f8e0e8c3e882f921025504ce6835cb3ab5624507922d142614fc8898a1533a214645058299077267540a0814533060f54ce059d5b3a2284cac48a0f245a14fc8898a15140e282ccea83b90532562429f9113142a282c28c83d707aa612c16182eb2c11675611a99d514ba608cce082c305d65822ceac22f03960724ac099c105d65822ce9c53f136a226cc40996d2522232cace8f40a3b70e8c16759cd940e22a4a3599bf1fca67343b197c49e333c7478c8a20b2973dec41b58f9941e3ebcb3b8f8b31f1557e5068a0b01160774a1693632902457c7568fe0a0bf0a541c49324b383146414c83b93382417a90dcdf918ca285488b8de71b06385462c967318da326c83b976f1a7a486cc5d93d11af636349ec93db325e55d4c6096ed1a9e5d2469c8d9f1a4a)) (q (ReplayFast.packedGroup 6 0x8d4cb485bf283e4c8404a99732ebe62b487598c721463fc4a545973a30a1154cb996b8b2d3282c09c8235114e22944f490032476645c7f295ff202a3f7449c8f389f632854505823502723ec4cb4845525f94dc6ac499d1277a281cb3d8a0f3386666450a8a131e4229dc17c8311061a4dc45048a0d0ce622a44f48a0b2a960a3c1a387a5123e24e48c6908d049a4a6aaa5ca131e420c3450583112e26281c11a958933a24ef4b3d8a0f3386666450a8a7705f24dc45048a0d0ce6226c45486e1136a56c4aa580932e2a4ac41aa94a501ba037cabf9001235a46ac01892392902402493b934eaa970c341889713046a282417c8a770dc226d4ad883850436088492480932e2a608c08b8355211a40cc1b98031233754c49905371941a19cc44d88a9141e1b844da95b113d2282c39f82352e264dc42df941f264202548cd90eb0532552c868519ba3020d541bc919b23563f8408b9238a33728345058fed006e466ca4091e52c1d4dc6bb98673114e27a4505984d2006247c7f2858b12723f74a468101202a4aba790d9d1277a59ecccc8a15141e670c44d88a7114a22a437089b52b6227a45038a131416562479084ab097e461c3d2937121d610c414a92fd29a6283c9de967b338622a4ce8999926e20a548758f210f4a226c50a86e1136a56c48c38a4f114e22944f48a0714265624a8a84c10f4a293c5079589318e661ca0f80953159545650483bd2a29534ea6984c10f4a283cac498c7330e16fca0f920f012a3fc47c5976b2951534e50483bd1f63282450a8a0b046a04e412999692d4a46349b18fb1093a3c6c48f969924761c84a69972ea953282ca128a5d313e5ae4b2480311da23b349855515941608d409c821b044265a4b529381020e068c7d892e7123e00c4a8a923ab15b086c11081eab30f1e9491d99170f8a57fa9b8d9d11e4259ec9de9999142a281c9b899d1277a59ecccc8f21149e281c50799c3113622a450a86e1136a56c48c284552d72086c1109262a6e3283cce1889b141e1b844da95b11152461422a8a0b2d72509452e808b301e3b54b244f21b3a24ef4b3d9999142a283cce186e1136a22a4ad889e9140e284c5059589141a19cc3d2891f1272463479090eb08620a3c14a829925f2552c0808a09077a423412693709e4367449de967b3332283cac48a0d0ce627a45038f210f4a247c50a86e1136a56c450999872f7a2822cc3c7a5141a19cc50799c3113622a437089b52b625624bb9873f330e283c4f48a0d0dc2670cbb9966b0e4e2294453873f125619cc4da889b115256c4ac483b92fda0d4c04a941f2006162cc5698091f0646aca5486d927e6472acc3d54b2fbe16448c790092472661c9c983bd3119661e1ae932d24a2661c43890011fda54f47f14f21a77a2834339967b141e670cce89999142a22a437089b52b6227a45038a1314165624790908521d610c4147829505324bf478e87a5123e24e48c692f90202552c50483bd1e22086c9b85085a77a283cce886e1136a56c450990852f7a28229b8ca092d4a5abc8158fe1011e01047ee554b8f4a28343399773318e5f7c2c887c521465d7ca465053a0a64142842d3bd141a19ccce8967b3332285450799c3113622a437089b52b6227a45038a0b2b121cfc111821b044242143d2891f12721644c44918f2ff2552ab3dd9d1277a281c509830f2cf614345078a0b2b124dc450a957514120ef44da969d09821e94bde809304ae10c49b7971125fa13ec800569da77a27a450789b5142655d450483bd140e4dc4ce8830f2cf614345059589141a19cc3d2891f12724634b4e97bd012643ac218828f26de5abcc0f908d200209448a191ad26d555d65038a131416522caba55998f825662ce4ca0b081a1054b9ad2dd146a4b7aa78d4f1317955d6aba8a0b1426281c9b88a152e6a42f418787a533a24ef4b3d850d141e5624506873f3392170c2df8a9313d247ec9489773200608d42c59007310e07347c187cf0f921f147f19119284e45947d299cb318d6726506873f1416285485e830f0f4a59ec2868a0f2b1226d44f491fb252224cc4c58235039a4464a13932133965f7c9b099c8b3970734187850d2bda0dbc9428243339608c2ce4ca0d0b22622449599c923e643acb6f835d272651c48829538b3070ee4a9a578daf1a62f2abaca0b1426281c9de867329162832b9ac537142555b63e298c6a6e366649de520fa83e5d7c04a90a3318e5ffc875832b06a64c849c98865241e1faac56d589098262b4a61567bab1222a41e98a15125e1e94cad592fa11a5cbac86c5373219444e1878537280541a680199c2a45b22a41e999c2ada7282c11a81412da54ef6ce88c032d1e4f7c9de98bf18a231749e08a0f1b06282cac48e15191e409c9168e3f136a14645038b7f20d25e34c5e8c5924e2326c83b92731426444cbc58fb70272283460a93ad0f4a446c4978a151bce445cc978ac31b4e672c698926f279a59ec9c983bd2a8228245c887fb0fea1f1c2c893712b925bdc68e907119065dbc64b8d3d20ea354c69298bb1a724f44ab68df91196233c4d1918f039e5cd2b3dca0b1426281c889978b33a214649169589141e31445bf90692f1a62f462c8c03027230549d6992f339634c4b4793df277a62fc62e93c1191e409c9388c9b20ee49cc93793cd1b4e27947db8141028a) (q (ReplayFast.packedGroup 6 0x488e2df9222a9d30914a745a5da8de3d4ad2dd39728655c0e4da91469f671db44d89a051f6615eca0c9702b4b35c9c45a57ad937a5eb2d2bd55504614b46507862525a23e3c9b25a55ae4e4b5a980ceef26015eb650a893f2f59694ed03966eb4a31b844da9a26afdf1464bf752bba5762a5c95c57ef85325fbad27ca15127e188444c90d8b49b285cb73c11f2dcd692e0a985390915690e0d88fe09e0f3c1cd21509384ae424ad24ca15348f24c4448919eb48b117c22d8a20b4873bf497957558dc25d5283dcfe120f6012c1765a4183a606140c4908aad7b1b84b5e5a3f84ae431a82ed36525a23d4c82e55c3942e37e488b95c2b47b4cf45115a3b83a24e3295ec41325e1422684492bcb45f055cd175a3988ca4baad1bc25722a968d6ab5902532fd4146504805304ae4142d19c1152dcd53d650982c129e968c6b8199e4a2ab143c08f81eaacf3143cb3c556ba0da65fcab598bcad97429cb655149941203748a4505194120f1cc8557839b065e0ca0a968b20a24552d17c14f1fb968b61dc8398b4575dfc8be554f8ff6553ac5cc7a5125e2224c5c5a299142599ad13c9a515822682d12c7fb1176631ad11ca0904ae024c1de96aeb443320c83b59c5a4766712d0fd3631fc165eecbd8fdcb43b22a448d543daede50f2d0dc92f0f4a656ad0cc7210e46246ad0bc03d07464c1ad0ac811101e48ecd085a0f9022203c91d9a0eb4270e6c1d8979cb42326644c9891ab41f26644c99290b41b3a6c74c8e9d2b69682e6a998baa09f1e94827596bb2d6282ad04d4812d6a5f3ad03c539142568163b687d6b25b0afcc9654019a6249bca005a038f4a54ead00ca1307360ecc99659ff873653b2bb3c3a32ecd67f6c938fdcb3f7425c363924ab3f3249488d8675200567de1de979c9e334aaccf25079811e4dba886d10d20f1535650694d50b123c62bdcd0a32f715b6e18796dab3eb4deca0d52ff8f461e9c97f516390ee458acf9c9bd31fd67c63c088772cb9476e24b91dab3df319480e51db807a476acf6d0eb0f025ef2c5bd0a3316d67ae875883f06b95b6e1de96dab3d3432c8f458ff8b8663facf3d1dd1ee24c82cf2d5911f664592cf1d6f128355c261b99708b3c3428ca3085872151677e6cd9050b3bb24ec46d92ccacf7283439f967ab3b7051cbc559d9aee234f2778cd9d20a1486e0e9937eaf7316243f655fba1da4442a67c857299d54ee85195090b1255f2a95d47b2a553c3e49c8497092a4b348cf8f8d1f6553be04a835a9e333d649a756db8a225b6a97fcfdf28b6188c8cf505d9f1e425a837d06f20b96366b5a92c8b1af1444c2459a1b342635acebcba72f522e92947c6bd0d7e288a7abca09141a3d5c947561b912663a2c94d21d275950f669e8fd79aa662facdbc319063666dab22c1392c89417e01e83a3261167363d490feb3ab283c36e900cb3a75b1485a570986f20dbcb84555fa1d64daa89ac77b2b3964f66c78d9eadab011c8d5564387364c42bedcc29038230aac2fd06524de65baa0bc679282e48eacd0cc653342617cbed5971b2e230a285bd713216d630650983b9226d4f462c2935ca953285ca548a06a9cb284c52f94e4a20307547499100b223227c36e9910a4e7284c29c9624a78b4f149395027a04e49ca9e3d3c5278d419e81393c6a21b4434833506fa21a41bac5dd8bb27a13bd6c5d8d7cb17f62ec6bd5017a02e62fa9efd3df317d41de64e9076b17b30d4c5e58d18e8a6342c3bd57f30ed6566cac8a12b28f252cca34fbf9f7e284ab3bcaa72ced6406c808a10afff5b74bff5523af8a548a7c0cf8114255ebebd78a12a003400450859a7b34e284ac6ed8dd1421649ec938a08b07b60f450958fb8dc263eac8ac94b3229636e44698daa5ab4b5450553afa75e2842c74c80931d15a8e0e696a2b127624c50b585b9e52616abfcd7f914155ec6bd88a12b013602450656df8a7e4492bd3d7a714255cfe79d973ea3e70d9c28c82f90772022c14c835ea37f3cb48df578984965e22940cf2d2501672e1e8813d092a576a8fdc7a90591450e45483f2a227444c509590f87c2643a85ec5292179607e9c98ea92281601e1389806aaa71964aa955cb87aa572a86bd0d7142d41ae3d3906aab3b203cace543785f650da822d39720895e0ebc1964a9e173b54785522f806e037c0d3804725c53c86790922ead3b1c9c876549b8742526aabad1a521453c46c5892bca10b2824b4c929aadb3282406f96d8a983160ca60553d8c46583acddcba7174a66eca964f8186060e84a714f859f0a3e02c64d8c91c114a969529438a01b4034507588d83a2074cb2a53f3827604dc7ee568dad1a48bac92d9251c0d483e0f58ec703e55456509830f334d41d6641939ab09f3194c27501da03a41d292cc1cd049a4962a69c6fd1fc5583e50a892f0eda467ab8ac3a12106538aaa5c7d30f72446a8cac6c7232965ce3fd85890fe565a616e82df25893ec68b59070a6e309340e694c49e433144b46567b8b16463a9dec53727794556b768deb1bfe37ec7068e0b245645529dec1cd30d56746ac48a0f33a24ef45098a072cf6670cccc89b50dc227a4ad888a9114a226c50a8f2114ee4dc425584bf230e1e947d899d126e2284c79082f9061a0c4453b93bd2cf6666450a8a0f3386281c26087a5149e226c4548a0f0dc226d4ad88a0b2b12) (ReplayFast.packedGroup 6 0x68c2787ca0b283a1db411a8f0f202a4abc9cb960eb67f24bc3eb54939fbe162ca495b3da7260ba486f54e7a35a1644a7392c4a02f405c61493df2d1e300c6008a5918555ac680c815eb567285c28d89ccab9b0374ae64f8da9763e32cf2c3a333c93ece7d98a149eeb3dd450852ffa5fe2852d6ec7a535b969ce4f49a72b2f740cccbd501da0b24072c8bd23b322d416682c9ab2a5a34b4450557b99e6e5ee2b65cf312d9566de53c99b6b20b26f4c82561dac3a5ac2be8d7d114296abe24a9aaeb47f68fc5065a85b50a2832d6cdad914116b3ed678a0ca133223484c5ab785826adabf7c4c12fdd685ed0b8a06b427684c509505fa0be281aceed9dd1429476e15c91dab1ff63fc50859f3b3e62842bd1c4972f45640e4049902b20f202cc835b3bab121322cc9c9a715762682880c31703ae547295dd2bb1411543e161950eb453203cd14527f901a49fa747ce8f2201469ed2191a6b5c76b8cd1a556baad65e3297bd2f7332545be7968f33139645bad9cce9d1d325a82d9bcea31d3e5a82d9ac51906a96a4e50b9a9324cd6cce8d28f6d0e221c749ab5b31a012061c9a75b2f8f8e3472d96ca0d027258f2d95c25103d5521e4a29486a17f56244a58a170a3242fad94d42d2e696c9eabf9512b64b252cc705b23942e14648c358b9929662e2d90c5170a165e62d8fd0b530e15a6e875877d0ef65a6c50b56d18c3e5b42a93ca0f142a18a4be294192a4e4d0ad8ecff12322462c7f194a32b21573650b91ab2b9a435cd8dc28f022e4232d8cc2bf058655fc15f95812e26608ad8bc9370cbe446a76cc89135c93aae77c8eab1db15e4650480932f216c56448961ea85f50bc505549d942a222c4d9949c9daf3b6c76b58f5b1ea4a5ac6fd8df32cd60be92b9af1305d6c4e4aa96c2b6233d4cd6252ed942e4bc452892ecb61f284c1259aff046a5e4c1629b0d858e55facedc53933b56c2ea0d97b0aa371d04a8d5b0980623b2ad7dd70b35f56c1e36891bcb60b3b3476181ec9d933b5476481ecb6074e4cbce5b0184fa4bf2d7fca130a72541ad7ec6e11366269ac52ca15219601ec8d598a4b12f284c03b989728365ec44d3598faafe4ac2b4ac419020e105498b98252d295c2eb85998f01ce46aad7dd7f1281a46aad7cca130a726be2b0cc3d10a720b04b0c5af9858262a2c59c95531656bde50883a100ee4d22d7ad57f04496bce2c7895521bd6bc692b8eb120456bbe84681fd2d316bb652992e8a62b0d9c98a565facbe3f72d1ada352f196bae50a862b13665172d74c6e11366268ad73ca0f0dc2283c31587292eed5d3eba78fdcad63432cb5857d18c5626cc96b4f0193d259aaacac6692b294f666c793d927b64f849f4910d276648ac7068dff2dda5d248a68d9ea447488c50758a9b152284a810ca09077a0c3c12697bd2db6024c8108f012fa23f82d72c92f238d6b8ecbf92a32f19659e60a8a0d141630049519966b0a3256cc285ae1a1d61e041ab5adf9412038c1db929aaf0714cc5095a75942e69d47f053e79b065054ba48df9142e379cb768dff142a4f9c88b9782b5bb400c49b9780ada31ca4b685a33942e3f848d59a32b5b73674b455ad984ae4522d6bd0cb2da35b445075225a44a283ad6ad42d24ad6b4e8d687e6aef318acbbc5ad180f659a2b84c3772e116b3e0d1811324ad568ead18a08a44b1b843949224b59b01dcb34552b8dc23f7ca0c86232a556b2e39c874124956b268c29239141a4024a955ac79412024c12b9a912d5d6b16a4f95271fc56b0e50789bd2fb25062d60ca0707563b2a85bd4c503ae42da769ced31d8a0d62d31ca0d0272698ad1ad3b7141a305c60f9a34a16f08d485b5abfa01207aad5ec51906bd6aee819969ab57324e449b92dcb22f46bcc8b593fb27e2852d5bc7a930d14c068d6859126016ad69cb976b202a1a249575ab3b0ae4edc60f997f309d646ec8d8a0ab563285c14a83e531256abe49c90d8b55b15ecb325aab852a5a6ad29ca132efe0e8cd2956359c1a48acb1a5aa99416196c8175aa78dbe4b02d52d0cb00ee4c829f8d3f111e96a8e50581a7006e66e27b4cf691ede4c82cf2c87107426792d50d03324d554ce3119532b53f58bcc744f8da33e4b347c69214b53b5dfcd295a9ba3a6170c9ab5a9985f2669ac8cca0901ba6462c64d8c91c0d66b6504808d33596a5e8949164ae6b5cd45055a959a3a5002bb4c9e92ed158d64f49634b52722a41e9960ea5d70bd49755a438752281a84cc77d28b15a866148c2b2d42282c9518a0d2132690ad48c1132515620ea408ee131056a3e2428481351b284c1d082f922496a063d2894b35016a2e85a9316b513073cbfe5a8786b24e4c3f34edd9dba3b9c0f65a85834e012c8b85a83aafe5ff2d40c78110ee1f9ad3fca1728d64612ad3c49d2b4d69f62958531144169ee3d28939092a6002d3cca0f13664d52d3bc24d2afe5312d1ed2553479694e50983bd2f39586624a9618a37f61348df8fdeb4cb69941608a12af5b5eb450a5a6d927e6812d32c9e934ca283cd3688a92ea6694c5095a6db4ca283c4f492ad34da6942d3ad1ab051a4bc2d39d003322569c608f9246b4df284c29994f4a2b71e948ad5301a602408ad36da07345569ae4458a16b25b0c34c965a6981224552d33d13f27a56996509853332c9698ebcc9256b4c304f4d2fd42d0341)))) (q (q (ReplayFast.packedGroup 6 0xb141639163247e4ac45045225a6e6272c44d8a07046a4dccda58a0d0e3e1c8c0a397c3133e284ca8396a7058a0b1c8b1998f14114dceda587170e424dcc50b8a13244a14e41608f5d24a2281a7aeca0d27260ef450485e90bce16447ae5373a6e64896509853932214dce9b98a12ad6f09f418f9ad0b023281cb0a966901ba604283cc2fd13414dceda58a0d26e644e450a5373a6e628241de82f9058e0b14adf9b4b141a12541e89139306e4644c0890b520f14dce3d48a13140e0b0416282c726e661e4a0d53738e2e1c84da58a0d0b22284c29c8a0724a24e4cadf8e932272283450a849512aa60447f79470ab7f1c7c3898147140e08d401b97f11d72284c1d095bf219601dc9b9941b2d6e4b9c0bc92252ae54dce5038037046a5fc450983a1141e56fc86585391d723abcc1a8a090e3e1c4c391814735fe5ebcb04830721063fa4b5b979b02f24dccab95169858e45a2dafd41936bb26cccc95b5b87426b42daac2c7058a6d54a0d5b59a3226c02dabc04720556d5608d8f64ae5b0b1cb965b538572692aac7d79925b9675650982b930dd6a6e7c08a06aef324fcbbc5911942643fc1d08a06b6976d2c50b8723322208840e681c90396283c509941b33962854d4d9911141e07341109b4b142e072c0e487230e261c7c509941b339628544d994212efe40dc407912514125e6cd2199d5140e170cc3787a52b1d6a6e5089a9b1122587ad4dc1cb0392284ca0d82212efe541c5035911b22214e45095911a84a281ada5db4b0a6a0734a128a06b6a30fbc84d5b0f94260b04c605b4b9136284cda59b0f1412281ca1281c90396506c11a85e9141e6d4450a84950e3e1c84391814721fe690c1d08a1134a2472455c907d2cde5dfc4e390ef1296644487588c921824b6ca1d93970c3a5a4cabf929f0f4a4c94aee82731fde532ac88d3931296283c38f87130f4a6444ae787f135365772d87db4b141e092c5098723028e6c3c118937d0396506c1de914121de2844bbf9a50b61f08d45034f659fba4a7cc535b51b6a23d94bbf8723361e284440798b8b6a3222c391961f141d6c3ed878a06b69f11a410290ceb69b068c0838178b69714e4509557b8ff655ead85db0b1425606e875981aa24f285c1e89126b6932854315893128b96d1e99390cb26116d165039333260a4054bb25b43926254dada0ca0d129a40c2d18d71324813c3eb3e90faa08b6b9c31597272fa1562eb17958aa0ab226c4a5891a9edf3cb479490479136252cb185a9d8876408abbcd77914295d664e59759154e267aaf1d57f2a2551b6333946cac371ebcb0d5b01942a3f848d59b00a59f282ca3792ceb12f27a48019594a9331464c255689941a16444ad90baa25725648955751b426281a808d1ad0b22575ac8eca15092a4642d68ca07211a6b447f0581fa35a607c3f357cf8a5a5492895c87d225558ee50684b32c756a3e875878130e154961dd92b49f4328447d082f914253e867d086690ce628345058fb7092a4c4c5088a132a4a284c17c83a12ade6a3c3348a0b092a3edc3398a0d294613f453184ff141e1b84be78a1307765e72be7da132f325cd49cb81072cc23f8486580772f9e6472a92c3a12bf13e86d478a10a627282c08381a32e696a3e50983a105f219a450584951f6e19cc50681a7341a5cd4d478101262619a45058fb7092a19cc50681a714260be41d08a0f341a08f411f80371222242c48c8aa52946672437094473412432c7af911f24763e848dc939307720eec3f890050ffa129ca925313a62640441dd979ca023040411e823f14260be424a9005094e404403b8327283646e4aef83412ea14c4e1d0964d262601dc13b941b2bbe3f72808c3a126321064a928ebb2cd16476505849525ba4b9420181010062506cc8e507dacca5d4a881c5bb0b8e4b02d9fca170532503a944c13d2bb5637ec2b98deac7f58fc7bf8a0ab66b0a64d9a51339e7a3cec99b99d71411677650983d9142a1db445489b107c6285ccee83ef09da13acbc1913325126cfc3d4941b1fce42647ef9a4f14164e2c881907d13ce278c9bd8a150eda26c4cee90cb00ee6374507901110da188c3939688a0fb26c404889ab20fa4c344e389c32196283c80898dd0e4e484ad9fd1330f4a6cfa944d2891fca46a427684eb26f54a267f291a922660f6450a876d13620f8c50b84eb11525e0c8658077141e6374944973f234e4494a71979d0f520ef450494990b1a67cc85190a8a2670fbc1f683d9142a1db44d883e3142e13b427284eb11525e0c4c9880b133a263483191331fca46a49bd90cb312e3af450795e32f5a5264d4e83bd208e4c72899d783101e20444c983d9142a0f8c50b84ed2cca693c50598b927155266bc184ed07b20f8c50b8fe52352283cbd68a0b27163af486584eb20c61e9c50a876d136213944548a090b1a17a4a4c906307de0fb41f183d927264dd4823932ca93342a43fb90a31ef246948ef873b0e86526443791329ef33de47b792baa08f411c2418473016e02e41508ee1255e41548225b3fb67e0f6450a84ed09d65e0c892941d07426374865809126196cfe2759783367e0fbc1f68fdd1fca0f6450a83e3142e13b4bc18993102259944079a4f141662e49c55b3fa24a0e8ca0e83d9142a1db4d9f83a107b228544d8928307460fb4454941d0eda5644b3a8f0f126e) (q (ReplayFast.packedGroup 6 0x122488d5201a02a18ac900953126a9534e7e28fb51fa23e4ca699212a97b26ccd648fd90eda18ac44888b5297a6814aa18fb51f9e3e4c7f185c332953f3e3b689b30c56224445a9ac91f9e432c5038fd5288a3eec9418a12a88b4804ad44fd593663f543b6862b112222d47da9ac91f9e170c7f188ef1f8a288c3b689b30c56224445a8fb52b263f8a7ecc89113ca26ac4d08fd9246a511449390f92f065f245064fd5a7fa3f54ae74fcf9f8a20dc37c8fcf1f7642aad64dac9101e2044921889112621e9449089b30c5643843b688b51f7a54044f28991241a5ecc7e891d329ae550c2bd886d103a42b4b3257b3b592203c40888910f4a26cc315950113225ecc2e19354af67203cd64881111221e94a809243126226444d990e10eda427c31588b52f6618ac40e9354af6755149228f872f654386bbf9ac921c21e9440788112486224449889212a022644509853f140e2794906862b136661bca0183a3249e28249c9920b12aa283499493672ed608d4a9b92072c1a5704bbb8f531f36432c410881d10323f8cda288b51fa23ed498f8a22a1c36b2444889e924bd6b26d038a07127e6b2444589b30c561db445a8a1321c2690c40783a307425be48ec910f0af615f4be2944f1ef669e2870dac91116284cbbf862b1366438449f876d116a236c46e900d0e521cc43979063334e43fc9968a090f520b1c16293932f022824bbf906324266c9cbe35781aa8643b4d9397c6a01b5dfcd6490e1127e222c4d9862b0eda22d4b7c8a13140e669c504900d20d615ecbc08a0d33b6574a806d0e1359224fc44589b30c561db445a96f9101e5994be2900caf8f256450685912cba1d1446090f0adf31db449f85c3103a513c2be910eaf035e04315815335125ed2bc0d91535914386bbf8a1305724492d64dac924e6281ad64dac9340e203c49f8a0721c2073c4c897c5132e1e9ca899781141943863b6893f340e285c509880f2efe204431590e1058a0a541f296f921fe690c887857b2cca693c20d97c7141a5384bd990090a3248e2870da0735924384d649a6d2cea681c31589b3218626cc2e1960d22a1430e408880f29c2284c49f99db22a25dacb0695c12186207482b50e1941a5f1c7f295e2af8f285c3b6893f102218ac4d996652832693c45a83d108ae5f1c8705a6db40e5dfcd648a130eda24fcd368a09142e203c408862b13663a34aa9858d0af61e9c88794d7213e469c40e87f52a0a3a34af15505941a5384a828a0d33b64b52a82d5050a3255fc04893552a425f94b2d5553b40e5dfcd64876d127e285c40788110c5626ccb329419349e22d41e884572aa621c440e91252c1a3ddc8fa8a0caaa71e94d03955321fe5dfca83876d127e443c2be89b32cca2044a0c90b90c56589c92d91d91ef669e2aa9c9b3142e681cd64966510225064d2783d121721db449f862b116a115c40787a92c4e170cb0691f5141a3ddea7090c12012454423d90d6a3eb3a34af150b98eda24fc31588b51f0e42e2d36dac9340e285c4058a13101e5dfc408862b13660ef4a0190ef2f3a1ea416382c5348624fc3b6909f34da281c2bd92512cca5064be28fe9116a3f74047936f23ea3ddcaa98f93141a48040a995a0b593681c509977f0c5626cc37087291122281cd648a09334e694c81b9a430f5224fc3b6909f2a8622d43fa9ac4b593681cbbf8a0720c62244408880f28de1b8450b8a130c5626cccea893f0eda41ac86c88b52f660f4422b90091f0e435c8709589141a1cfc2c897d70a326b2487590df367a469c93587a91eee18ac39489b30dc2527aab9d6f71fda61b47f057af941a161435b908eabe7282caf994fcad4f202cb538a10b2072274c814f5d941a495c51d90f4b4073b1476881ecb14b48fc27856b78cd2197c80c97fd1419604632f90190cd22834125822eb23b252c8d78920a66b08e499a5ad1828a5e2adaec89136b953f6505865f2b3e53f28c5ca13077a3c4aadfc28f06c60d5abc3d82f022a3f82b0fca1107425982bd3c24d32156d7e0ea98a6b537051cd4d8fe50bd22824503823526e7284c29c92b126fa072c912d41b2d216a6ed4d9225142e4dcc38f8723141e6d7c5038235142614e40a38fe70bce28249be941b2f4e587cb485b5fb6be285424a83d11426281c1d097873536489450b93732b7e6d2c506871f0e421c8c8c58a1335a222441808305140e0e849128a172b7e1c7c3898a15323a5dcc50498112d6e6292d68ca13140e08d429c814735fe0b14163957f25625dcc504518bb326528c4d9918b36b23a847f7895535a2282443b97df3405587e01895e501925042bc3da9b244a285c3918a072f0e179c50985392c325a9c50a94192c3e283abc3ca07046a2824bc3853914255e1e0a392b10392072cbc35a9b8a6a6a6c2f48a092d46281ad4dda9b244a285c1f18535039a143c7ae93732b7e6d2c506871f0e261c8450396a31412179c2c8887714265ebc18187a92e664684a518a152ae628545078a130606281c1f1881521ee549ca958fe90c464972ab9d573142a283c5098303140e0f8c7998fe90c464e54a93925caae73f7c3bd9458a4bb4024d8597772686559485196e524d249727aeca07244a285c29a96a3039a143c50485e90bce50645098a1506064682912d2250a72284a912d225140e4dccda58235141a051c5098f812f5e) (ReplayFast.packedGroup 6 0xd8c78299d1142145de0a391509e87283460a92a325f13e36b399984a21f1e9c504858d142a1db411a8147221e3e343ef8f43234a09441189177141e073c38c870d0e865bac2e19228b33b1ca4cce8a0aa69f3e447c3934eb2a7654c5065b6b9426690ca7156d5a35a0bac86f502b9412114c22a908d077a40acb5296d4b6d3128c2578a20b6cf28541e8918cb6cb3ab475892e4b1bf637c9d15b6381163b1c0f84ee79dce2832db0c673129a249ac13d82705d964ce3f29800acf364d49785891b12228529e7d3cf142552c650786df29613c0e5068a1724ce5e7c7819678a797285c146845325d94f269e493cb244e34f2c28c78130a1421e7ee908732654e56c2b93aca4bb1e94a9d552b8f4a5422962c05307824b12a93c30f2f79694e20784192e695afe506811f2d7d56867518e9d35162842cd0d9a1327142e6509941b24d53bf677e8f0506b94be660f997eab6f284cb2a83a3224948a68e9900ea7ff381c8ce83fb1429591e5089005262d5a5e1eb9696b68f28448b28871368d6516d78935124ad657e7518e9d32bd5ede14797b6ac8b0734b225495a92a6512cf6c30f33d944561e99732b0370b047fcc9e9113661f2862c243049e2882bd5d7ab142967decfb8a12ae8b14e481b59ff874e67fa96ada4d25da48e480492d4b1e3164443e895f21bd5b9e1b89abca973285c28c83d121fe669cbce8a09077653b4a5c96e7058228242c893930f523ddc50b83d131e21cfc4aa87e72b365d12c78d39305820b1c16287a91eee285c1e8957f12aa1f9c87592ed08f6566cc7890c4a973285c1dd94ed058216449c982b9058e0b143d48f770a320f4451094b91ff2696425190eb051e0d34c0d92ef0fce1ff43fb87fb0fea402408f811d022e257c88a941b141e47d481a964704a21cf4ced92552afe5d8c9ff8a0b2a3a596c11590cb2fca081cbb5820923ae48a49cb862b2b6e4be28fac1c70d76282a7bbc67333b6197c50557f394120ef4bf95909af3a6804c845521a60e3b2cc4152d5ab125d12a82cc71190d3b5639e87451445666e698926f33353b1e7638ed506b1554e6148c2b0d8a1b2c51150c392aa5d12d36c3b506c261c2ae9c9e92ba56c7e17c9b1ea9c344a4a6355d3a4765ecad4ec43735395f1e28897ccaf03022ca16595fa16a09e4caf593f942a26c4c9f51b1a3625a02822ca15141e26cc505893136921ca4822500d8a3e14444d34ee78226068c7ae57878f4a6782988c3b1262159e608f9af12cf2455476397869dc73b8c77392dcb4f3047c8aa81eb0a3e267ab7cc9e930d14c7e50786e124055dde3b58fe29ecf22a423a8f66a807562448d50ada35a56243519022b3df3144cf752b7a56e2822bd9d1af20a947461dc91d0af4b147cbd250e1b05e512287cd86d337550ee505849f287549d6c3692752ded50eea1d8a0a9f7726b44e29550a88b19cc4a6891aa87750eca1a90b5007652027ead0a71fbe1df49a387bd318d5d16ba28a0cb2976bc47f04fcf89f64272b4bc0ff2d2d681624995daa96f205ca5b5ad7914e400c87b94b6ac0b528c27d9992ab5313ec17e851109e1553613b992ca8ff284417c947ea03b068ca40539bac7e31449d198572ad6613c507939b203a63f4b7b8ff32d4160161399804a4c3047c93053a981fe4ea2966d12904fe4b32963c93f258d5ed65078729244549de6158c2918f231ecc7e870724ed3e6e50884fb2bf14c56508807b26293ef67f0942d006e5bd2ac6d58d142d3f46894992cb0b30464c2c5593822e4bbaa69d00902323f747f3946f1fbe429c8605573b1fa55cab1acdff27c658d27dac5192d0168fe5068157009a68fad2cca170946113c9764fc7940e282c74c8e9d006e620cbf85537a3565b94c234fc58f5243fab29d3932f393eae50b8fe1230e0a3c50a92f113622244b72993ea37f47747b891d8b08356448b288631fc569be509830f34dd4276286909ca13f252c4aa8a17141a0a5485f5881941216448ee5a99b532284aa5eca13136618acd64876d112222d4a5e81cf0dc21b943719881140e613484f8a0d308246fca5e86e10dca1b8cc2689b30c566b243b68891116a073cc409841140e427c3b689b30c56224445a8fab21d62834b079ac92ca63f1492082272ed65d94a9b8fc734b146fe8df857b248a5d94438915121fe122489e58418a7214fcc344fc584a228343b68fc536826104cf2848921fd3f1650b8457227a5d3650b83d108fe4bb2b29c76d136618ac44888b5359208aca62976b2eca560ca9b95f31f8f1ad47e385c32ca65bfc7bd974d2642484c3e1925112a6550284fc6e10dca1b8cc2681cf0eda26cc3158891116a6b241259853124261a429f96572ffa5d942bd97c5237e3fac45b967d142e3f660489a70b1036134448960f0cd6197c80c91bf141a43ac12582251426614c29f98812f2a147c45d9589142e115c08f92f2a97b1e94a5e52018606509aa5ec9b3140e52f4438886f10da4804a5e89b335923f643b68891213e1db431588b51f8a3ed4a6995930c56170c9aa55939fc623bcac99212a403535ca6c9201142626ccd648a071fb21db43158891116a3f447c98fbd1f2640544489ac90c563e5c37e8f9b1fc63eaca2c97b52446490abdadb432a625ed27deca2311da3ef47f185c31ef64c84aa68a07202a5834ad496052c3a6b5ca8391510d06))) (q (ReplayFast.packedGroup 6 0x1e94dd05787af0e1ea4a0d937b012267a4a31870712965772bc3ca131fd257bcbc190ff074e0eec9c98a11136a67743739783061e252c3d299152f0e583cdd08a0b293e44649bd813d2ed65e647bd5095af3a49ac85c83a7058e52449bd908b012249948659095016e0964a3196d12e963c6c5059799027a5aca7bdc0b729015d2e4da8939355e5d2c86c8a0b2e561ca4123920303f65122dd0da43272628444da86e71fd244ac187894b33c2170cdd096d126aa1facc638a0b1ef646b4875943f23be44a4ba755ef94260c3cbd8949137394686508931b272e144450786e12c5e5e0c89590a7234213c450a94a32bde4d0c49e88fd11be2374c63969d358951eecf18a09140e284c2f385e9214e51ecbcd962f34522844bd89a2914221df4bc1830f0a2252448d08a152502264cd92547bb3c62824cf685e70bd2429c50790c13696282a8dfc7bd237d67b6cf18a090bce17a48538a07152e2834cf6859128f64a2c4f48a0d328e5112945d7830f4668a4cd28a1127264942a3dca0d152e179cbcd947b2d1167b6509830f0772606c95399652f0661f2c2cd85914216ea6989908cb4df428caa1585986c65b8a952ca13077a4942cf1d9e314224a94c2c8a0d12b669bcbc180930a226ea4509931d061e0ef4cf687a929225e74d148a0f136a4a2c7f396f128f6432ccae96c1141a68a4a3d895b201210fc8bd56c1a11607bcb60824904b6642485d9689235a459c0588a06b213432c506947b141e26d4370979d14265e0c7ef8a070b1e677405b80b926ba4dac27887071e364d54adc9909272e282c8fa848f25c14a2ed378a132f064c74a48851133da6164506895b3752506c9458511023a5f32945d28b2012226c99c528b8a225f328bdd17b32a62834503858f01624a2c8c7595d877a2844cae835f10162164990528b84a26e027b2d4791ec9678ed379783140e284cd4cc3a135316166d378a13077a61648dc8a06b0b314440499a6f14265e0c98e9491061e6164cf190cb28364a2c1de979d058a0b1c3d48257254a2844d148a0f0dc226d450380b1016e02e4cee9b8101b617a42f885ef225669040be94d328ce4b9c9cb9ba0b4df69bc50696d71422252c44d85113752284c1de99ed295613a49288a06b4df27a444d987cadaf252c4f4889b3752283c3d29a152dad4a96049851137520f1c95285e90bce281c5099a6f061e516412b805336da036c06e9a9109d20744c245a91a14e0f1c0499a912516529c7f090092076470a952d039141a4a94bc19b0ea54b226c4f4987ca8b3226c50689e930f940e6504805320716ea650389cb131a25dc28f9ba91412024c50794592f064a947d08a13279e545498e91b9061e549cb6d9ac734861ea4508900121d62834b33895b2f725c4412891452b4646b49b58f490e1e51ec2df98f8a28b28447f88e9b1fc666048a251379422468450a5667931a2b0484c9666b74f2824049824d32625aba7d0dba914120ef450952a5a8b25e0cdd48a0909de07440e98a13077a42e2a2cc9cb3752261c560851f28b213a45048093142661f498e83bd2a4e283477b92a4a8b36ea44e589871582147c509987d061e6b1c5065667acce2854b7e8a10ada35b445075ba98bce261c560894b375248eca2c9ba92f362a5c2f3923b2d12252c4c38ac10f4a249c49b9b4b141551663d2891ab7536ea44a585e70bd226344c38ac11e661df43d79a291faa5164493995b1f422852dd4c9cb1426179c2f489770a3e0ee4dd49ba7226e5e0c27391930ce619a45068a0b1f6e612a8c9ca1307726e9c4c38ac10f5661f48c99291312e283450a88c51416643cace9bab14216ea6bcd8fe9375214dc509584b9426543c799984b30c250cc50a93973759612e7f58a1307726eacc258a1121d65672dd6c92f2bdd6eae50983b921b64de4ac05ba994260ee489b984983a63efa89bc5e70bd244dc3d49849361e606cc4b8a0d284a282ac24c9cb061e44dc3d492511422179c4c6898712ee2b0428f9a292f363fa482390b930924dec87590cb2476252c4939599318d6e9e4c68ac109d24944b338a10b58f28241de9ac6a56b145495a5149941209348a45aed941a092c0e6815337115afe50684c1023e5afc12b805335d95b2e79990f72d956a2e50882fd35156e96187909ca1f324e424987deafc3432c03b9817141d5a36c3d968d2fc243e2d66dacd140d63a644698e91f46599a992ca0f137a04049cb876d125e5eaa95ed2bd26496e8eaad8a0cadfb5e0cb7e572f94120224769972ea7db4fb40b05ba1941e4d54964872b23a56e7ebc183e309e15afe506805309825afa8fbc88923ed46962c8926b263a4dd4aa091a521456e76a0d807726f558ced219632b737272cd745b99a14642a44ad858928c16e5e1be837b2f316e569ef9857276d6e4e15c853309156e469c9932eb71f43ac3be9892b71b285c08b845524716e2eabf9823b0463f72967ca0b1e5a3ca449f857b259d6e265068a1709663c0adc3d3b524664eccdc2d06f0a7a4432dc1c9451256249adc0ca09077a4a6adbfd0b51fc25edc1ae5b7d8f524cbadbdcf3f2fc96de66ca88611b2d6ddeac484b332f96dd64059754b6e76bb48115b718f526b92b1ad6ed2c696dbe18799a6b6db037c02480dab4ef6b44d3b58a1827a628424a8891142948a61de830d21dd5bae44892049e0b) (q (ReplayFast.packedGroup 6 0x487e28c8a170f4a411ad07ca17142a0f4c8f5946f1016284c50483bd248a5dfcd07958929d6487c14a99fd2e5e3eaa90fca17142a0f4ca758a09077a5fb47d58139243d67f650483bd243e011c09b813b33f951be8f5824d141147ae8f59245133226744c98a1315722044407977f28de5a2491d983b2cca5e6c8d79917355e094429b8725042a0864d0a8219042a645c8d7923b142e14344aa924d30066e7c49c8a072cda40240c7967ab42b2834d0a82530432085450b850d14266e7c5039625356a24e424a847726ea43fcd21910eb56b4054bb5966d02f64b92d0ad205342a562449c976b142e281c80a9ab5285e4b940bd987509be435c4978415142961d6dd2960eb55f284c29b983b2cca1634a37880f102246bcbcd923b248a26644ce899314265dfcd57873f30ea255492681472ed6469450981cd2f2546967c1823103aa075ca0d91a4b55f60ecb328fe52d12285c5069aaf248a283409c983b28de20448d79689039a3c0cdc49589342959b650b83e32ed6284c80a9a13356a59b4972960f1dde105485e84f336d2435ad57c4ed34d250c2c1dd83b2d12285c1e98a1528de203c408923b1332264c1f1892f240960eea37880f102248ec9228999133a264cc1d8939240a6abc24a8f7d142a5fa4507583b9572284c4c9899d133249148f5946f2d12203c408923b1fd260ecc7097b3141a1cfcc3a9889218640247be995528de203c408923b31c226742c8873f133225547c48a132efe1e948d2847d342965560e68a1720925dac28697052b1a435ccaa82191dc65dac96e81c5037a3f84a328a0f1da23b34cce930aa5bb4b7420a960e9dc73f74048976303de3b8c7668fe12ff2281acaac1cd21166552b68c2951d92603abd9d245101e20444c9946f3076638491d899d04965ecc39f968928de49140e6813935da5b4478157b384961c9409c976b039a08c2c1dc53714256386c708537142563868f5946f2efe203c4088ab913262664922968931c228349228a132916281ab5ac2bb2d6963863d28a07152e48ec50b8a1312aa51a4c0198e1142a60ecd8789550b221e9454b8a1308fa12ccbd990eeb07760ecda58fe92836122450b83e30a1a6224861900921ae5c14cb2949108aa6724a8e969eb0776c3c4aa85910f4a2a5c50990ef33965ecec889375263a5764af09105237d5a26a3791eb248a26644c9880b1022203cbbf96892cca19ecbd999172f066c3c33d97b3235e5e0c33d894b124e24e42c68a07364a1f1411a9015142a631c85490eb2726635cc1d8f3921715b46ac49a0ead13281c408946f101e491491d8a132916283439f9688a8df4914509853728de04e487d546f94264914a3799db140d51be50689991326204440787a52e1d57564a5992aa703046c9c051eba48a26644c98a13102247ac29b81cd2baa281ca128a0ca3d749144cc899d1326284c408880f23d651bca149783141e5b448608729140e170c40e88211f0a428cb1287a52a8547ae29b81cd298a092c506913d33b6281aceac23520bd49165098537248a3cac505899310226754bbf91eb21de284c40787a91022282c4cc89932c5a0b1c162923f34de544aceadadd141947ae9228a0b0cca2664505924523d65dfc509881113262664505924534de67541dd83b1201214445079ac9140e2854cee986f039a5432c37c1cd30dd47ae8608a0ea95f52bca76586fa23261bc7959adcb0df28349b394cd2aa9543631b95131419675649b9204b4df49147f48a0b133226744c98a131022203cbbf946f140e283cb689ac92182432c50a90090a2269bccea83a32a1a61bc92791eb2caa4154d08930d142e56241a683d326b169be5059245133a5b4440e87a534dd5ec60fd970b25b169be408880f141651bc4cc899d141e5b4486087290b8620847c29a6ea48b20448d7880f1416490cb328999133a264c55c8a0f248a20444078a0b132626648d78a0724e658b2922c57b126e5b0c9fe94d712a2474cadc881d10424912aead1af12aa5752d85d1d32b714c7e6988d392d595ad61d082b7007a41fa7ead58908fa446a824c30f2e654d2e9a58a0aa667281ca0e9332a8f728241e0947aa7eb173c9fa9048b2cb5244acb506394260e8c15c90e8b077284c0a1983b21715f5e506895b2fae40c47f159ed89ce13ac892547b9412014ccd659e3b3c628245038a1328f6179c2f499ed20c66594c4b948b14155d9ebb38a12a0c7284c187978320c56596a3d8a130f5214dccb2547ba8f627a44a58fd50f4a5c727ead47b13d2678c50499ed0bce17a4bd9870f1426281c4f497b30cd2282c7db91af300224e44a595d30efa631c895830f323e68a44998fd5142a28444bf84fb26260e84507931530b23f84a2091d3006e5ad498f547bb3da678c5048a13061e281c2f385e92f0651ec0ac9b0b2f3658bc3be9a2914224944bd8954f2bde52441f7811923416c2e33c947bb3c62824509830f2ea267b42f385e9214e51ecd859095141d6c2ecf18a09140e5e6cd148a113616074c9bc5b0bb3c628245038a132f065e6cd148a1124a25ec416385e72c5e553c3be8feb28f64024cf6830f0bd26c2cd1791a903aa468284aca072f063fa4af78a1133ba14447be86e72012284c1879095140e3fa4af78a110a2218cc7be86e714260c3c50497871426281c7f495ef2f0628240e9949121fe) (ReplayFast.packedGroup 6 0x1ea41d1916d2caa0ae47f38f2b1e5a574a8b6d16d32b61f1ccd6894b0f524e4c3f8877d13d26712cd6d9ad32066264ce259ad8f52635c87598c70fda27a48d694693359626629f932cb35b66b45064f13942209fc27d9af6a64f2384a2790970b864c9ad83c57d360d476e29c9108a0bf61ecb5099509e0365fc812921caeb343dcbac5b9587723a741459b1eb5c70244ac05a178f524cbac08d57f3021659eca890252745613e12b809301b549d60d381a323a15c1e50882f92bf146de50b84b125d9558649f9560a6d350b49b493ada85a0dac1b89798a64f28444de9326b46f50e4d1b59fb90aa4a3ccfd567b941a19c4b3d4f7fa52a567a922cf2f2ce5622e9ca9950aa7f0ef4a9f9b3ca383470450b5ae98a3e143cd745a9fb53e3f7a90ed21d32fe62f4bdd9928a04f487c60f98bd1e86300cc945ba3a0da655c60192a3374630027c6d3bf1f195e8e8388f2f278259ccbd15261a4c2285a809d21f202562fe6aa98be9deb355477a58bb9aaa62ea9e4cd531de95dc6bb893c8b3df5dc469f576faede4f2283bcc8520ed64e66429938a02f405c62e51eda02e317a9ddd01727754f7e9ef8c5c9e5f4f7c62f5071a7be4eeab1fd63f20e14e8eb1f93a2a0db58fc62d5857b0ae41b29dbd857276d487690e906c9e6728347958f331e5e25348f655cd81be57327bac3a11ee9667e49f999eb73b0be4dce4fbd82723ef282cd05933dd6d5609e9b54b6673dc4d9950498a6e4122dc5d71337156106c208a10b03f0144c0f558b9e66562aa49d79b292545e62889178b6e30b04db85229a452284a962d2c514113f3e17e8fceb6bf0f84daf5779aef22852d92c88936495e9ebd38a08a70304dc9c04fd58f523f52b65cf2d2d955b56ac496d4b2bf0a2ccaf59038f56640ad9ed589367942663d19098b6f73cdcdbd5b6f87466dba9ded4b52189667e315944f0eda26f445a5745ab12499ad1ac9b5228d55ae939956b182e405cc2b9a352e8a667cab58c17202e615cd1a9745277a409cab58c17202e615cd1a9745311649146328f7f278a41dc9d68a13074646dc50689e91136285c08f8c650cd224dc3d295ff1136285c4488a1511525c1c86b524593d21b84aca8a130f520e8c922588b96fe55ac60b8a0d14122e44c458ba7174a5c9430780f12ad6305c80b9857346a5d146328f7f24ea4f1483b8c8318da314462c53bda77a4f14c279076b33f667c9de93c5309e41da8b5d665337d4eb611a8c0118a24eb462c916b18da51bc6415027aad6305c80b9857346a317cba28c8f204e59cccc25a058a7e284a8dacc1f28de65fad8ac9e9362966ae1de99aaae0f114ccd997069f1b4f047c6556baad646d4939913ca36b46d4939978d8f4a593a8dad1b5172248749db93df2f1a317cba28c8f204e59cccc25177846a45daab5c8a9236a2e4490e8a091136224450b8a152ad6552c89e8a13191e4edc9ef90d533b60ae4d0299671e86685aab5d56b12aa6b8c3d291b5141216444488a151136285c5618b91243a4edc9ef8a0b2f1a5b4cdca82352e8a4f14cc28c8f0dc219ccbb98f010e4e284c1d1905f2196476c3f6971f2afa43ac9c9887d10e649cc904911b29321f2c3e8892b05764954dc88f132efe468ad0bd3bd2e8a5e8a8edc3a31416127c11a803d365e1ff448f814723b609eca90556b9426224450a889b142e22a48da8b91243a4edc9ef83a32ad600f411a849f342e46d4504954b191e226c4548b91243a4edc9ef92ad1e865d1462f90272ce66612d0bd78d2e8a6e549e29985191e685c82f8ecb313209ec13a988304465c4c76094e2b72b2e4490e93b727be5e3462f9672aad7226c45491b5172248749db93df1412282c600956b2e8a552c6479027330a4ef49569966aa975dccbe95a0582a66812bd1d985204d46d68da927322793e367c69026a36b46d4c2b978ca48b284c87f918b077a2844997977f337d46d68da8c8f18065a3c9ef974518be409cb399984a36b300cb4793df236a615cbc6974518be409cb3999849eff317cb3951b5a36a282c601968f27be2e4c90e978d18be5d1499b9673278a41dcc278b7f1efd46d63708a0b046a284c1d1905f342e432c06591b5141608d4d0b80cb20be432c1d191b70b22282c11a803d248a0be4d4c82230a72255433987a52f464a44949954b1dc25dcca468a17296e1464c1451b5942216448da867313d225543d29291123e552cbb9948d0f961f444089816a36b0ae48da5ae3b5c64f1cdca8c032d1e4f7c6288c5d2ce6615cbc65ae3b72a300cb4793df27764f046288c5cb72b6e549dd8c5118ba4f0483393c7191e6b8cb3950c3a1862832922c9e9191d6b8e5bf9857276e55acd719a351e86491460099fd0e465f4c50759fd96fe615c9db924533fa283a90fd21d276d67f637094853696434a9decc5f18b649c292fc9e91122497a8e0c11f23813b7e06e807b018d51bec7e9b392fc649d2ba2d3bb18be4f02da6c49f369949165048b93266e404acb0d961037206ecccb5a6ba01a1464d3551798a3e45e28f5ca1323d628249229745140e284c8f5946f248a202cbbf8a09077a144404994911dbe5aba922d1eb1426282492293bd1332264c408880f33fa203c40889931332487cd0787a52e1d683e4c9880f1022683c3d29046b41f26644c9880f102248ec902892f341d67f650687a52e1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e94ace58f3a9f63f8ab3bc53907b64a5cbb19675044a073cd938a11058259bc50789b52c22690c8a8976b28aa4a7cbd78a0d1f5e3e2c7f194fb140d5ebe29c82c12e8269948a880bb140d584629c82c121fd4a5e160853921fe6c9c50882c10a720f6cb3783d911524a5c52e81cb141e59d4b0880b9140d5846ce18228a52f4a5c1258a0d04a2690c8659611364e2844160853907ba59bc1dc92bd140e02e4bd7853928fa43babd7d151129a196c81897af21de40cc7f28a0f136a609cb3b98f2a52f6c9c50882c10a7259bc1ec83b9257a281c05c8231045651f49539a51141d58461ee853907720b04b08903321dd6c9e29c83b905824502b08c3b91412024c02794a4b4970b0425d9a4aa05340a450483b90126529402797f30a720ee416090e921de40cc9be80b5140d40a629c83b9058243a48779029228251f4508961134ca6c9c8a897410176281ab08c2c1077214e48a08a1121de51f418998c121d2690c8148495141624e495e8a0d129a58440e7957f141e3f944da9901252e12545058a11257a283489889b5129a0c4c49c85bf214e3f7cab398f531aa3c92c7aca0b141a63d4af952979f5e4a5c8a8976b1f1657ca94bca0d0e7e196c94b56118a720ee416090ef28fa4af4506894d06220c4c8749a43228240a424a8a0b1502283cc139611092a283416083b90a7245045088a0f136a124c877947d062643a4d2198c11272170c2df90e7141e0b041dc85392282284487792bd062663044f49a50a1cf089412890e705820ee429c9141092a282c95e8a0d226228444da894d0af63f7c8e782c1077214e48a0849321de0c4c8749a4312721eacaa351cf8cbe4a5a873d0e70dd663548e794fcac2358445088a0f136a283479a99011ee663e437091d71fca162c32e8225272e3f74128905b2635584629c82c1077243bca3e8a0d367e4af44a6914114220c4c8749a43092a282c50789b51f5e197c94b5827aed61ca41135b3f84a21cfc11251b78a220c3c1ac52bd942e0a6425892bd07a246dcd9f91ab304e284c29c85192c2240248e08a0d2c322554861995304a2523423c840f325a6cccd7a548d942e12c41e892bd142614e424592bd14260ee4a3e853921dd609e50483c70092024cc135b3382ba580a95ec2c114256566a9a9aa4b5f3170cc7c529d839a5bf2d9fca170a3247045068a132c320ee404584b107a26cfc94e8a09294a6be40279032ac33197cb0c8a0aa53b285c28c91c1141a16441e8961120124a7439f918f120e284c1dc82c132b2285c14c83d1236e12c429c92bd2cde670c507529d94260ee41608a1709620a641e8941334b2146429c8a07307a49ac94e947d22a14af629c808b142e0f4428c830f20926af420692bd1d9e122cc46d7632ce94a7611c9555218a0f1494e5959942e28448f98a12a9df072c98652b7a006593adabca0901be6d5ac4ac8bf31294afe95f92b729dd6dbe8d79794af771ea4aca5857b0ae65fcc5e97bb27294dde509939326ee29e487451f78a6e3c4abf3cd6d142237e4bf35b73b6e62832789cf13141647dc15d909b056a1ea41d19b6f154a4cb49c99959141262348fb9b6f0576426ccac83a3265a4e4c4bd8f1314166ccca46588db11a255439f8591291651c2c46d48b141964e66289938b667282439f859136655236a458a0cb27364e46329950b1b3432c9bd56b3ad666362db7cf1323ee6dbc3398a0b29162832bdbd7b725e56dbedb791f72caa3f9c15c87a9291a3c4ca458a0aa91b28344aa94690b22446cbb987d329196dbedb78a089e2747dc7898a172caa0aec84d82b9311a5adc4f4925f142a0f4cacb8a0f29461ca43708ebd0e4a6dbc5049773251a422c5064ebd941e47dc37082b913d23c4c50b850f2caa623415d909b2aca3f9c15a87a904a24dec8658ebd2b723e548aa81eb03e2460c50690090e122554a34873f0e825cdc88d900324f65f94a8187ff30b5422e125811f211547de29b8f13142e0aec84d9655057262343d483a301224cb48fb824b22a947de5068955296657648fb8f13142e143c15d909b311a25ec1d18537056e4cb49c99959141259549bd90cb141e4de45088091056a1ea4aec95c91f4e596c44885370f520ae4c4694b312aa24bc490565b942a0f4c8f589e5132a2784a8c82512cb642dc8fe95b9141547de3e3891e9e270ae4c46894b1e2628548fb8a0d0a6e52ccc9151f78a6e1ea4c4682b9056e0aec7898a15129647dcc4f8a0aa3ef5adc8fb4f13856a0ae415d909b2caa62341d18f1322da14dcbab93672f924572babd16d0a6e595415d909b1e260ad415c988d074665643d48537141a5d5cab2851120424cb49c999a50b224284a599055132a261c4f289e12bb2252c88d8fc123d64dec86593791fce283c4da95e1141e14dca59894b2aca1ea49bc851101224dec44d902121964cb44da91eb20aa48342c895d91f5a27944ca95b923fa5252af0ca0b298a0944bc495e123ba430ca9c8f6d11823ee49ab8f9934794576bb5948b1416092cab2915d1296024444d9a7131de422a8aeca0f049614dc4a587a90a2202449bd889b34e2422c81081f121964cb44da9055241a40249c989e5130e26548ae952f2b723e2c8fe870724215d5e3d4975733e25c6450491ad2c824dfc04680af229d5256b2d9494a2db595415d909b1e260ad415c894b1fce) (ReplayFast.packedGroup 6 0x434649c90d09e5b24e424a91c6a39347248f589aab6c731b4c9c56359bf24f24bf38d8d229a4f546cf93db2e9258d2af5c57d2bd5642e50483bd3215564613f82cea9730c1c5095703ae062842bf0d0b505f20d7ac46ca0b092a4c4aa3cc18d21ad5a6e0788a06a5c7069c02592e2a58f4b1c50a5049a1964ccab4bd697230e3f82dd2d5272f060c3cdd290492946138c27d84f71422281c8f587632d3628242c8947914221d8c7f582510e7e0894c469675295a5f84d219a13297151e6a3c99e7234e5642a3cd47914166e94b4d8a090b226d8c82484fb14221d8c8f58a07141e138c7969527142e143418787a307c65e0c7f59347141643ac3b9959f142e3ddc9ad951d26b94d1e9a398f11336263c9fe95432146474c312936533d26234c135543aa86469c888551dab124d62a3cdba52d3628242c8904909f628443b191eb140e283c27b84f309c6528c7969527142e143418787a307c65e0ca3c951d27161b8439f9a13205258cc7b29a432f3a0eeca9f8095261a432cd52884523c643ac3b9835724d20dcc7f88f8b1fc25c24b5d8ebb01da44828f1c7ef0ce61fd485191e323ca40d2a9fd049140e51e427d8a112d362824bc184e327160c3ca938a17374a47ac3b1873f2946164481496331eca690cbce951d09ee1e8c1f192bb2a7e0c3cd09873f141e1b84a8e8591142e14343d183e32f0643ac3b992691eee6364a5c92d51f1603ccb5d91aaaa7f54fc3f790a3046a3fc4a4191ab1fc20a3c9765269942e428c7f192691fda56b27b2d7e126f558cebc1830f209213ec50891eb0ec651e450384e32c665f849bd5029b3ce58ccac85479b74a5a6c5048591209213ec508876323d6281c27194a3061e5e0c7f5947924821cfc81499e7234e5642814d0492d3628242719783140e3faca3c9241374a1cfc2c887a312aa3cb4a938a1720520b1ca0d811d1ec940a68148673272651c2b4dd04909f6284418783bd2d365672824d527142e0f8c82455bdab7a2822796dba52a4e5e0c7968f3112aa6294d39815321f5629650b8a0b2f06672c16383e30a1a0c3c7f598a5142e282cbc199cb092a0f8c25994eb0a1a461c18784e336aa281ca8e8fbcb74b549c50b83e3141a6e9427d8a11371e5672dd2d527142e2834bc19ba52bde075cd1755efaa4e281c50b83e3141a12cca75830f14220e84afc9783142e28347f595ef2f06285cdd28feb058e48faaf7d5ef1d1a3a4cb485a2f942e143418783e3345e690cace90eb2dd2046ca0d93bcb45f281c7f59a2f0ec6285c1f184b329d6143418787a32f063cb479891352b3a43acb7491850236506c7ee99cb0916577c505849121f264d43f083b1077669cca57592f94120ef4c9755efb45e143418783e32f06577cc5258db94161ca4d545b63a4e6281a810c1cd1412408412683bd36c5549ea938a1534524a745085527aa4e0fbcc6d8a112bde281ac6dc7af31b5549e3d7952731b64a745085527925e1ebcc6d8a110eca1df4450934712fe549c8cf9397140e68ecaf750659a4e4192a93ca0d2f06549c5048a132c2242640ea81d728364dd4b655099941a549c504877d2f0642648f58fa32efe2844b2e93932992281a84cca132f060c3cd149099226d58462869610ad971ebccd25527ac225e0ca9381cd34521d945088fcf1429549eb088a130a1e0734a9397832d961ea498e5527aa4e10fcbe35611941a256c3be9611039a562cd93929f2c156c9e3be88a12f064d1c3d4931cab173e7cd14909914224a7450a5611ac222854450877d1e624a7450891eb2b1558465068a090efa256c2c88a132f0668a484c90df14220c749c994c9140d636e8f598daa53f4024be353bd942614cc89259d5b3aa281ac57d3a332a25c94cb85a39837668e2bd0cfdd21065e82dc9c49737254a9ed059227317540a626e84e124d53ab650b84551d594ba6c2b8f4318053ab608b92f2a04f305481358bf9fae62fc913d2271a714d6e804811f141a567c9ad56d994120f04b6c4eb79d6e3ab49745a4b94260b041dc85392282692c1608539142259bc95e889b141e40a40e699c2a0534af41609a4b142214e4b378a0f113640a418799c2a05340a45058a07046a051c29c9a4b04620b04508966f07724af49539a2d34a20e6c1d383d9315e4ef2d25d0291416676c5035297944207f423594bea053281c8149297349630549dd929f33b63004b478f431e5e4f04647961107463474833839b074e690c1608539364e2844d158a0d254635b41dc865f126e369cc6090ef1c7e51f42459617296a454425b8df72ed608cca7d917f141e3144ccb91ff136a40bca5e8c592ce64e548a38de7330a3ec46c18c652ede64e4ca8913f1a4a61ec9e999ef20ca617c9ed98bf1aee4f846c68d891b3e366cba4968b2dda37ac6ff94d11bf6382cdc35611858214e487f529fb64e284416085392cde4af444d98c13386283a94bc2c1364e4a5c29c966f07b222a450799c314214a5ed938a1107b64a5cbb19675253e5844bd7945504a214e48a8976b05824af4506894d34863f94b378a0701764c0c50791ad22623fd4d7c8a11136a3e947d785bf2b3a3f7ad7cd4fb1422283c4da9af91fc55156b0883db252e5d8cb3a853922a25dacd938a11253e5ebc5069a4305823f94b3792bd044a073c50789b522625154b3b85bf140e3f7cced919731e6)) (q (ReplayFast.packedGroup 6 0x285c28c8a0733e6284c50883a105f255bc50591ad027e447c454900336463f9ca16915f046a6834ada948123564d8c018952903b2608a88fca0b027e6c94cf98a13140e27a411a8591142e14645038a1107420be4ab78a0b235a683488f91ab00ee1e9493290112b6a0a3cd919a7f08060ff491e55d7846a04e450883a105f255bcaeb88a936464e1cada5081940e482401e908127e5575e50883a105f255bc50b9a0d2356282c9028939262656d4afc961f051e5e9403b9a7f230a00c4201942ea23f683450883a105f2282cb30911f0346041c98995d726c6457cca0849d097e3bb2932ca0b341a55bcc2c95f9285a041c93295d6b3e76c94cf9858d36e6204480189e9142e047c50587a52fdd6dce5058139142e146408f922d36466c942c6859113d2282c50399f3046a4e1cada87a513d2282c5038235136a284c8d6824b2fde6dccd829a03200667442df91292cd24ccc1d091a2ac37285c147845325e5598e50b811f299a461c505979f371a461425f99d134a6069c0d2942d2cc6603acf9ca0b2ab62dfc9db8c0330ae3cbc3398c17272a655c9388f65238234c4d928a13142e04fc33d86792cca1b844da95b1245a461ccf98d1d30aa41c49e093c52ede49bcd058da7222e281c4f48e151b06586c44890031bce507c2f98f4d17222e9c82c8d251a7265bcb1a948b1c7d586e5058a130cf619e4b328a0713d2522cba95011a022068c0839265b57257dacf9ca0b140e08d47a7ca0b140e0e8c01e849f2a415af61ea909ead2b28445039a0d262642d450b8a0b007a0eac9a0933f2a4257e4b4a97eb051e100c8c25ae7ab125c6aa30cc51274160b6aff88a929d53d9e50b931312723d9caff94eaac97592cc165b7b98f66dec63c57dd9e6a3cdcbee59059e7a3cfcbee5b25942646b4cd55927942e1b844da922d2b62461cc9393f32a5240ac0c581832b19649e50483bd011e649cc97818b29d54e1e98994eb2b124342a27d44f02a6513c92f81391415678e49f99e3142d425e50890971e95678eab090d908ae0f44d265b9b91166e6aa27ca13289e282c92f91ad335616444f497bf0f4a5ca450b544fa89e678c503938714224d94a27991f142d4e1e50b89e9101e2044c5c544fa35a284ccd585912f7e27a408f904f049642b2cf1cebb3629667e9378fd6b04b1b84c1257b5937a1ca431597b5293e667abead7d52d415876271961d26915bae4f496ea9d77073475d565fa196597a9e7db3733755fbe12596bb12356e4e25983e337253aee75d8a17323e46b4bf785873356284abf7d7ef1d7646b450993cf33562a3c50999ab142e252c37087a523d6678c445944f270e6c92a27d44f320a5182ccfd45b333d5fbe5098a111d76285cbf78a0b0e5224fc315931b2dfa6b9abf7d48b140d6b9ed738a0a9d773aec509533ba1464cea75dca07125e3aec28797ef137a1db444896bd07a6202c9008f4f0a1e0f4c900880b33e61db44de892f24ca1e94b0d811f2126095cb5d9a1b36aa672ab0dca0924fe586ca0b86dd0c465cf445a8f871186115cba298b49e9f282c39486690c5655847a78457264e6934933958934355af6bf7876d137a2244b868a0b2916281a932d38107a6143c260950f24ca105c4f496bd24cd5fbe2878a112fde22444d98fcf2916281a7e7ca0b0e5218acb8692cf0eca3f3abf7c3d324013f3ec219a549e9716fc4069320b4ab282c394862b293e6952b0dd61b1e9542761d883bb14413aee49791ad061e1e944d98ebb07a642747e786e1082e28444f4889123d64724afb99ab24ce5fbc46388bf1196631cc829b252ebe428a75dca0711223aec3b697792916282a75dc8910f4a24bc4f495f7061e143450391ad14220e8475d811f33566a2c08f88910f4a24bc4f495f7061e14348d69b9f027a44e498084f909ea45c481181a9286a0964a2592f707620a3cbc08358b51761a476c813f36e6575c8b88259034e647cd4581a7061e137cbfd935107623b1ca325a8ba62a6a2a75dc891141619a48225a8ba85a3c1cd455b93827a6e4ab5dd1ad2b121a8cdb95a5fa41e697a789cf132249695650a8a0b0cd224c43159b4934a95cce1e99732a4d3272ca7b51e3936a202c41b59abb35628227bbc89b13d23ddc7b7907caa7f07e496c532385b60b84d429b1ea7eb0e841609a2c9ed72e44c9495279f6264e2780cc1f1e016c96c8f9b252a4e48eac12c9e936b94ffe70393ff324a0fe4c125b6398ca6d8a992d32527193d367a685ed1ed64fd49914f65b2ae4d72867c201219d6c964f49b24adf31e94b7c5733860613ecb995633b2de3bd28ded0f713495c0e508880b2e0541de334893713d2247a9aecc6518da4d7483b546fb06251bcc9c551d98ca5472cf7cd2533dd6dbe4a59b6e9e9716348444f4f9e9e3d2c8de5b63b2ae6d8a814d9571f614c6e7a78f4b25a5470650b851923815b86a358fdd023a5b8498d54a594120ef404994a4a93b4d7483a58bf827e04f482a4f1f9e3e50bacf7d9ef317d4d9650982f926c96b9e50a893f35ce5272cf4c1db25b1547662894df2a394d96d7f942530f20724a0d5543acca694298eca130a664c72ad4ca6f292256a2c78c81134a14d766289950aa3b64e4a379830a6b746ac9d24f7792965c729afc08b0406680c9af559fb23608fc8024fb791523edc243891aa68f22a423a89392409) (q (ReplayFast.packedGroup 6 0x67b2973ca1125ce284c5058d6d140e529c5c8984f012a0244045966323d6203c4088da71c7e48ec11a96871152229cd919917285a405409c9480ad0f281c5058a170a32047c4f4920512725a1c1ea93f3262656d4b0d87a528055a1e50589e92d0e58c49f9584f98065a3cc2b8f2f2ce63194a538b91140e28445098a0b1ada285c28c811f13d2613c8f5880f1022369c71f923b046a66cc7f2813b2006481449c998718a23d3acd9c9e91416281c508984f101e204491d823523d638fc6d38c032d1e615c797967318ca529c5c88a131ada285c28c811f336622a49a3920518a2661c09c8f4eb3674b9c4f48a0b140e2844c27880f102248ec11a977f142e1464d9199b3114e645c125901534e204e4abf9387052a4db4ada59b39416281c508984f101e204491d823523d638fc6d394a71722284c6b681392d0d598e5058a170a32047c4f4922d283e6c8ca169663114e2294c8b923b202a08d4a4093f3213e5634a9490d133a21064a175663942e48b45098a0b13d25d4cc8796631fba4fcc018823529013d3e5039a0d262663946018b7f30ae3164636968f20e23cbc9e08a071b063d3ccd9952d1a3a68849d1892f278e6622cc3d61b2b124a42cc4d07533115a1e4f492053646300cb478b7f30ae3cbcb3990712782281c505955b1b064e1cd068f4f2a5a639468e90612f1a24bc9e38f65182e4164cc4584f940e28449738a13141626d450b8519023e67cc9169b23309e5a1c1dd8a77330e3f9409d80312006507c7ad8ed7203a52041ab942d034a43ac76599ff367a435acc3d68727264b9cc2788a5114e284450b922d0a32047ccf989e9330e28449738a132d0e29dc9c98a17245a281c50589b50a32047c7f3941f1eb63b5ca548295213e5634a9483570f4a6744990957b081e1064cc08037285d661e8d79467049669c4cc3957ea953285cdc58a0ab30f661cac65687a5ce613c5088a17245a6c8c5038a13141626d4b438fe51d2204ec0189003283e3d6c76b901d26de6c8c50b8a0b0a3252040d1942d1d960e14a545687942e1464b438a171426282c188830d37155a1e1a982952d0e092c0e59a70ad0f285cdc58a0a9daf08d4505584f9422284c4f4984f2ea5433ea1681a52f3253b4b9590ceacc7282c85e830f142e146414a909f2cc604fc948584f9416522c503501d94165204a168379264158c63d28feb213e58c2a53ca071422284c50589b5142e146437089e904ae024c1de94a72c924074bbf880f10226aac9b791c31d8e48eca168235309e3b5c9a396871416432c75f8fb527e600c4d045687ad0e3f8409c9312b09f0ef45058a17023e613c1de8a1701be4234ae693811e16041c24e83a736fa4cb4dbb8f1d25e9613ec2780471e163f8486b818d270d407650b82571422529c50983bd0126281c5058519023e48b409c98ad302608d40e58fb51d2200c480e94a8a703285c28c811f299a6c8c8469aef097e53aa973ca0914260ef40498257142e282c5088519023e27a450399ab253640ac02695b12efe203c4089aab2d5e48ec0d1810725ce55fc1de809327024dfc7da52e7815e02b4a1792e7268e51e2ad8ca09142e095c8158093077a4a6c5058519023e48b4ad89b23299a435cdd4992f097e12749b181fd21096d3644889e92ea6203c408923b2df141e6a5c9078b313285c50a91171bce34c470a977133b2667c89f9988b583281c5058139046a2854d068a17075600f4d60849f369a5204a9090c92d720a3c27e84ff0a26448c17b9798a7cf31b483693cf32ad4e7ec2b906d18da34746988d83273e41d46928d3932de3bd46c693e728c26a52cdcd89b33715fae3d286e113d226cc4488ed93332413cbf5922136fd56c650483bd323226d450b86e12b6248b4c939187008e3ec2b56cd271a725ab27d8c18d29d63f82991c235007a6d32c65d26f319558de17c83bd3051696ed2d9202b3e767ccc8a9636b64b1e9482a587d946a08fc11e83b914220be4d4284c5095a4014b269871015e0b4c97155d7b72a3f82b1bca07142658dc50895d7140e284ccf989e9113661f4b1b894b2e36647c50a8a0b0f4a62fc9898a111b4e6c941dc9322abaf369cd9283b921b56c96d928a07142667ccaeb89e9113661f4b1b894b2e36647c50a8a0b0f4a62fc9898a1105f20e84ab78de724de161c8a68d6f276e41c460198571e5e4f0468e955b182e4e54cab9271278e360c69893cd227e4f4c9ed8f9b1d3a3ef27cdca1107420be48a68d6f32ae38546c18f9b335238fc6288fb118ca3d94ca8985520ea667c6928d8d1a72367ccb797492c95421e04a9086ac6f67cc5058a13140e1e94a458f76abaf282c50382352bad592eb76964b2c6d575ecf989e91136575c4a59290abaf46b45098a0b027e575cc428a15323e67ca9a0cb9120b1621650882f9140e282c01e83a3310a6834da693411fb25ad4afc943f0806601c83f55d78cf6282c33c8a1333e6281c4f4948b2a855aee1479b1e9fb3282ca209480b3e76c948d686e113d2285ccf987290cd224dc3d2891d2bfe41dc45497730d461c94128811f0a32408cac6967d043e3f62ce6d9cd2f2948d6b32941eacbf146408f87290dc227a44da907d1fd2187cc5680912cbe1bbacf9ca0b13d267cc50a8891142e047c3d2923504965aeacf9ca0b1426281c37089e933e6575cd92858d0b22) (ReplayFast.packedGroup 6 0x682c9e993db273d6cf64f49ad50f4a61a450a9b3d1416281c11a81391ecd6cf650b8519023e586cd91958911524a42d6aca0725ce284c1d082f914161e9450b99f30cf219ec09f9ad51fde022c1b3980f00f64dbc875939307760ec4d9e87ef0fce47dc85188fb29c201ec1b38ea11d3e3a641d082f91416285c28c811f0dc227a4ab7966520fa511c91690bd24ce4a84a6690cf34a5538650a9557136653849875ad5941604fc33d86730cf2281c9738a1307420be43d292f5142e146408f99f30dc227a4d6a8a1513662244ccc904f292e2544125925735e2408c910942d286a06a4bf598291fe60a3cadf8f072a6e646c9c983bb07624bcc04a870b1ffa4b7c23092bb219664fc80790f32b4240b4bfd8fcd35f954de50b85191d3a3a8c14795bf36fe4bcc9c9953728ee1d94bcd5ad5941604fc3398a13140e1e949738a170a32047ccf989e9049661e411a9ad52b3e6834ac4971b235622a491c952936465ae48759b8b2552410cc0f559f942e047c28c8a0b35aa12ac25f9589140e4c4cacf8e9d051e60cc891559f940e4c4c1d08a0b142e50b47f095b522be5cd401b9331008608fc11e959f02026b3475993111fb960ced8f87fd30654c46a3595289d6746acb8594ed1d664c427b3cf672b694b9697a92e725ca6b02d95c21f2cfa0244d9552e5a4be285450383ab14260be4972956f1eb63a3a972c9e90cd2497c50a9879142e4824b3e824b0a32047c37087a525ca22a4a1452e5a5ca51a4ca252e5ab124e0aa34d4852ee651a2d60d2e71416284cd6092e5073a281c01e82351d954b965058a1725ca5be4cd18a14a5cb282c50382351416281c01e92e52dd628548409480b34750b45298a170a32047ccd1961aa5cb282c503803d12724b94840892f142947de482890d0fcd668e17c8a170a3250b40bf9b232b7e0f5c04899a328d54b7e19f930f2ff641f2c8dca170a32047c92b9af124420694a16828f25e6646cd8f5ad5ac366b52c8dc45d07764bdad60dac11416281c9738a13142e646c49c92df142a22444f487a52bed4b7e96f807b33a94b7e3d292e714266b0450a8a0b3236128449c889105f2285c28c811f13d2249496f81a703460694a169b7f051e0eec95952df942e282c3399b2ca5670ec495992f2b237282c9738a071426646c03d99d4b2376b0450a99991416281c01e813f32364b7cd608a15112226cc33d867925ce284c17c8a170a32047c4f491f714164b9c503813f04f250b4cb551f7a3ee6bf483e94431d3a3a8c14795a125e66c7cc4a845d08b20eec9a192f7272e3c7aa21ca0b140e50b4cb552dfa5be6b04ccc8a14a5bf282c96f84a1093624e4d608a15112226cc503813f0ce64b9c509839d05f2285c28c811f25de510ca50808b30ce01ec9b780e701d20eec5109a451e2e4b3419f54a1942e047c5058673027e14641259944a5bf1e94d608a150dc267cc9738a1313662244ccc8a0b140e00f409f991b0ce60e7417c8a170a32047c977970525be022c1b398671d964dbc074823f27260eecd2294a128cd4b7e5058a07007a50b496f91712d663b948658fe11d5e5b22d60c9e925ce282c50986790cf6281c24f8a17027e0be43709ac1140e282c973813f0cf619e4509839d05f2285c28c811f13d22244a85942333324bbad60dac111520f4c83e82352d29508e505849f26260f4c202840b20fa508cafc550b9416127c989827f073a107420b94232a164a82c14c0cf30514bd69738a170a32047c4f48a0904ae4bd4334925f142a284c17c83bd306e5e443d291ab126e50a4aff88a925dd4bd6504809304ae4b9c50b811f13d2282c50982f9077a4dbca1a92f5142a1e94c349999227204fc92b52f5a5ce282c50982f9142e282404983bd26de50d428c97bd13d24bd4a5280472c6e64bc3d2986930566cb2c97c19329d622a43d29468b057562421a90d130554bd617c8093077a4dbca1a85192f7a095c08f8673027e457c92b8047097e12ac21a84312c6e041c9b181f7200a13fc24e999925e94b9e9738a11325e2044c1687a520d6625ac16d2e70cd227a4503992f14265dfc92f8a15142e1464d1187a5126e60b4a144f5b8dc2281c509880f0496204492f8a15136a285c28c920907463d6c45488a72ee6400cd9199172fa6529c7f290150122022cabf8fdd2cfa5b827adca0714260e8c50b925f142a48244f4824b23d65dfc28c811f1eb60244045967d339a56244aa961b2cbe43841eb82212b6d597eca287a528d1673650383a324be285490489e92f2a67343d882132cbd3d6e5098519023e69c4c56932921fd64be973925f142a19a450889b5142e047c37089e9245a6c8cc97824b126e1e94869907720d657fc84f98971fce507c7ad967d012a6bc4cf69648b25f4b9c92f8a151422285c9169b23140e19a44f48a09012624dc3d295ff142653acc974e8f93d2281c92f8a150dc23a3c5038a130746285c904824b245a6c8c4da85190dc2229c45297732fa6529c04a80910116507cb3e9003322e3f9480a957f2dc23f72747ca130746285c9168519023e5d4ccdf830f222a6734ac492ef082a3a3c78956e1adc25a5c86593312609529e1d1824b34e25924108957f043e4ca401995df2a6267b6c7395b8a5cf28449738a1533da203c408923b2df167b65098a0725ce2854505948b362947de1d183eb23ee)))) (q (q (ReplayFast.packedGroup 6 0x63c4c5c515994161ca43159561259e22f48ac9466b40f681c81c55db940e4a7481c8153049661e437089b32bb669acaed929d207226cc3709a4b140e279c4f18715142646e49b282f907424e4c50597970c56513cd429202b4d769aca28929d2072222caed89b30dc2281c83c93652a0e282c3d49728a8a3285cd589a4d0966104420e848b28a23f747549139218d576e81c853914254a7681c8153142a1b845098539253a6d2c39087131416281cb1295db142e6c8c2598519023e24dca7597cf349a5334228933514224b44c4982c72bbe43fc7f0941d0f4a4efac49d039142a281caed8a170a32284c25997cf023e5334d26845131266ac4125957f2f2655541d8975106220d1c8d85335942614e40a9987923724cd4c88941b07620724a7455dba0724a74da5991514154a7681c8a130a7228543708153253a285cd589b2309661464da98a0735be282c39489372bb60b1caef90ff351a19a4d19941d14221e9496893beabb740e450a8a13253a285cd588a070a326934228811f299a12ccbe79893049655fcbc995550762684c188834723614efe7f79626b5bf14e4ce582c7313d4a76503929d142235b4d6f99152072284c29c8a152c4a692cd1489b502a631449df926f1a3a369c69886e11bce360c5058c03311a1254a1282351296522cb4787a503960724d068e3f27be506cc7293c113d2226cbbd90ff307a6a8424595db350e63c46329b21074e2e4425384b91bee43bc91d93c716fe48748bf954f124e6e0c9e68c59243224cc89f8c6d339e4f4cd108ef527b650f483a8d8d2ef96b7e94e8a112072284c29c8a15140e054c50497f3335646b40269adf0e52663c18690332afe3fa49c6937d272e02d4a338fc528d9663e50983bd0a7243bccfb82c5016a663ad6fca09142666ac026853914166b7c186989ea53b40e45098539142a281c0a9824b34961b84c3c929d26ca46e4d4c82f9266a282c9c983bb14126bfc394906b22561ea416382c52836553cabf8fe902324e349d49793272e08cc85890cb290a1c648ab946735524012a42d0390a724cd40a994852a864012a33c9b534525f647ef50b1a1624d4ca339671215a3cfc79e99e0a00b0be4b0f964d35e2129c8025aa9b5526e6299ac49109fe0eb499a5b5389266d4aa74d4e934ad6a168e99466b543284c1de972d35413b9eaa0932eaf9f0964be7540db4065032ad4ca0904ae40aabc1d7832b515ed617c9a22ab5328441ec95a9351969769119a5d2f6967ce9dd93c118a2405ad90d68f30ae4912dc0c09301be011c1de80dab5bf282412b809314266b7cdc08a0b027a6234cfb9a23074e02d40599b21290150f668e8d3124de50f2bbecd9f1a4a5d24ccd8d772ef949d611a9a0ca10f284c935894b2bb95eee692999ab13b46b42c890c6a45f1ff43fd922f31395df6c9d977cb6b71ff4c6359b5b36a61eabead8e72c915f8e7ee91a901fa4e32a8bd5172fc65f52a0acd8328296ca620383ff36515056a0a92271b193a7e6c193d727a636348a68d6d33dd3bd68309966a44f4f249138ef49d433a8474f8e9936b6281a947d1cd36f24a3a97ad71b26254cc699897f0b16f4e54db1511d8ce64472dbdcc7918f66dec38398b6b0e7428cc398fe2a51f4a3cbb652e5877a4cb2ccfcd3133b2667a81cd03925ca284c17c92f50772226c4f48a0707425eec972889b13d250a44f492e51136252c94889e90dc24bd4972889b2072284c503908724ea0e8417c99f30ce604fc1258ee7350a4034bd289b3262a2854c3e95d6af77282cbdd932eb0fb61f4d065a859dce284c17c83b913d247440259a85006e588426284ad05ae0b9c04a809325c661c4b4d80ed200a4aec11f989b326549d61d082f924ea069c0d197a5262a575ab10d62124ea0b9c85950399422421e972908714164bd497290391426281ca8789e907721b8444d89b5201a252cb8e991f25c95c7650a87a5252268a4b8e8f6f1eee643c91d50879296226c4f487a52f29643ec878fe7210e48d2972ca07142e4bd497291c1142a497c50585190532130495689e914260ee493a96210122436c45482e336e23aac8b852e59422281c97a91c1142a497c5058a17023e130428c829925e64ab437089e914260ee4a8792e52df60244a189b4ca5cb0c3c1899420a5eb27a497a889b28524b92d43c30f06266942b99c5372e654b9697a92e5323e2852cd8d9b114256b86d709a86a5cb282c97a89e90f4a62fc4f492f533e6252c50392e51426282cd3d9313142242a497a89e933e6226c4a58a0725ca284cc8f8de714220be41d0956f3002282cd3d93131b4e45346c18d6f1a6249bc601968f20e2615c79793c12ab6511460b939532ae49c4a1d8d1d278e4f3489f93d327b61fec7cd8e9d1f7942a685487ed272643acd8f8235341950ee17c8a0b0f8e42a43f69393351e08d4a1d52e59416281c50987a525ea522c7bb52f58dc227a450b811f0a324bd43d292e50cd2497c49b942921a641dc50a824b2bfe22a4bb996bd28ae6cacd789023328a4984d829a03042255fc752930aa5cb300cb4790711416556c97287a524de347497a92e7229a285c28c8d3113d238546c18b7f30ae3cbc9e08a1305f26b54c348de7367a3a6474f972531fa022c1b3980f2c6e4dbc8758b912726572463296731b4e41b48308c1720b24f1c9ae977133b2) (ReplayFast.packedGroup 6 0x41ac3d2989d0cd21ca43709773114e241c80197d321ee55f4881963b21ba428ad83ca0b0e5219a4d8389370f4a627443b89e90dc2664cc899b13135e26b44a389512c764374a7c90ccacc327a450597c320a240e450b811f35d25982be1c8a9285159865098a110742282c3348a1713d228543d29383285241acc4b95892ee6172c40b980b21ae1154b305051a4ce40e4828889b0dc227a48b791c5102e284cc838a110742272cbe18a090f4a67dc82350519412095c5099ae9142a285c08f9051315a5b64a3d9ad909824b14a8791ab28d64bbc9e581e3343d66ae50b811f1412095ccd5902b109a212c8f7d6d521ad62b6c5692672072202c50b9ae9142a48b44f4974736ea1b8450991ef2b6165fe50888a928d658141829af6b15b284450b811f315a2822d83c7a5141624dca6e9b072c7541468289267207265fc508880b142e6ba450a922d13d25d1cdba8a0b0dc247bacbfca09142e047cc56c0930a3262b495251ef936a285c08f8a0904ae284c50a99ab20566c8c426884b36ae46b486b95b92b1216fc8f75b5389666d4aa9fc0e72a7d499e9339039320e65faa45c94b2c51499e9338a0b2916284a933dae9142a40e4cbf9267142e0f4c93f906b0f4a27a4d6e9aed312d53663d294d91fc5499e9339039320e65fa933d2672916284a933ca1735d228541e98a0b126e1e9433489e92bfe499cad48a129f233e44d1e54d9a1465362944c49528364a22d94c27d365165fe509997f322a522c505545fa1d648e2cbfdae9142a284c5089733142d404e809997ea98f531ca2f5a65a27e4f5292fc2e505b64cbaac8c49f2b216ba65099039304a522c5059ae924bd5eee68e97bab5d3284cd7490390a666092d74dae934ca6a4cc129038aa1355eca845a93a0726a4c50492cf07c6285ca27878112965e0ad74ca1320726ba4d4082c13736284c508830327ea6a02dcddb9b2efe45f2a7cc5c929f24aead40d03935023aecc125a81b5266ba481c9a8114116ba69679039142e0f8cc1252cfa0726094509948b259d5e0e43b90dea59f6a4c504903914161ca431592cf2f0626f493f9a6510ee6ba4a2d87812ac26a7cbb0944f1172437ad74d03924fe282c394862b259e5064d745783a072609450997832406282c394862b259e24fc4d997ab0eca610cd2a52039426282c50b84b32406509cc129038a84f284450b83a10606143c933942708365872901d039304a1b84505893f0c561ca44d99203293e19a49a58f531f1e5ddc50b84b30c5626cc93396c7258d6a4e81c98252072284c12b9a9337265cb4da883e3289e46a4046921b142e6c0ca7a87811296437adc9ca1337266a4cd1b972d28724c9484d83bd24d56e4ed1b9b932872284cd49876d137a285c259811f0a1e24bcce5979f24ce5c14875948f289e672c497811f09661db412b87a5237648bcb5f83c100a62554cb992ab34c23fbc82b522fa1be1fbc483922f308d46ee9c9957123763c62d1bda93142650e4b96825720720b04d1b8ebb0f024c94a0d909b011a486cd81894b21bd6c0e9c9887736064a6e058929ab46f284c1629a932e5a285c259811f0a1e5c14d1b5b93b52650e4509903907460ae4dc99a65142e513c3d2894b0f024ddc3f35a93b526609481c5ae9942e40e4405862b137a6ba4cf15a93941624fca1c876d0c5626f4d4988a907b2467ad49d43920726a4cc749a5cb527282ca1c866935256976505862b0e524b3cc21893f34b96a4e505893f0e5218ac7a98a1709665e7c87589bd35261db481c86e1293e4b4482e9a5f2c024cead2fcf53293e4b447f1543994266a645085b93a0726e4cc125a3784ae143c08f813d096668dca1c8087011a697cbf196cea64b07449924f599eb24b4ac30c1c907ae6182975c49925d540e681c929d26ca677450383d1142a0f9c45497790eda28445098539351a61e4a0d59dda0724a749b283e307a20f944548a0b140e284c29c99dd1422627c4f48fe5142a26cca9e907cb3bb40e45038a130a724a742429a8ca6cb27a49b28a112072285c503929d33ba5f5450a8e8d102268a4c5c4e8d942227a4d2857d5942e645481c8a07142e4d9450897d534524a741ee83db150267745098539136a1b844548153141608d4c4f8e8d1fca5a4c01882c726064e5c4a591ad13d25decd4398f12a8642e491d92db2726232486f57d5a53a40e41ec8a130a724d9450888a9058259bcce15365942e645481c8a130a72282c9b28a06b6af2824dab80932fa969564449a54a53b4a748e494252bb622443349044abb740e450395db26ca40e4da5929d284a24fc31587292bb6472450890d93142513c3d4946d3585509681c94251416576c8e4929d142624bcd588a0726ca522cc4f8a111fca0b1c3b698a1312227a483e5425a53a222c4d98a131416576c8e49039140e50949b281cb03922844a0d9aa10eda68a487f9a432e7e240c3d392ff21b254cc40898dcae7f472494e89b3111628443b6973f2bb643fc50990872efe24bccf250879426576c87f9a4323924a744d9888b14221db4b9f90ef210e4e4c2e191df289e3de28acca13058a48a2aedd0390a72284a8e4d03923924a7450b85191122693422b9ab12bb628444de8a070eda24bc45a862b14266b7c50551c993d24a74aed8a11137a1b8444591c922b2576c5089a29340e281c94e9425039a)) (q (ReplayFast.packedGroup 6 0x6ba412587a5126e0e8c939913d305e476c29f8a17123a5e54afb8519023e19ac33290bf328a43acb22959d2f8a45aab22ca1105f255bac17d0ff26525ff2ca5c9c91ffd5c06b808fdcb4d369a4ca55705a35e5e54ac489552e0a60bac5fcc012d1e41c468e906724de34c49e6913f27a64f6c5058e15227a645460b987f248a5d249e4d985287a547a9d8d26f21f6282ca5e8de718025a3c9ef907135d2323c68e90671b4e092c6328e15227a305c9d8924530ae34c4cc28c59279a61546369a0b27a64f6cc8a987f2e92547c9e497bb272a51bac61c23331855c560e497fca7634ec4b8a58579802615aa0ac15114ae48249f1d3e32cf93a7e6928e9f282a62fa9f1c0910a32047cabf81eab48f44a413f8a150c5626ccd2352a7a7a66232d38c7a534e141fe3e6907eb4e3282c49b815502a669c488d523b9a3a360cbdd8d2524764a9ca0a93d727c550be9d9910cb4e3252c50b815114ae427cb3e957f012269c2b8ad71514256b866009394b17b31446328d6f18025a3c50598bd35c1417e6288c651ade3004505921d32526b86a8e97bb1aee3624d70905f2e9263148059914a0ff5d9450983a330d214fcb4882cd056e41facb1ca0b125e1db4cb1840b080250ba87dd0fb0a6e284a87ddae921f6282c11a9644afef4e4c92850fbb5d243ec49b81cd2fee284c29b889b2d6e522aaddd7bb2b7558feb1f98309e1f3d7cadc5701acaa5c02d34c1150362495a812d02530ad6c46bb58235362157c6ac095f0a1f76ba45098537142e073412597f72d6e43ecd3481511e1e50c43d289372f956916d2290cb274a4c3abe5d09f223546d670a922aa48b319492291b52a096e5edcb9480ab4b1e94ad25a5f874659541cc54fda1d657227aacf5529f9488e505862b137a488c50592431262697a91dd26f2791625e9379a0a9eb33d547ac505f9ade284489d9adb1b2a365caa4940506fe417cd4a588da7b66232750c9c536e96ca6d948a0ab3eb6e5cb7153e3a7ba4f8ac83d407320d409681292f8afbb3624bee9942a02748748129012a9235244cfa5915a7ca6452c46d51f27c5411e9d9906eb13b4f94b7691171bed641e915913b1c1a45be6f59050a4eb34c493793cca7c74f84ba493e930fe443470693e2b17f4f6cba493e130fe64569f48e0d20de4f8e91593b2b17b307cc5e5569aad24f8a933d5691c015bb6b7693e2a0a35bb47005ae19b1e36829ebcd8d27ad4f066c68da0a0e341c49e053bba7764f029f4ce3f27d14ed671f93b4a76738fc9d9555db48614fc9965697ad2e285a793cf272ab9519ea338a0eadbb5b74d7059fb90a267ea7decfbd14155f3e28b97ceb61f14d4d875b8184ae6e02991c13926454b969728a129e973d2c508551daa3a283a868c49521a16c4e32f9b12b72b3a8cdca54bd926252f29ccd06d273168e624c9a38ac7f41b4b1f5b5f82826d7abcbc53f2f2d41b6c2b906cb5d36ba450a905124ce27a4c8a87a5141662fc93a5267a072499c4f486e120a2471440b889b22de641c5089ae9142a5814c4e8a0b0f4a411cc5f988d1d416276c8a9051b5d228548e08a17023e414493389e935d2285481c989d312e202cba3975324fe46bcbb988a52476645c11a824b2f963a6474d8e9d0272532cbe9868b2bfe6bc2be5d051312e499c81c880b13d25d1cba98a1735d228549169b750a3e2294be58e1524fe645c80a97732476092cc4e823520d246bc632955b1a62047c71f8da714264edc838906b20724144c4b927f24ce27a440597472ea62294c8b90150496627411a91af36ea147c50b9ae9142a48b408f8a130746598476595892356517c788506b9a3a49bc8359887180666a4c2b93c31e5e59cc9e393cd027252040d197c31ada44fc9ae9395182e2554cfc87c530b54d766b68d1d18ca285450b91171bce655c9ae8c6d287a5f9cccd8d2520ea3144ca857c387425034d80833126115f2e81c927f235e241cbe590eb1e21625ec4e989735d228543d28a1720a2284cbe18139046a61848699a0caf876274c4b9ae9142a285c4f48a13027208d4be19a0cb12f625cc4e9ae9142a28443d28a131ade40e48288877142e499c4f486e11c7e08d4c308e1535ce22a4bb988a721a6300c9ec86730b2259aca8d89550e4e1cac88d971f0f8a43b480389c5135a46f29ecd3b720e2615c79793c124de3474aad8d31142a285c88b8df91b4e284c6f38c17272a655c93893c7279a44fc6328f6518da50f49ec8d7733363494b9292212ab661b4a4e5221b6463f82d73ca15142627a450b97c31422581409c824b0f4a593c750931335ce4882869d773207227a4370866920d624dc869900335ae57fcd96816924a56186c3083d135bd3a865098a1107425c1c50a572596fe5c947509340af876184be1942935bf14e4d6f8e952511625ec4e8a1714226ba450a827f093e284c81c86e113d20e84c4b88a923220be4d91956f1fc1625e50b8a1114260e8450a960525f65c1abe1c3d12f85627682892672072282cc4e880b24fe41ac8345661942e4bbc93091ab04223b2ac4ed05113d2282c1258669142e047c509903914220e84c4e96610f4a434c9c1942920d6625cac497730b96205cc05978f1d6e4c12c4eca130742414493386e113d2282c12586692072054cc4e9b13360e5efcd1f80cf019a4dccbce8211297269e2c4eca0b126e) (q (ReplayFast.packedGroup 6 0x517496b97971f3e092c86b5797b5d26814d389a89230628544d98a0b0c566924894889112624b5c5098a110742630c50b925105f20ec41dd97972a3209441148239348a583286bc93104525d04b068f5f24855d06d888228a307460c50952ad942e3f848d5980d2a5203fc7ee55c39bd63834ae193b524664eccdc25183b4e2282cd749183255a476cb8a97fd22a2072cac0917d21fe40cc05d9740b61b14fc29c99bf361a2472956d2ad230542fe1619032a30743ec8c189b5217e6ba4d388a0b21ae226c8ed9a2912966a24b8a97fd22a2072cbb59467283643fc1d093852d86689c4089242a1af6ba4d388a0b142e146486b90d5227a630cd5895e30966693416397cf33fe43fa86bcc17142e047c28c9117364637e412590bf0f4a460c505893734e2369c86b8ac3114a229c74f85390a6214ac70a95ff14164ff46988d1d35d2323c600968f049631449ef9245330a615408f851924de41c483393cd21f652f46f389b50cd6490cbe296650b7e5544adc9b5726be5a8497c8c592b0a1e94425884d1392474cae85585a4764e54a9355ffa70657fc84f935b35e20e6c04595849d3f43ec86b88a51586369cd748c8f14163004b478c1734e2092c62893df248a661450b8519023e533488b90bf0f4a460ca5e8de7136a24dcc6197152ffa45440e5976b04723a7c25f84b32bfe665c70a92432a3a5f646b6867d18566b829c2c9372ed626d4a0e93852b4a1e944f289172b82496cb1395b92592640437e87050c3e6ab48ad5467b452226c3d289b5126e6004a4589e513c219ac332924328ce16fc33f95b923a6535a9afdb051d924d7a84fc539142e047c28c824b0f4a24dc9c195ff213e4d6c8119af124c255fcd829a03041e3a9406350d7942e047c28c824b0f4a460c505893734e243ec86b85390a7e2474d86903ea1af285c28c811f299a6ba4d38824b230642fc87d8c8f3512630cb8a97fd22a2072c11c8e9f097e665c25982391b4e282c600968f182e31449ef9245330a285c88b8df9297a379c4da89371c2a54746b690d70cd61994b329551317e360c89a88431e96490a86bca170a3258a4ac4909f26b6408c86b95251fba6c14d018ea533fe4c12d86c66b0cca599274fca172046435cac6952529da3f74754983caa3b369c9378d311a3a3004b478c5127be41c483393cd30aa682c50b91171bf2282c952925117220ec41dd921d32522884a8e95872f760d3c74f59159c2a64528c1dae934e2282c5089183255a61e48ed97152be1460e50891831136285c85f911718a20e84b229b232d4243ec44d8a1105f245346b79ae9191e369cd70985335fe6ac4d865ae1a4de34c468e8c012d1e4f7c8389067279a44fc4488de7113637e45618a0b1c2a44f460b92f918b259cccc2943d27aa4f6c9f093e9221a4ecc9158e0d30fe5d24c9e8d7735c2549cbdd51839ade42fc9378d311a3a6ba46478c012d1e69c462893df20e2419c9e6913f142261e43d283a12c8a4534505893721f6369c8c191db129643fcd4498c3254a4944b8a915114122e449c983b10776553ca0d8239243a6dec70a913d2f2a522c8ff9673182e27944f09985325250f49ea976b23b63144508914d1ade3194a8e97bb1aee64f4ba4900b320e55a4d4a987b32a230aca8b867d293d55a63d29407227655a49f4906f276648ac70692671bd637b46f39409240e50148e994f31b05460e6d38d6f217e49bc6988d1d35d2323c600968f34e2092c62893df20e2419c9e6913f142261e43d283a12c8a453450590fb142e37e488b8519023e4d6ca669b5321fe4a94928971522a22e441d883bb283608e4aaa8c6522fe385489e95872a0a305c1a799851b0650f48c15907942245346b794a3136651fc6f396a12dda65449f4987b20de6a54c8393b2a3074f4c82f5b538a7214fcbca556b93c268f285fd0bf1136285c08f851935d269c41259209074660bcab5920f360a680c107957f0066031aab5da71074642fc44d8a170a32047c125956b36a622945618a0b26b64e0c50b811f3646092c4da92090cd6490cbe285bf2b72460cc0882bb2bbd60467f3957f30223f74bb59433272e5f628c1ca170a323f84c739b8d230651241a6834726524cbac8cca09077a6462ab5d0bf11360e8c50896452ad60ee415a94eaaad769c487d90bf11366ba412583a32c8a285c28c811f26b66c8cb508c51142245346b79b53222e22446f38df9114e2b0cab58c8f1b4e462c5c89275227e691c600968f27be4874b39998518b23854505913d2706305c335992921ee549c6c19b80b48f35bc87d956b35d2323c6288c012d1e4f7cd3890bf1136462c5c8921d2ce6661493a913f18b2282c5089a47267e369c12583a32c8a285c28c811f26b66c8cb509879229a6d4c70a91171122379c6fc88a5158644f49c18c17328a19acc9497c52a4e5544ccf9a5b27aa360cc465b81b33e4a9a8c5ca1130f2285c28c83a32c8a462cdc093292d2e5952d2dc7a5142e047c12592093356212c4e289c9109a55ecb6a95d12e021fd43fc87f7039259c48559a5aa0f70a3c89154eb942e0a6426094eb20f6114ccaf503f936a285c4d0996d2e8e073c81f92632e094d6eac4895532894cfe50b8519023e5334d7483a3305e14ac298824b14220be4b22920929464cfcb238233045e4ca4abf932f2bbe4d6a85fda711416) (ReplayFast.packedGroup 6 0x5de67f2976328d557f65098a0b126e5ff4454922335d21e94afe8a17023e092cafb9b1335e243ecbbc8a0b126e488cbfe88a9142e1e94afe824b2bee047cd89925735e24a5c8115779942a5de4be89aeb0c5626cc3b2985336ba51344d396ab21ae3f242409b53240a52244a88f0f35663e4c9af89cf2dca4fc2c29dae9039e1b94c299500a52f285c53f8a110742047c28c98792c8a0be4b0d92f328d63f8475481af035a541c99785310a560ec41a092969e1f3c3c92152239416488c83893e3340a588c91153e3a97a470450a5071b40a284c508922307420be4a715223b5d2681450b97fd244628541ea90713512295c0a893e2a0e341c450b97fd244628541e89ae9340a282ca0a95a5227a092c08f8fd52032630c8a8823929ee653cd7884ab097e665aa7bdae921f641c4a0a8df9244628546f38a172ffa445c1e89a0507ae53dc6c18c511802457c6d38c8f317e4ec46b64fd5a9ee360cd748df9244628546f38a172ffa445c1e89071282a282c87d824b340a30048af8c8f0f4a24dcad28da713ca22a47ea920b1ada62fc50591cd36f2466485592d0a9ef488c50a8a172ffa0f448388a0b21f644f43d28937136a27844f288a9101653dc89a884d1086212cb14890924861fc42df9b0aac53285c28c811f049629fc1ea83d1142668144548fd52c524c84ac490cb25e65d8c1a4834f2cfa51acab1926aa82b488c50a9ae91426681450b83a3282a60ba838dae9180243ecd028a13142e5ff49118a1507aa457c1e88e15222e0f5c6988da71bf2282c6478a111ade0e84838977f265a4494952914d07760ec45c8921d0496047cc3c8c512cfa51acadb8f8d2ce608a47f28ea91a3a661411c893724de44f4c2a9275287a3f5460b902334164f5433284ab21ee45fc6c1905ea2bf5a3c62893dea0e3284450b97fd244628541ea9ae9340a41c4d4498792cf941c687d8a1314220e8450b97fd244628541e88a7f07aa6ba4d0288a9141641c44d1851f0496047c17c90ff24a261e41dd83b12cfa51ac1148ea9047244f48af902328a612acb269555219652fc10295b8a0e3092c87d8a0b2ffa285c5099223142a2844a5183a11ade0f4470a911707aa379c6989ae91b4e6814600968f191e047c62893df20e2595c32f9019182e08a4d4182392c8a0be487f9251254a4534a3f982f2d423aa41dd83b117223474c2b915f204664a493790672ce63164a2984ab2a4e4f34cc2964d22fe6764c4b999f2f7602bc63293d51aee2dfc5d293b927b64eacc9e8ef1320d595e50597fd142e488c50a8a11126e3f5608f8a1307420f541e89a05115243fcc3c87a51faa59f4a3589211d5225548115223b5d2284cd028a172ffa22a4505862b136624c491181cf3512595c0aa814d14ae0544bb5811f1ea6420cda48a1314166ba4bfe9a0524466a240a68151210652f4a0a8a16b6936d2496b96712dfe5c9a841ca131422420ca8398791d55488e12592231366282c3159ae91426681450b97fd1152460cbbf9ac91422541c77c8f9f14220e841eb840508126bdc9a44f9fb6925c347cf97412032435aba0d7fd115243ec4d98a0b2e1a6d24d749a052efe6b245089507090a3be43d289310c565d040a6815122860fdc9f5907f23f5460e9118a0b126226cc3159ae914266814bfe88a9230640644898909044a08a476d976b2c1a6c44a5e97d90746490ca3a9ac526363d6487f87eb05764e4c819932cb62324244899223141624c44d9862b340a5ff44548a113622284c50883a121965ff4202840926316c46da49ac526363d643f5939324a1460e9118a0b126226cc3159ae91426681450b97fd1152460ca5e83a33622284c5059183297a0e8cd749a05305e282ca0a94bcb6236d24ba09b1102a2595cabf93291df644928c1ca0b126226cc3159ae914266814bfe88a91422460c87d8a1314220e84d749a05023e26ccbfe88a91346147c50589310c560f441eb840507aa1024d7b82292e825834da18ff321966d143d29a03124256244aa9a68a3076d24ba09b11029a0544b2b96910396407ad7bca1102a259f48419af6a447092cbfe8a0b126222a4be889b30c5622d4d749a05244626ccbfe88a9141624c4be88409142e0f5420283d70c5622d40a891832cf9488e114976b2c1a1dacbfe8409080a1d94911534984524d24865960ca447432c509922314220e8498c5183942640cc3b69af6affb5ff45098a0b23062854448920f35d269c40e786e50dc6614cdb75a71a41e5ff45059a712306285487d8891126226cc31592d728ba6924d74824b1426689c7cf91db21ad5ff65059a712306285487d8891126226cc31592d728ba483cd74824b340a6a24bfe971504525d040e5976b12262424d62931b1eb23d7c50995f12c465e5a7afc7ed0efa22ec86b9550af2f52f4508520f9426460c50a89b3141618acd24920f1f3e5e5c498889134e26ba47af81cf0dca5f14b1c98531e893d7ed749a710496285c08f9183142a282c9079ac914220e844d9862b34923e7cbcb89311122517496b96ab21ae14e490292431ebe5834a06935b209d3d1692195011e8a5d92907d797230628545059a71142643ec448944d039e605428f9ae90496285c08f920f03e61b8c37298532e095e5e8c18a151366282c3159a490eda6ba4d029a713512460c50a89b3141618acd2489311122))))) (q (q (q (ReplayFast.packedGroup 6 0x5f04a4489332f3255fc1439807363e100c1d8958eb00f0a1cc038389363d5e6611a813900625a4ca4093972f324b249aa8ff71f2e44badadc28f11966d6c89151c1a38266ac50b8519023e6ba412593df046a04e411781cb03925e2cd91953f30b222a4a669033070a00c4d825859a7be6ba411a824b364654fc045985914221e94cd58a170a32047c09c822f03965e2c298852b33b66194abc99bf2efe2044407970f2c5a5334a358031290206a4b2c980f06b210d41d89a63040207b2d82db05365154fe0d2953ea99b285c28c811f299a022c298852b2cb2603c1ac90eb052a4e4c1d88389371653b48f7943eb647616450889b5142e146408f9ae904964f7c11a8139045e676cabc9b2330b228443d299ab142e146408f9ae904964f7c11a8139045e072cbc585310a56676cc329579337e5dfc408880f2c5a4bd4a358031290250b49d6828f2c3661c40bf83892c1161663d299ab142e146408f9ae904964f7c11a8139045e072cbc585310a560be41d098590116646403d836706ae0d64875829527260ec41c495c9371650fc01896d5018e698c76880e71e4d616650b8519023e6ba412593df046a04e411799db2af261644da9b2330b20be43d2926f3356285c28c8d31222e047c6fc9ae904964f7c11a8139045e072cced8e152f1614c42958c5121f66194abc955b191e66fc408880f103e369cb87962d182e53c4601932325ea405c7c68c592ce63474a359963279a66140188de730aa520491d93691ed56c8e45488a536464d6ca1695f72fb24e0aafbda0d2bee5202c2cc3a105f266ac50b851935d2092c9ef8235027208bc0e599db2f1655e4c2c88a936463f649ef9ae92af204e4bc599db049608d411781cb335661644549b23285a285c08f851926b6229444883a121aa4e0c88586850d02490c9a990cb24a64cc4b0a816b25594d4e9ef9b23285a0be450b9ae9049608d409c822f03965e2c298852b30ca4b249a994a33602285c28c811f299a09dca9497b12c8d6c06dc580433602639c9b14fd9b41a3f64afbd1ab006254a4abf585987420be450b8519023e14c4295824b046a04e4c2c83a105f21e9450b8519023e04e449b90d52bee58f4b0d9440b0b34bd4a3580311fb252041479859034a06a427e92f6a5eb4d6c97a96b8b357285c28c811f27be43ecc329ae902725e2cabc824b046a1e94cd5808b323221dcae8851907425032ae8ca11136a202ccc995511d92680c0f688a9109a07e410094cd2ba269f43fe83b12c8566ae3d28a170a32047c9ef90fb30ca55e4125813933561e9487d93df30ca55e4dae8a170a326ba41258235027208bc0e5978b0a6214acada83a10f4a4f7cc329ae902725e2cabc893721aa67d44da9135361a5f64454909eb3eb6ba49ef81392f16435449b83a105f21e9450b85190a6214ac1258235045e676cc32957933ea22a4d91944122164614754957f35f654a2adada0d235656d44da9993115254a4b7197c2ab6b285c09c8235341a46ac1d082f90a3256d44549b232a525b8c7ec55b5827208d4d0683a105f25814ada97071e5a4c4acd5ca11136a202ccc99551115266ac421884d26b662c47a59002adc700c4dc557c3a7be04e411a9a0d023e092ca4081a32f856ca6d0180c6ab6b581409c8235341a67d449c931336b256d4d9496e300626e5a991ca17027208d4d0691ab0742047c0e5803d26524c8ca4095912b6a3bfc17b97990a123c24d3f817f27dd5f6634286812fb2490acfac1392bee5814b1e99f5285955e6d74824b27be6814abc5b2994226ca4cbf57fdb37e246c408880f1e8146161d08a1727be08d487f90db0a5614c41a8834f35f64612b2ad6d32ca94a9e6c1914d254d57f62019706a61f284403d8367261d542643b9508a7bf092c9ef95fd2ffa22a487d91db049657f4bfe88a91416681449b98c30dca1b8cc31975d3239630e5099ae9340a630c87f83a304966a249ef95fd2ffa22a4505946702a64e141145467926e519ca45976b203245428edca13129626d4505893723b65b0c3d289250cd61994bae96652acd630ed74824b2ffa12143d493df2bfa22a4505894b2f2a6814c6195fd2ffa12145058a130f5222a44a59795340a4ca4b5b89372235630e49b892120325d74c618228b51357f4bfe88a914166ba4d44971520f2073c37286e32a266dba83cd7fd115257f49ef9a892e2a26d450590791426476ca8355138902544ad44d7fd35d261e4755824b090a1ea49ef95fd1152282c4a59795142668141d09a89045260bcc61d76b28cd4f7e3d293deae2b6814a8382f914254f7e9ef8a112bfa5ff44548a0b12965e542428a1305f26bfa9efca11340a284c1d093df05f2538a9efca1121f6284c1d09ae91b4e68146b795fd2ffa22a4600968f1416323c698894b049631449ef9879229a43fc95292511df212147558a0917220eec1d88e15305e4544b8a98c33506487411c8ea91f1a59cc937954f227a6decd4e9985279a305c6fb9023287a44fcc9483f527aa406c87a9009207a360cc5e919d23fe2852811c8a907e143d687a90231e2a6cea95ac3bf0a624ad2afeca1321f657f44da92232ffa22a4505942121f657f4bfe88a92446285c28c811f14160f4453f89370f4a4814afb866b0cca4bccb3290eb32da5674b165421942a5c34d64876728425d1ccb691af30a5) (ReplayFast.packedGroup 6 0x45bcc4e93e920de41649d95047aa3e4f84ba493e930fe411ac65d6ed22de49c69f49047a7ae411a81cc89b13ca271c4d45059a7ae46d488b8df72b8d40c690b8a8d2061404ea629558a35f3f7c8d799a4a0c341848099b6320b2323c81c8c149e5f4e4ca7e8356a98b094439f94c4a76f4edc8098f2f2ce63194830906d24ef3d9493b9a20a7a749bcb1952339c1648ca95ac4bd049e4ad2812d3b7204a4ba2780d027243e3c028dace0f236948ce7079232a76b38349da53d79c1a46d2a05cdeb28154fa670a93e8b17762ec9eb513fa27e4f5ad05da0b27a54f56c5d93d4b2af655c938596fb2de35e2b9dd73b142d4e9e9d398cab5a72124d695ba3b746549aa48c30f292162bec57955aab87570c50a5949b292284acb3d96731bd569e29595a6b2f30724cbc594b90f6652add1d01337455f867c692749e473c8cbf051d5985230acbed91d4a22320e441e9110a497492c8729a3c9eff1ad435c8f7eb2db2044cb64eeb877a024c12698133575404e80992e8acb35bcc96c549985320ee4a4c516ba49e4e4cc47563d942a127c8c851c78f4a1fe44a3957caab7283460b955ab5a756f44239ad2ac1f024c7da59199b4e5d2275ad7132c055d6644d97589d733ae475a553f9b064534a8f588bad8a6c7aaadd55b311556ce8a699dea7374e6cad99058b19f284c1dc98ceb5e36aacdc5506da0da31b2bacd2930cde19d4bac4e9785aa41eaa87db6327116cded9c9b37363d47064a691312381570e50b8df9222e4f84ae158658cde43dac39c94b30e54f7e93b987aa98f1ed43e4911aa97752eca63563fb0f649dc7905a359422202cd1a55a7873e08dcad35527aa4e4a8c93b8c032c7d414e6c1914d20a557563d295d4b16f300cc5b58018f4a6002d74d14d3279522e49b948a9d6b3ad4a405a39b4723f82ca4c39d329155e66c4926f32854706c269b16a1f7305487d8a0cb27f5524c9f4e93b7163a4ca4c50fb94163004951988aad5b5ab46bb593fb1c65a82d5fc34b357d5e46504824d2f21570e50a8de7222e570ac65cd313195623e506988f141147164f491c4a5d34edc974507ba0f63f82cedca1333b664fc87d91c1142a22444d9957935d2092c9ef823502726194117950f3326269cabf851f01163a5acedd3df35d2284cced8a13327e55e487d91c1142a26cc44893df30ca664c04589a70a3e6ba409c978b35e266fcbbf85310a56092c11a822f2a7e6464497960f0f4a413c50b91c70c465624b1e916b03523f94b2c8eeb2afd64fe9ef9ae90272284c8e08a1521f66bc4bc59865112266fcd6495791366269c28f99db049608d450a88910f4a24bcc9f984535ca1db4c009589359e6a8c50b8fe12dca047cbdb544da3da59cad78daf11426284403d90fb2382285444889b32af26ba412593df046a04e4bc59865045e0e84cc9944d134e5dfc28f808b06ce4c3c1ab835922523bcc1c4970d2afe00c4a1f80c7337205f4d015af1942243ec8e08a15112226ccabc9ae927be04e4509978b30ca676c2958531332651344d3977f0a3e224412581390f4a24bc8279ae530025624d678a17023e58f4d7881a5285a6dfc14792b2a383284cabc9ae904964f7c11a813921f65e2cc3299db045e14ac29881c92382226cc72950f2afe3fac1dc9033052249e44da9269337e4034c3888111d2e5fb49d681e52c8a3d7293cdae904964f7c11a8139045e6394a8781c90772072cac09279142159167a09292b1cb4704c72991914220e84b2258e5b1ca4f7c87d98652382226cb838da735d204e4bc599bf2efe55e463289b5201a58ac9349a7b129634c41258235045e676c70a8c512ab6323c3d298012f2a5ff46019a0d26263ef460b94f1324a42d493797b5202e3e34b3993cd330a64aca44893336b6379c6fb954f27be6ba409c978b30ca470444d99bf104a58ac4da85310a5608d4b499799272e13f4da791e8aa9f55fc14397bd363e2e44aa7992936f66d8cca899d930f6682c693931f244d63966b693df21f661948e0889b2e0e369cd7481392f1666fc40788112efe49a46c19579136a4034b159a7b129634c41258235045e072c0e499db1c2a14c42958c512ab6323c884926f0f4a64accc58c03341a4c4c7de98011bce305ca78992531ca688c49990171f1a59cc9e69985227e4f4c9ed90511d2200c4b499481272e4eb491589c7051e232c1ae98c70702474ca88522b9bee4f849f4910d276648ac706987f2e92547ca1e932907465c043e39b91273941466c181cb039255fc14382732f7a2e44c949b63333e547cba496ed27d244349d9922b1c1a61fc8288df71bd651accbd95bab2334f7c87d98651136369cd7481392f1666fc40788112efe58ac4e392691b0655e463289b5201a646404598fd2a923fbc4a58d3133b63854628824b046a08bc647910924de1e94948992b331660046f38c1729e224cc80b8f8d18b259cc9e68c6d330a60c4cec9a0b27a64f6cd1299bf2efe3fbc41283672dba0d64bff8f472bba474c8b5861d23d168966b6999f2a3e5d24d1296ed27d244349d9922b1c1a61fc6fb811f2c923b2408f96d09d933b24763957f2dba0e24cc85a259c1268948a55227a44e4a9ab83d3df238255e4d3d894b11366ba41258235027208bcbc585310a56676cc328a1107421e94c009795341a4c4c7de961f2e0e432ca5184fd2c0a)) (q (ReplayFast.packedGroup 6 0x27848e994d913c2676c50689550b22197c9a289b50b864a5499089912b71663e50497f3077a63dc8acd15921de0b1ccc758f7862651f4ce198f6acbb59743f38a09235a0ef4bd350f19136676c5058a0d0cbe522cced8a0d14266a6450497f72cba16444aa865f244a6cfca3890f1119255aa79ad9f127ce226cced8a0d1416197c5088f352dfa522a79ad9db141a284c5089a9914125fdcb2e87791416197c79a8a11229a360c6b799db14163004b478f43182a5134c9c8a0d2546284cd4c8b9132523d949e2927534ce2824bfb965d0ef231944aa865f119623246fb94d52186654cb7b9b3f191e51bc628999f32a254fcc3d96ad20a6402c91292711b4e64ea79acf35244a55acd9f97d69e6b676c505913d14195bf6ced8a1314164f9c5069a9914125fdcb2e96fd35322824506865f1192430c8969225130e4152b7ec77912aa5c7cb7e8a1512623cd47f1956b94266a6450497f733b628347ff965d12aa5c7c2c8865f268a226c9129b3f1eda43c4a39988111821fdcab59b12b3e34f9c50999db141a2554505878133e228241de9a990126093450894e735a61f9cc7d830f2226469cad29a34b1f7284cced8a0901266a64508824d2fe6226c93499c331f659048ac80b530264b94d5f973aa7cf4f9cc1e99db141a282c89e8a13142e073428799db141a197c4aa830f0f4a5ccc50889b5263a0f8cdcf93a108fa0b141639a13142a13dc88c9ba52a76408489690c320124bbc2278415218a491cb42531db3b6283489e8a1123d61e94ced8a0d12aa197c98e8a0d141244b42c8937533ce51c2b99ca1733b6283432f8955039a284cb9991b92b854f9e50599db141a44f45058a1333b628349f3847d058a0b1cabf91b914224e8450a912718ca676c5058c012d1e3d0c5098a17307a4f9c50682c5058e55fc8dc8a112742285462894df090a146423e9593057224dcaf591991ada34c49378c15289a64e468e93c7279a369c3d489550cbe4a8cd9f99bb21864024be69359172243acc9498a3318e3d946c187f534ce5bdc83a512794125fccbc880dd224d46e623e84850f526a648dc9b9d14124e4ca7e940ea7cf1e94505983d2b8628444da99db141a255450993e731f60ef481b809329ce24dc95599012be6428c7d287eca7cf282cae1952b1b0628449d08d6d33b63004b478f43182a51346329939141a4a8c5098b9132524f9c49b95eb1eca46649e2927534ce369cb1290ff3486485479e91332dee314483a53a1a4e652f2ae1ca13074243fac8acdf9142e28546f39117322963563d887af31a941d66f38df914164a8c600992932a241d4ccf951f27ba5d24c3f95c322763624b568b7f27413d56c7f95089e6b3cd47aa57338f4a5ccc8fc8a14b07b60f4ced8a0d227a282ac8ad87f3229604e504979101260ef412697a730263a9c82093ed2d615076aa5964eb07b282c509947d08fe12242438a1733b628344aa865f0a32489487f983d22b243bca0e83a70b224e4c1dd90df21d65d34d2c941326b267fcb859555218a4024d9899530d7667a4a56552b8f4a676c50694dd12aa284c5089703136a202c95598ff272654aac6ad7c531a9564e50b84552b2554ee50891eb136a63fc851953b2afa16242c79703212e3f7c85791a6a3b328442e1885723b1693e3fe907aaaeb28242c897f72aea5c7aa0eca130a725894a0e90fea61b5dfca835675b6d65c0aa0cd41931223f7acfbcf6d1ee21be28acca0902ba14e4a3e97f322b2024ccfb96752afe02c4986541da83a28444da8a15349e24fcd64949b25064ebc2df962f1f6548960ad815d0a7261e491251b381260ef48d9853902ba50ac7da81cb2ec602e4b20542b8a7251f4a155407942235bcca19406b1bf2e445048c5131bd638e81399292a93360ca26998530aa3f5c89f93c127b65d249ef53c19b06547c9e0954931c63624b50950ea7bf285c6fc91172ae565deabf9976a48f024492358df98ca637c60a8a0d27be5a32a37cc65182a282c60093e7325251baabccd831ada55e49e050fb98a243ead8dcc6518a2537ac9fcb7f327d449e50b91ab07a2449cd8d92ecad53282412683c7211a5aa2beecd6d33de4e246b68a112a3e4f04bee9198b26f5c5cd3a5a65942e445c6fc99ef34ca4f6cab99749327a49bcca1506da5d23054506907320d958fe60a8a0d31be58fab09ceb92fe141b68369613326d637e60a992931be44ccc57596788fa4bba818ca0d0cbe253481855ebabd6282ac9dcd83229a64ea9f3d027182a28345058c01254664a4c9b521d972248749f38a08a79f2e445049951279e659ad6dcd3133b24f4ac9fcc51141e44ecc9f9adab5d340949dd519da02e4eeac9cd1ed2775409681291ec9e033c048f65029a05264e2938d2712339501ea039ae92b654f4e9379a0ab29b34c4ca693d2aa4f5d24a935047a7b6411ac62d8c522de37dcc4e9117285d6416ca196ad1a8e6414cda5175a2ea2832c62d8c527ca4fa488693b327ae5c848da56efa7ae54fcb77550faa1e650a93ed3d524fa62ea8ceca151bca4674c655271a0b263146f393e5233a49c2ab9d87f2dda50bad6dcd8322766b6c6ca8d9731c650144329573274d68e6d1c9994ad5b34c4b56542fa7d24f5ca1750e5aa3e5d246b6926f30fe650cc4e8d8927d244ec83795c7236a4ecaaadd3892a4f650c6c4913b20b3) (q (ReplayFast.packedGroup 6 0x27a43d299db141a52cc4aa93e7046a654c804924920624974c35926f1a625b4c68e99db182a67cc5068b7f25d251349e393cd12aa52ccbef93e7298a47c46f389e90dc21e946c18c651722369c88e986b33b62834a59925d0f4a2554ca997df27ce53142c8903113d21b8411a8147046263ac127916b142226d4cf3965311363cccdb0977b345265b4a4988c92ad9594e43e93930dc228444da917933b628344aa9953201216449f38a13142e65e41e893f70626594c87799ff32cd4476b27911d20aa5074bb9892b1266285c6fc8c032aea1c94c479117325228446b6872710fa4874936927735654ac650492b1077a6a640a08145142240cc4da9179374d6acea1e9046a7ef28444da89e90dc2284cced97532e8e55448e593f713a66acc7e59321219616fcbb1900321723f9481959e7942226d4ca98a0d0b221b84a38988f33ce17a438996651efa67da8b5da9b2ae95b4e4f487a533b62834a59895527ce08d4a62995320125894924d2b1049a49240a39055142d589650983a30f4a676c50689552c4a43fcb27941d05765dccb69903322d561ae92e87a51b06676c50694b3206231944aa8d3127ce08d460a8c8f22ee61ac115911b14122e4412897890d0e164490f902718063e0cbd1944d3252661493a96411a3a49bc8f889331bce65f4ced8a0d14264f9ca59964123e2379c6478c1530d62e44813944d330a34c468e985512aa49743d29177223624cc937921f2f4649d411a822b2f121a1c60199291412094486190090b223e0c7e1824f2ca26b4481994ad2f16360c8188c650742569cbfb9879229a5724b8f94713462682c7d387f722663db4c408feb20962794b6f8da724a23aac9ed83b127f257148ff88cf118237dcd1e8b7f27c23f6c83693e92aa666848378f2127666534b77597d9ada50f489f93c132fa4f744f28da72eda5d2482c913b1b12650c9c499a116fe4872825d0551236285c453904aac834f9c509965135a240ccced8a0d296625543d2917722361f1caec924eb2fb28344aa997d20aa379c9ee99151b4e5d2292eca1333b62834a5993e7046a49745049641256209344f481472b7a49745049a99142556f650889b510163a84c7f9acb316646b4ade56839b4e411ac59c7a5141a25547c198b2b59728444da89e90f4a4474499892b2f1a2294a8d89550e726b2c8768f4b30b6663292ed9db141a52cc4aa93e7046a164443b94c51f0649743d297832afa1decb4186e113d2686495881472f1a447445397730f8a454ca5b9916ad07676c5069163142e25542c88a1329664f9ca628f8310ee49742e48fef0f4a55ec8f8823522ee5e2cd68986b22365a0c95c91050c125c0cbf883a128226b340b3980cb43321dcced8a0d12aa68644f486e1136a202ccc997472ee66332d0cca110f4a623cd4d9773343140c69f399db141a2854912d13923e219dcbc551f19122255489c917723e1411ed339046a7cf676c5068a0b27ce197c5099225129a40c4da0921704a246b4c855225b3b6283450593e70d66197c91281cd31b6560cbba822b14120944c445225b3b6282c5069225227a284c9f399db141a636c505865f2b064544aab8a170a321acc95e83d10912057423f923723662554504978922ea08ac804958d2afd48de50599db141a4f9c35992370af6465c3978731101626d4a5e913531aa5f14a918fbb2aa23d2c4e48839107a57ea912d9db141628349f3865f14262844d4c8a0912aa5f7cac1913d244a4542a5ed3e733b62834505865f2b06636c8a8913d091205740ad9690a7cf284c9f395951422676c50694bd129a0ee4505865f136a3ebc9f38a13297a282caca8a1134965eb27d7d1c125266c5c40885bf13c227943d4932125563ebcc0b8f7f298e48daa5eca0b27ce284caca8a1133b62834b1194bd142a4af489e55958772494291bca0b126e48daaa5d54b13d25652c75c23331d54f9e3d293e71136676c5068a0b0cbe67c4898948ab3e34f9c44d99db1416283432f948b33b628344aa99f1142643c4187851120421644505865f268a3cd49f396fd24e64e4c8d3937510fa594c83184892b4a609c89689b5126e61ccae7947323d6496cc695273b3b6283450989552cba1de4b8f889b136a49cca6c9b130b8626544f089e5361544c6ced8a0d226207240e581cf1426226ca0d954514260be4a835545942226d493990ff2b4a690c49b9b132a8a496c4f089e5320256e4b3287050dfa15ec8ad50f1a7ce226cced8a0b141a197ca4593e733e243c479a8d831426226ccc7939331ee282c9d08de71ada676c506889b18025a3c7a18c15289a31944aa8d313272197c2c8934510e621f46d392731a3a5694937976936266dec9e39199279a323cd8d89e134ce6614c1898c927b65f749c4974932865bb46c4913b22de4ed4dc293b32466502ca049405352a43ecc3d58f794125fccc7b9158b31f3cd49f38a131136663c9f399db141a284c4aa965d0ef243c479a889b14165c7c94a93e733b6283450989552cba1de48758a0b1e6a4e846f399f121e235b46c18c012d1e3d0c60a944d18ca197c951851f119622ec4648df71c125354861995323325bdcd9f8c8f363651f4bd1998530623144bde927535b6667c5c8951f32524f74ca893e130f65ab46c499df30fe4ed4dc293b32466571c6d3913aa52b3ffc9399b130ff2) (ReplayFast.packedGroup 6 0x144412696aeae7328343398955039a49641188a0904a21644ca98877314649fcb9c988f1ee21dec7b6871f0e265e6c7be89b50df1486e90d808d253566de27799b6a137284c81893e7039a5944d68909b0f4a676c5069371141253142c894b32f1645dc4aa911b34223edc4bd89952a323aac91299db141a255481881cd27ce5314a5985911f063d52912d225237e28549c983df2e62635cc3b90eb219656643f64fb7941a2554d08978b1f6e246c4cd95189d5761e4755985ca063676c506895527ce08d4509903124ba073c52e81cb0392458c33989e921a2506c3d291f11ff2441cbc6911b343a285c45288a71d421464d4c8a11136a445c1de809329ce5a047f280312d264adcb329253272e4c84964959929621c343f696cd231e3ea48255117b3b6284c9f3925d14ba458c506867312aa40c44f490d123e2506cbc687a5343a3fe450b8ea1353228444da8d6d1b06445c88d8933220e300c6fc8de718a23054cf98c6514122e442c897df30121cfcb1291bf204e64a46d38d1d10fa5134a6f9277278e5db493a9ab2b5331e94506867312aa4644d4c98212fbe1cfcbb995749d43676c5069163283619cc4f48a1324ba2974750916327ce6864d4c8a129d4328444da880b1d4263fcd6598b3235a1644c855a19b3b628343398a090e7e6862a0dd9db141a458c339895520624f9c4f490d124ba087c0e481cb039e284ca0d87a523e254acd4d8a11136a45e48779037077a024cd2892ab29ce285cb408fe522d241a42df9321302e46048949b67211a3f84bf98fef32ea1cfcaaf50efb3b6284c506895522c619cc92e81c90396506c3d2952b353628444f48a090b221cfccf3939310fa43bc1899a8727ed6a6e1d090feaa57676c5068a1327ce458c33991f124ba07240e5941b043e27a40e7903112aa54ac3d2941b141a19cc4aa89e921a26a6cab8930d238a285c1e897e123220e8411a9aff2d22450401895e522d2032476f90c90646031aa95ca112a5626d44059b75338623fc96089e91d42202c4da951b0f4a19cc4aa870d0e721c5c7c585bf20d2616c2c7900721da1f0c96552c19f06163c8348f4b0b7e21047c5871325815f865068a090e7e623a8b1d9db182a497462890170392072c8188c65141a255469893e71426323c8bb978b35a219dc93787a523e26c5c6f38c0322c628245c99337204e64a4a2694df330a5f84cd09a5f33b6458c509925d141a255450481cf21be284c8b19a991411437e50889b5101655441de8093109a212ca7390deb4bf360c81983bd3532697c5088d6d1a3a50f49c493c1227e369cca193dd2e923624c9f9058a2c74f9c5099177206249740e5978b2e261e94ced8a0d12aa6c5c601968f0cee446c49991f11bce49bcd688c8f182a314480b81c933e63194698859122c65724c448f83364a676c50689550b224f9c509978b0cee57247c1916322ee1e9488d94dd10ee4414d4c9702b64b360c81983bd35326bc4d2f8d6d142e37dc68e9b2520ce27946d39a012452669c9e6976d1dee0e9cd3397bd27b6077c285851718f24754a8292f9272a6614db1943d27124392ae4d16314264f9c92e978b33b6283433b895522ee1e9488d8933125647c46f3926f35a2323c60a8c51202e073ccf98c651a621cf43a285f52b9255ecb8f90eb1f4e1fdcd9790ed2dee419ca8293cd330a6154c358d831dd66a648e68a171bee35b4c648fd72d05458eced8a0d0b2240c450993e724ba072cbc5867712aa45dc3d2911b12666c5c60191f11bce49bcd688c8f182a314480b81c918ca34c45c8902732525134a6f99852fc266848b18d83206649b4c448f832a4e676c50689550b224f9c509978b0cee49b47c19889218649740e49ad122c640cc6c18c8f182a2e44813944d330a34c48bb81cb2e261e94d8b8c033252319462894df3342676480b97e1223624cc49591f11bce49bc7f581cf07425fdc8a695c92e3e51c4d6d8fa720961fdcd978f6d1ee262044f296df2712369c80f963327b65464a9f897913065d249ab99151f322304d1e5527942235b44da999f227e46fc9c9887d34be369cbb68d1d27b6547c9c49526a37f28342c8971f220a46fca38526d942649740e493e735a2458c8198d8333b62e448138c1522ee40c4bc587a5141a2554d8b8c033252323c6328c5129be668480b944d2fc2661433b911b126624ac8f88de724de34c439e874524da676c50687450e7a458c6c18c8f182a2e44813944d330a34c49f38a1322ee40c492e81cb2f165c4c3d28955362e300cc948c6518a2537ccd099d9202e5f8433b911b126647c46f3926f2b4e5fdc8a695c92af65c7cbfa9adb1f4e1f1cd9790ed2dee4e247fd96332a7e4f74829996f352a61ecca88c2918565f6cd9b91f52139414e6f3905320b2369cc9d526d942235b4936999f35b6547c9ee99df2bb2369c92797491a3a556acefcde724de34c4d97938932863624cef90591b4e44ea8b1cc8f33b630545c89027289a661469893e722ee4974bc587a5141a2554d8b8c033252319462894df3342676480b97e10b2219dc88d8933125647c493781cf22c65e0ca6e8877329655f47d391050fee6cbc3de93892c6661ac7c198b322e6675c7b8988116fe58fc8f193cf280235bcc829407327a64549ea900ab0d73b544248fbaa4bb4f9c11a8a1324ba61ac37092b130d6)))) (q (q (ReplayFast.packedGroup 6 0x667c93e93db27be55e4ba44edf982a409c97c8b911dbe5a82cf2ca1333ca0c3cced8a0d29ca679481893e7361e3fe29f3ca1320624f9c50b91eb1f020ee48be829905860afc7494f819f02284450b91eb2062284c9f389b5101665628f5cf81142267948f58f81142240c4a718a13142a1db449788912aae62447ba4f81b3ca3e0481854e5b3ca40c4a72937114264f9c11a822b04a249040a296512716676c50694b333ca643485e830f20621e941dc95950a2252b41278a1123d626d48be9b6b29c63efccac923122020244bb198d7129a226c8db91c3219602c4d5282d905a256bcaac9001231268e29b8ca1327ce08d4115825124820514b28938b33b62834a59990d33ca0c3c81887a52b2a4dc4a56824f2d4e284450499b7136a652cb3a858529c63efc9189763129a4a4c8479aa522363f4c8ca590db3ca40c4a72903133ca284cc868a15061e1e941dc93e733b62834a59938b337a285c14c850d13662244d72955d2c0e284ccf2830f20620ee450a990d33b628343d2889135ca55744d9892f23b267947c09030a3b328443b691d8ac0f0d747c09606a3b34764a5d59b7936a284ccf293e7046a66dc81899db141a07349b89ad122ee5654a59822b295a2824128824f3296555ca719231129a18d4c819743252645d49a6858b13c267ec7a59522a4630e6c85e8a1724624454cff84f32e564a14b7992eaa4630e6c85e81cd142e143c1e999ff24624a14c9b92f12aca0a4cdc559e5942640c41dc99e527ce676c50695951422555c79b867313d2692c9498a17053265e4dba8f3b142640c4aca8a11136a3cdc370917933ca555cd2599db141a19cc4f49293142e0a649f3997936ea42fc1dc977f34566b8c1a950bf942640c49f3959514226794aab8f373496676c506867313d24a4c50b9979217e1cfc4da9959061a0c441c190332e2657948d689551f053cee50495e935756dd69f38a132062565450899e52aae3cdcd2599db141a19cc4f49293142e65e437089b52d4e6dd4cc98843114a3d2ca918fe52066656279bd9e51e6e3cec50990312b2a2844aab97231ada676c506957727ce08d46479ad122a245dc33b814120661e94d168d1d34ee404c6c18da722fa0afca4c8a171bee253431a99bd252645d46f389e113ca4a3cd8b5a77941269dc15f9228a027284c81896a727ce6b4411a9151028240ccced8a0d0cee565450899e52aae26d48be9959057e285cabf894d1396226c80959e58f4a6792b03ca11142a24bc3b69607297542fea7190bf21fd679681893e71426676c50699e52c4619cc4f4909b2cde0b0c15f981b356e285c50a99792931426eb1186e133ca426c50889b522f227a4509903107724f9c11a99db141a6c54d289753142a285c95e88a9256a65e4b8b9959061a0c44819971336323f94af4803121d241a450483a7283e16fcaa5809526425204b849b34ac4767946c1909b1ada2844b118d1d20624f9c11a8a1333b630545068c8f22ee5e2cd688677028240ccc67966f057e56046d394e334ee55fca4c937b074e0e6c5048b9104565314a568a171bee314405890271e02093c4a69293337a3e34b398b7f174a27844f28a151bce66148399ba323fd633e50999e527ce5e2c0a09ad12066676c506867722ee323c6c1909b142226d46b696231a3a40c411a8c151b4e633ca7182bf2b020e9c1cd9a772afe52647f3937b14122e4411594c5295a285c6fb91c118a202c48138f01049e253494999bd2072300c7c6967316fe2e944f08c65142a379ccc2939b23ff47fcbb799ef208e4664bb693d0b3cb426c508903127ce08d450996a733ca1b844f49825238a5d4cbaa9747142a285c28f99791fda49fcaf49032a4ff229450889b51426676c5068a090e7e49fcbb994c129264b0cb814feda06222a4b8b93e7142e65e45088a1333b62834b3a8fed298228248a4824d315269d4ac0808d32d1679650993e72f166b440a0903320624f9c50999e531520afcd3b59e5942640c484d8a11136a59d4ced8a0d2d4e679450a93e72f1619dc5049089129a226c93481cf298a3d44c285089b2b2285ab81d703202a4c84d219530a9832294339977329824222d8bcc1533e6419c50692e9289a6614bb78955208e6c5cc5b99eeb2b30ee48be9b1903960244cac937ab3cb4f9c509978b0282426c5089ad1136a40c4b53892f0eda679481994e2a13740c4aca8a12ac47588c8185a2d94260e8c81882b5345940c65099031061e284c3d299db141a426c339903112aa4f9cb278ff12fbe28241de92a501265a8cb578a1129ce471c4da8f832d9a4d3c88d95af2a361ce4d6594ff2679593e8188511039a284c3d299db141a426c339895527ce08d4b279031039a1e9484d99db141a25549f38235028e5a8c118825122d6676c50993e7046a40c484d87a5028e2844b9c8a0d0ce62554b518a0932a640242c881cd0462094489c99e7136a47ac50a939326ea6d7c85c94910122635cd5291b721d621ac9b5564f93d2593c9499869342256bcd0e88a512fa285c50a92011eaa0ef4a8a809324b20934a7381452a766bc4bde96db243643ac80094c526d53d56506867312aa446c499892b2c9e229c45289e90dc228242c894c52ee63d549b099e70e4a4e4c43991a70e4e288c7ab80951ed264827abca0914222834a0f8f572926531cc2056af8126) (q (ReplayFast.packedGroup 6 0x5aea89ac849108e6bcc87b560f877a65e4b0751619426679429c99db141a44f45058235340a25548278a15142e14c4295997922c2146489a97910cee19ccb4099db141a5e443398c8f0cee44d4cf29a05142614dc8b08539227a282c50b8955209e2854cbc82351bce300c9378d3128d635b4a6e803d006234748198da733e62e441de9aab32ed5376a6e8a1333ca14e4ced8a0d227a5e4433b8a0b046a68144aa904f142a52048b091350ce6323ca358675142e14644da85310a56093404983bd045e3b740e799bf200616fc99091812e124234cd78385260d53765c88a1333ca14e4ced8a0d227a282c298852b2f2219dc11a9a0512aa413c50a948132c2458489a8673191e51ac6b68da72f455a0650497f3049a024c1de970b045e073c0e599bf2d0222a401894dd29023b7484659f3982a67cc83393cd31c55e8e6c1926f1a62284ccf285370a72676c506913d18065a3c81397a3279a699c60a944d330a64a46328a0b340a25548278de7142a4f6c9ef974918a2547ca6f99a1333d51ae50b85191426679429c99db141a44f45059a0512aa413c50a997930f251acced8a0d0f4a285c28c8a1305f25d6cc3c83a11b06679429b8539227a282cd028955209e2854cbc8c032d1e08d4298852b182a5204afa99d3172264a492688a932da5c6ccc58ee12b3a6e44875838931160d72926cda724de34c450999e50a6e14e4ced8a0d227a300cb4797a3279a3054a269985229a61e417c83a11416285cd028955209e2854cbc8de70f4a4934cec93d327b64f7cba4951f2c664e2468e96552c7a6e42ce9c2f9049a024ccd78edd33a55d6e045975b1e5e0d62926cc6533423144a6f5791a26a285c28c8a1333ca14e4d0299db141a25548278a15227a282c3d29a1d21a25e4492699e5340a676c5068955142614e489e8a0b209e285486887a5343a44d450b997905f261e48c8911b006e00c485a8fdd286e0a541c49870a2376794d0291611426676c5068539142e2554827913d14161e94d0e83a1046a14c42959308a49b35b450999e50a6e676c5069a050a724584ba3924d114a25543d29a1d226a3054cf9904f1bce285489e8c03141649bc6988da72236432c2df99d5331a4ba49ca8d1d1fca51349e393cd1da6552480a9917191d3b4e50999e50a72681429b99db141a25548278a15142e14648659763227a282ccbc8fdd052a6e349378d31182a2dfc974944d33e6675468e93c7279a300c9ca85c3046a379ca98930b070a0e041c38ed335e265c45c898051eca54b48309854a23728342c887a50a7214dc4aa911b126624acd029747249a229450b8519136a44f4505904f142a65e499095992e3e1fb4aa088731f5241343c593fb23963b544348fcb33d655448198fe524f95e4650497912fe6093404983bd01ba46aca6e8fe1020e64c476e821d2e69537650b8519051e0d5478292eca26b284ccf2853722c226d429c9a0533b628344aa904f142a1e9489e8a170a6214ac89a94dd0cee19d47a097c50b7e2694421884d2642628c7518a0901ba5fcaa6ed1611426679429b91350f4a676c50694dd136a14e4d028955209e285489e8a0b142e687488d90d123a62824bf98093077a0374a73957d0fea1f043de9b1d1e46616c8b285bf107e20ec97edaf333194c2650a9309260e0cc4197970b25f9616e3d2895522364c84acc985b24fa44444d251d3926624ac4da87a5141a25542c8994b10ee55f48e991050fee1ef4a67950931664d3c39e924aa2c3284ccf285370a72676c506913d1416285cd028955209e2854cbc82350a6214ac50883a122c219dc28c82f930f255bc751978328d6676c5068a1333ca681429b8539227a25548278a15141608d450891610cee0e8417c956f0a5614c450b8ea32f06360c8a698790a3219cc6478d6f32f2300cb4787a524de34c460a95f5289a5e8ccc293cd34ce6bbcd028955209e379c50a913d1416127ca1e953f27ba6462d77cee12d765954dc8546b806e00c4a358fdd286e0a541c49b8d363d3a8e28c8a0b14125fcc791824d01263a8c08381171dba5cd40f6849935dd5e0e50b851914161e944aa85912f0655f4875884d0ffa60544549b8d2c2641ea8b0ca1314220e84cf28539340a676c5068955209e285489e8a0b0f4a285cd0e90d12322652428c82f92ade3c8c8b099db141a164450999e50a7268144aa904f0f4a687489e8a0b142e28548689191247255f401b9a4ea473284ccf28539340a676c5068955209e1e94d0e913d1416285c50a90d12322446c499892b074208d4298852b0b225e0cca588772afa43ac426883f109e4c2498387f70ffa474c865970b20f648e4c1a8fc729066cc499592b92a121cf47c85161ad7600dc83d8fe10ffa0a3caa09b1ead77360c5098a171422679429c9a050a6e676c5068955209e28541d082f92ade3c8c8a698790a3234746b7913d141665e460a99f318065a3c11a8de70f4a49bc6989b910712369cb5d8c8f20ce4f34d3393db27be5d24a8f943d330a5134afad0271dbe57d45c856bb84463f1cb5d9520b723282c11a9b91286e5c7cb8987fd29024584758907a9e471464504979101260ef47915919b2324f7aca4c955209e1e9489e8a1522361f1caa098792caa6522762c37906aa3b1476180c6a49b65b4926527d8dc61b94801924cb0ab34c4c2a8d6d2712) (ReplayFast.packedGroup 6 0x3a5cd0288a9142e676c50685391db20f5c53f83d52b9626d489e8a0b046a45841dc82991e5a52641c2977f062240cc91699bf302a5c4c01881cf0a3e54c4cc9822f25e64c840f491812a4152664548a1333ca14e4d0299db141a14dc89e8a0b1d2e3b647968a1733b62834cf29a05142614dc29c8e971db20f5c53f83d51152572c89e8a0b046a45841dc82990a324bcc804999329320d4c7f281452d2607940f49397045e1b84c1f907cb32722a44da880b33266054421884d2642567486597792f8969d6ced8a0d33ca681450985370a723a5c76c916134ea285c14c851927964bb4dc696a8b4eb67945099a752cf20e14bbf830d062264dab3cca1333ca14dcd3a99db141a681429c8e971db2458450b8299077259e2c9bd9db141a6794d028a130a6e14e474b8ed92b9626d489e8a0b046a45841dc8a1705321464dc5993700623b148cd5679942e1464dc69678b4eb676c50699e5340a284c29b85391d2e3b6489e8a0b046a458450b82990a6214ac28c997925da6e34d3a970b209254d41c29b092065412674b8a1333ca14dcd02880b2e8e676c50685391db2572c4da913d141608d450b996d302a210c425884d2642567486590491fbe59a4bb191651fca162c1c283872252579cdc555359d2e284ccf285370116202cced8a0d340a14e476c95cb136a44f4505823522c20ee450b82992a6a6af47a593211d9e400c82497631fca45947e89b8a9db328544978ed911221db43d687ab32da5062ae5d13d1416284c8b083b9142e679429c9a0533b628341d082f9342e3b6450a95cb25fa3a64ac4981d115247ca74cd13d25fa458450b8a1333ca676c5069a050a720e841dc82f9342e3b6450a95cb1d3222a44aa981c9d3344f450592fd1d32284ccf299db141a681429c83a122c20ee417c9a171db2405450a52fda5fa284ccf299db141a681429c83a122c20ee417c9a171db2285474b913d1416285cb0488a907ae10cc7969bab25f657b2b04d2fd14266794ced8a0d340a14e41d0916107720be4d0b8ed9142a44f450591f3942e47ccb0452fd94266794ced8a0d340a14e41d0916107720be4d0b8ed9142a285c97e88a907ae6eac50b82990a323ab48e852fd94266794ced8a0d340a14e41d0916107720be4d0b8ed925fa285297dc32b06524bec85a5baba2c2284ccf28537340a3a5c4da9993039e6eaa97eca170a3247ccc9b4e979426458450883b91d2e0b8486d581d941600dc1d082351e5a4a4433b8eb92cfe6d94063810100ee607274bca1333ca458489e99db141a681429c8a1107420ee417c9a171db2285474b8a0b11523cb497e4e979426284417c83a133ca676c5069a050a7245841dc9a171db22854ab7913d202a282ab04ca172b960a6428c987937166e34d8c97132c12580c74b52fd9422285cae583a1141608d414c851930f26e2c7569b192e265a4cb0195fca02b285cae5851932f261e4dc599372b023ad289ac7ad309a5f147a58843134944f6ced8a1333ca14e489e8a0ca2c3285c50999e50a6e14e4d0299db141a255489e87a5209e282c50a91612efe44d401e901500624bf4d0e89b51022203c6d399f92e1e3d04cc68939125624cc45489890b1e63b48c88d6d33e60ef4d7980312fe6024cb0780ad29dd6bce50685f135e643accbc9abab3e734745068955209e379c50a913d180649bc6988a0917225dcc64799f2a32300dc80a803d142a283440f881b10464644ce398390ff61fdc3fe907b1fde47849c882512d9a4d3c99e8ed514120ef4b525a1db3b62834cf29a05142614e429b916125fa360c89e8a0b226a00f40188955209e379c50a926f142e2844d0e8673191e369c7808b9130f2583ad0eca1333ca14e4d0299db141a25548278a15227a282c89a8037142e4584bbf8a11074255bc8d592fd00621e94d0e90d123226d64871961f1fc2298c0808077051e5e841c49b1ea5fb25544248815102e211c97e5135a2c2284ccf285370a72676c506913d141608d4d028955209e379c50a8c0324de34c450b85310a56305489a880b1b06369c9848d6d241234749ca8c8f044652045bf996125d24094d749673278e4f34d3393db27be5d24a8f943d266e284ccf2853933b6283489e8a0b046a68144aa904f142a4e5464782232902458489a880f0f4a2044b8788a7142e4c24cc6858f11523d04cfc977f0e7e654cbef98092ee6645c0e091f50f9e1f14aa087ed21d6566cd3e839b2a624c1c94c91e72f523c3495f533794122e4c99b93b6a72b482468e99db141a284ccf28a1722c244d429b93091ada2554d0285391b4e202c8278de7142a44f4601926f1a6230549749ae9272a419c9e69548a413676c5068a1333ca285c8b0913510222554d028539101e66342c78fe50f4a67e4405913d1416413c50a92090f8e55043f690eb1d254c264088955340a14e440787a52e1e22a489e8a0b046a413c298852b07424c2289ad9db1426679429c8a0d227a282c11a9161142244d4337867521ee35bc33b9a0512aa413c50a94810ce6323c6d3914d1426679429c99db141a44f45058a170a6214acbd1851933a62e42780cd1d142245346b78d31182a409c780993920ce4f34d3393db27be5d24a8f943d2ce6661289ad9db141a284ccf29161340a14e44aa9291114e44d48278a110f4a687489e8a0b142e285486891913292))) (q (ReplayFast.packedGroup 6 0x458444d8539340a676c506971b32da68a4b22571b9426679429c99db141a45844a6889b340a5c6c8279109141608d494986772d1e14c42958a112baa00dcb3f948108065b12aead16133ca681450985392baa379cced8a0d0a6e226cbac8da71b0628448a68d6f1a6249bc60a92932212282c80b93bb1ff2323c4a683a10f4a413cc0098792caa347483393cd34ce4f6cb4794871df20e24b8d82350cee4ffcab99879141608d4dc5843900623b84d8f55739bee55ccba4951f287a6614afe803132ee2e44813944cabfb28441d08ee12bfa4aba80bcc51202d5b1620396c5262d521e50983a133ca681429b853922c26004499889b0f4a521cced8a0d252619bc33a894d21b666c49c9954114125974cd287f70b2246bcbe29815141a28242c898d1119244bc9438f9d271e3d8495c5815b02a269c7ff8f630e7a4952827ca1333ca14e4d0299db141a45844a6904f14295a3e50999e50a6e458444d99db141a14e4d02968f05f22844cb69a292c895a3e50999e50a6e458444d99db141a2534298852b0a72681488497591ff24a4c50586770cea19bc11a968f07726e544da8ed932da66fcb32998d309a073c8528feb2b3a1d8c796822f0a3e43acad58353012207a4c5395811fba00c4b018ee12dea4744b849b46b72b0ee429c9109141608d4d0292930cee226c4a68a1107426e54d0b992b21fa285449c954d2ade438cc0e8fe0ad1f676c50691611426679429b8539340a4a4c33a889b129a5a3ccb69a2933195a3eced8a0d1426679429b9161113614e4d0297591b4e57546f38a15129a5c6cc0087a524de34c48848c032d1e282c11a92930cee3fe46478d83182a28446b783a1229a61e4b2a8d1d324a3a74d9c803736ca3ae476f8c5123da3e34b3993cd330a699ca1e93db2a7e5d24c62993b32864e24814992917220ef4049824d01b5649650999e50a6e14e48b091091416676c5069a05252619dc11a95d53002253444d971b1422438c3d29759142a0e84c3c96551a3a55bc8a68d6f1b4e379c9378d311ff2323c6c18c15324a3f8485a827d18a2405c8ce918d20ce0e249e69b1f351e699c14794db27b637dccd49504a31b379c6d38d83229a49bc6988d1d182a467483393cd34ce4f6c80b8a15324a0e8450699b1265e2e44aa090270ffa59cccc2943d2a7e5d24ab98df7231a41ea871ca15020e438c7749ab8aa0b55cc63297492a0a4f22b2ac7c72caa3b9a8b0ca1333ca14dc29c9a0533b6283450b916105320ee489e8a0b046a3a5c76c94132b126e3445483d532da662cc32880f0f56674479684072d263a4adc6db8d33b62834cf29a05142614dc29c8e971db244f45059161142e65e475a8a1322c26e34b6c913d1416285cced8a0d33ca681429b85391d2e3b64cbc8519182a300cb479b3925f264e48f68e9d1d3654b401b941309525624ae58d6d046a0ee414c85310a565ef45099161371a5b6450b8519227a282c01b94132b12676c50699e5340a14dc29c8e971db2572c4da8235053214c4295880b2e8e4024ac394c32e164c1c9859a430736432cb79932123465204cc19129028a0244c969b8aaf7b5ef4c38835317220244c949b1932ae4a4444888a5114e379c8b288112cca369cbb3932f1e8261347f28d1d073667e4ce08b7f278e45fc49c893327326884bb792e120123ca48ba967b20c21d149478c8f34ca637c83252e19416285c14c958729865bcc20c92e0a2cb44f4505803722c2285ca0984a92b96284ccf28e97136a08d41dc85310a5614e4ce8912922ca665407693072616690cc0c5291b2da662c9488feb0cee580c7495165a2ca690c9974f29941a3ca4c5559bf8a6e14e4d02996d3316203ccdf5b8da8265624ced8a0d33ca681450985370a723a5c76c95cb136a44f4505823522c20ee450b82990a6214ac28c9979371a5fb41c2977f061a0c4481997131fca57a40188a092a62520499097091d8a26d4d02986510862294be295509d8b3b14d9a91ab012a530c0f281e9045e670cbb99aa720d15fb6ced8a0d33ca681450985370a723a5c76c8a170a32458414c9b8d227a282ccbc94132b120ee4bf68a1333ca14ac2988a1722c20a641dc94130952676c5069a050a6e14e474b8ed90a326e34bf995892b9644f450582352122676c50699e5340a284c29b85391d2e504cac498651db2285c298852b2e1654d48d55091a1225d1abf6d7ed30e23f847828efd1022203cce08fe533195fce50497f301264234b739698ae8f26d44059747141a619445291351db2652c7dd8a0d3296202c4da81cf0dc21b94be299f90b1624cc5068f41077245d4bc282510e7a08bccfd932121965d8cd8c9713265e64b4d219a969f773eec4d288431e964c8480199f921963f942c5892b2ec65e14dc5873d325a484cd4b5865b2da662cc32884d2b39619694898150cea6192a09d4130f4a5262a09d9db141a6794d028a130a6e14e474b8ed922c2285c14c941334ea44f450585310a561464cbc92ed26b2596450999e50a56285c29899db141a681429b85391d2e3b64b85844f22c244f450580372b9626d411a880b260e4c2c1c2839b33fe432cb7990c526424b640f09982acb33ad4b858519046a0ee414c8353012207840f49b19265e0e6cb2c99fe9d6b0e2c18683111d6a40cad3ada750f4a5262d3ac7a534e9526650999e50a6e) (q (ReplayFast.packedGroup 2 0x5d66ced8a0d14264584cf285370a72681444d975932da68a4b2257599426679429c9a050a6e676c50691612eb25c6c1dc904f22124a4c33b8ff9113625342958a110742685c87e83b90742685cc3c8a0b046a4cbc92f82c3057e5604c389a6d2afe60740808365216a08bcd5c81bb21895c6e50999e50a6e) (ReplayFast.packedGroup 1 0x141e281c50999e50a6e458444d99db141a14e4d02975905f22844cb69a292c89)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a000004000001000000000000000008000000890000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a000004000001000000000000000008000000890000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a000004000001000000000000000008000000890000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 55, 59, 87, 156, 182, 205, 207, 218, 235, 243] 0x808000400a000004000001000000000000000008000000890000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

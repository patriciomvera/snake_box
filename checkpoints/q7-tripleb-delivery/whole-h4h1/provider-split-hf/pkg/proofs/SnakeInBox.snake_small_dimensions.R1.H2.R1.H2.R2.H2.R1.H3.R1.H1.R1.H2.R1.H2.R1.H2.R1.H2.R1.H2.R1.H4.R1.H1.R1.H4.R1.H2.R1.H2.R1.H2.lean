import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1386694d0)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xb215c2a819) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2b3)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13625c49883) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15b6af292)) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb155b2b4)) (.fork (leaf 0x1622bc56891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x144858)) (leaf 0x1e234467891)) (.fork (leaf 0xce19431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x110619268)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1508f0)) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11e88c)) (.fork (leaf 0x1822e45b899) (leaf 0x12be50278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 38 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(start h 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 48 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x142854)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xba16c2a81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbe15c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1656c3584)) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d439835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb956b236)) (.fork (leaf 0x1762dc598a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14fe9828c)) (leaf 0x1be35c6785f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762bc5588b) (leaf 0x11562326a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1816fb2a8)) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120890)) (.fork (leaf 0x1822f45d8b5) (leaf 0x133e6027c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 51 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 45 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 59 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13b66f4dc)) (leaf 0x19e3346588b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1616bb296)) (leaf 0x1f23a473869)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb5563234)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1458da)) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1a432863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x20238440861)) (.fork (leaf 0x1622a452889) (leaf 0x13583a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17a6ed2a4)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (.fork (leaf 0x1722d44c839) (leaf 0x12fe5827a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 39 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 50 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 57 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x142e7e4fa)) (leaf 0x1c2344678cd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1941a825)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x14e8ec)) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11d80a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x148860)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x11862926c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1568fc)) (leaf 0x6a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcd593242)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x13666527e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 41 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13a66d4d8)) (leaf 0x1a232463889)) (.fork (leaf 0xc21642a849) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2bb)) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x15e6b5568)) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb355f2bc)) (.fork (leaf 0x1e22c457891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14968b288)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11161b268)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x176ee62a2)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (.fork (leaf 0x1f22e45b899) (leaf 0x12de54278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(start h 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 49 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 43 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 56 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x141e7c4f6)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x168eca29a)) (leaf 0x1da3945686d)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbc5712e0)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1478de)) (leaf 0x1ce394718a3)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x184f022aa)) (leaf 0x5702e)) (.fork (leaf 0x19e27c4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcb58f240)) (.fork (leaf 0x17a2ec5683d) (leaf 0x134e6227c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 41 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 52 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 60 6 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13de74282)) (leaf 0x1d633c6588b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722844c889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1626bd578)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11b806)) (.fork (leaf 0x1762d4598a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14d69328a)) (leaf 0x1b23544c859)) (.fork (leaf 0xd219422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x11462126a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17def42a6)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15224444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758730c)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x13e8cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 50 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 44 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 58 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145e84286)) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021842f859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c62cc51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x14f8ee)) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc05792f0)) (.fork (leaf 0x1722dc5a899) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x157ea8290)) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1578fe)) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcf597242)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1376674cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 47 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 62 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1408d0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b21642b849) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2b7)) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x15deb4294)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1da1b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb255d2b8)) (.fork (leaf 0x1622bc54831) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x148e8a288)) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619431843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xda19426845)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x173ee02a0)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc357f23c)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x12ce52278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(start h 3 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 49 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 55 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14167b284)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xba16c2681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4781f) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x165ec4586)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xba56d236)) (.fork (leaf 0x1762dc59833) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x150e9a28c)) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13683c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15587a)) (leaf 0x4f01e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xca58d240)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x13466127c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 41 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 51 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 45 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 60 0 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13be704de)) (leaf 0x1d63346588b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x161ebc576)) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14ce9228a)) (leaf 0x1b235464859)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x113e2026a)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x153876)) (leaf 0x110a1f)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc6d8623e)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x130e5a27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 50 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 44 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 58 0 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 4 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x144e82286)) (leaf 0x1a233c66891)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c48821) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x16ced229c)) (leaf 0x1de3ac738af)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbf57723a)) (.fork (leaf 0x1822e45b8b5) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x156ea6290)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13783e)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x188f0a2ac)) (leaf 0x72064)) (.fork (leaf 0x15e27c4780f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xce595242)) (.fork (leaf 0x17e2ec5783f) (leaf 0x136e664ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 42 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 53 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 47 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13ae6e4da)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xbe16c2581b) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2bf)) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b893) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x15eeb656a)) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c436851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4561234)) (.fork (leaf 0x1622b454831) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x149e8c288)) (leaf 0x1b235c6a899)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x111e1c268)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x152874)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (.fork (leaf 0x1f22e45b839) (leaf 0x13d8ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(start h 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(prev h 49 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 43 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14267d4f8)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc217c2d857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1696cb594)) (leaf 0x10f1ed)) (.fork (leaf 0x1ea1d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbd5732e4)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x153ea028e)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x11762744c)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x185703604)) (leaf 0x5d03a)) (.fork (leaf 0x15e27c4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x121812)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x13f84e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 41 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 52 7 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 46 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 60 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13ee76282)) (leaf 0x1a233c6588f)) (.fork (leaf 0xc21742d84d) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14c8e8)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x14685c)) (leaf 0x1c237c6789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762bc558a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x154878)) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc8589310)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x13365f27c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x146685286)) (leaf 0x1a233c64851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1348b8)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1706d929e)) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc157b2f4)) (.fork (leaf 0x1722dc5a839) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15a6ad292)) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc758e3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x18c7112ae)) (leaf 0x2402803004003004)) (.fork (leaf 0x16228448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x122894)) (.fork (leaf 0x1aa334648c5) (leaf 0x137e684ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 42 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 54 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 48 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 62 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x140850)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2b5)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14a8e4)) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xda1942682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1622bc56831) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1448d8)) (leaf 0x1a233c48851)) (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc538a3) (leaf 0x110619430)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1736df2a0)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc2d7e23c)) (.fork (leaf 0x1822e45b839) (leaf 0x12c651278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(start h 2 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 55 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1428d4)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be27c4d897) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x165ec4298)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb9d6c236)) (.fork (leaf 0x1762dc59893) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x15069928c)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x115623444)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x181efc2a8)) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x133e604be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 51 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 45 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13be70280)) (leaf 0x1d6334658c3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b817) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x161ebc296)) (leaf 0x1d239c64869)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (.fork (leaf 0x1101b1) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c69128a)) (leaf 0x1c23646a859)) (.fork (leaf 0xda19431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1cc32863)) (.fork (leaf 0x1722c454889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x17aeee2a4)) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc658523e)) (.fork (leaf 0x17a2ec5589b) (leaf 0x13065927a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 50 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 57 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1438d6)) (leaf 0x1e2344678cd)) (.fork (leaf 0xbe16c2781f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4c821) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x16c6d129c)) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21dc39857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11d88a)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1488e0)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1887092ac)) (leaf 0x6d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xcdd94242)) (.fork (leaf 0x17e2ec5789f) (leaf 0x136e6627e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 53 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 44 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13ae6e280)) (leaf 0x1d234464889)) (.fork (leaf 0xf21642a849) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2bd)) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15eeb6294)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (.fork (leaf 0x1622bc48831) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14968b514)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11161b434)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1776e72a2)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (.fork (leaf 0x1722dc4c839) (leaf 0x13d84a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 49 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 43 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 56 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14267d284)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1696cb29a)) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xea1cc2a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbcd722e2)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15369f28e)) (leaf 0x1e63ac728e3)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x11762726c)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1857032aa)) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130830))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xcbd9031e)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x134e624c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 41 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 52 7 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 46 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13e675282)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x124818))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14c868)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb7d68236)) (.fork (leaf 0x1762d459893) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14d693524)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x114621440)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x17e6f52a6)) (leaf 0x2023fc60881)) (.fork (leaf 0x15226444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x132e5e27c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 44 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 58 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x145e84506)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021842c851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x16fed829e)) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x149862)) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac738e3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18bf102ae)) (leaf 0x610a212422843084)) (.fork (leaf 0x16224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122814)) (.fork (leaf 0x1c631c61883) (leaf 0x137e6827e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 42 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 54 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 62 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a66d280)) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b21642b819) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2b9)) (leaf 0x12620c09803)) (.fork (leaf 0x16e2644b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x15e6b5294)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1da1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1822c457891) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x148e8a512)) (leaf 0x1ae35469893)) (.fork (leaf 0xe619431823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1518f2)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021f43d86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (.fork (leaf 0x1722dc54839) (leaf 0x12d653278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(start h 4 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 49 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 43 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x141e7c284)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14d86a)) (leaf 0x1da3ac668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (.fork (leaf 0x17a2e45a835) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14785e)) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1558fa)) (leaf 0x5602c)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xcad8e240)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1346614c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x141852)) (leaf 0x1d633c658c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1626bd296)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (.fork (leaf 0x16e2d459893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14ce92522)) (leaf 0x1f23646a859)) (.fork (leaf 0xea1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc568ab) (leaf 0x113e2043e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1538f6)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc758723e)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x13165b27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 50 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 44 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 5 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x145683286)) (leaf 0x1a233c66851)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x1c629c51883) (leaf 0x10e615266)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x14f86e)) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbfd782ee)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1576a7290)) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1378be)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15787e)) (leaf 0x79072)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xced96242)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x13766727e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 42 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 47 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13b66f280)) (leaf 0x1d633c668cb)) (.fork (leaf 0xf617c2d81b) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x63e)) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x14b866)) (leaf 0x1e23a473869)) (.fork (leaf 0xf61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb4d62234)) (.fork (leaf 0x1622b448831) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x149e8c516)) (leaf 0x1b235c6a859)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1528f4)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (.fork (leaf 0x1722d454839) (leaf 0x12f65727a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 39 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(finish h)⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x142e7e284)) (leaf 0x1a233c668c9)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14e86c)) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1942a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213425845) (leaf 0xbdd742e6)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1546a128e)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21c434865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1da2f45688d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15687c)) (leaf 0x6704e)) (.fork (leaf 0x19e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x121892)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x13f8ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 46 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13f677282)) (leaf 0x19e32c4784f)) (.fork (leaf 0xba16c2a84d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4d897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1656c3298)) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (.fork (leaf 0x1762d459833) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1468dc)) (leaf 0x1be35c6789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1548f8)) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120810)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x13365f4bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 51 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x146685508)) (leaf 0x1c234467891)) (.fork (leaf 0xe619c32863) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10fe18268)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x150870)) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e80c)) (.fork (leaf 0x1822e45b8a9) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15aeae292)) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1622bc568a9) (leaf 0x11be3026e)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x18ff1862e)) (leaf 0x640a813024043084)) (.fork (leaf 0x1a22c448889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd0d9a244)) (.fork (leaf 0x1ca35462845) (leaf 0x13866927e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 42 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 48 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 63 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x250c4cd4a9787d205942734a9587c60f9c273803501252a4e50d899b0062026a548c11300992a3e20b841913312a3603e84e494f729ec01f84e8951709a4135899a9513093c126899692fb1394196897d065124fe09d813f127e2a1e0a4899a950b01640484a839136123444e4a8188aa11644ce4a7f825a14740984a7d86e213a253dc04105f213ba53cc2c509e529de46a82bd11ad291e46688cf148e130c2784a758792140a539c47508e62662538c6f10e0d29be39d814d0e7929b605484e494d713b41aa83de94d3101425d8a3a936722fc4d988c094cf21041018842938f01ac4e384e494cb207c4174a4b86ae12e42078a4a94c721c44d8887294b7236452d4a6188ce0a6415384f494bf0ecc2754a5d84860a5a4dac9b511c5296e4da88e094b3119411a84ee94af0a7429e829494ab0edc1d94a53854a0a62528c21309e5293e08a829a949b12e424c4a4b8afa1262524c89b04da2272523c8cd0562233a4dac8dd136a237a522c4a7081e0d6c24c4a4387b215cc1ef4a41858a12641ad84ec947f10c42198502947b097c2a38260947713bc2118577084128e627684d306b60f7251bc4a706ae28d625c8a33881e1262518c1c309dd28be06a833b09e928b614c84f6945706740cc8996945313d412d8263128609a44cd4a27868e2662512c4e9068a0dc2511c20103fa266a510c4250aea10a250fc435085e267250ec4f3044a084a50dc0ad015e266a50cc2bb0529285e22284471331285621384ee9427071c0e6899a942323fc48749bd937a1e72507c9bd0f3528364de8798941726f43cb4a09937a1e524b8c9710d65281e4b886b0940b25c43574a0392e21ab2500c9710d5526fe4df86a493ff26fc35149fd937e1a824fdc9bf0d3d27e64df869c9387270c34349f793861a124fac9c30d0527ce4e1868093e3270c33f49ef939218924f6c9c90c4527ae4e4862093d3272430f49e793aa180a4e7c9cf0be527964e785f093a327442f249c593a2178a4ecc5d513b227142e349e393b2170a4f0c22709e5277e0c283ff09e92776274837b0abe0de249ec93d132d25ce05284e493831ebc3d889bb880e063c27749bd8f2226943c9492b89ca028c49580a6939711ec23e8998925b06dc49681be938f0c4c03684ea938719ec4d1867c937f1a6434d834b09d2036c1a684ea939b1a24297868a92e31a9c4d586a893a7193c04f865093b7276c330864f0ca2274c4ed89d7139219844b886150c4a18dc4ed86630c7e19224e9c6290a5218aa4b8c6510c9e182c291860c93b7276c4b889c90c4e275c30c89d30c12273c2fc89cd137e270c4e389cb137a26ec486890b0b1126ee4dd8596937b26f42d249cb939616ba4e3c9c70b79270e4e185cc937f26fc2ee49cd939a17aa4b8c9c913ae27544e789d10c7618f4314862b0c4a185430b860b0c1a18142f985e512e227144e085c50b8e17042da89730b6525c62ea85cf0ba202844b849db8c7e19324ecc9d90b62267c2d949d9938216d24b8c32109c9272630d89a90c39275e4ea89d30c0d27564ea89d7139227144e085d70bb217442e285c70b8216d44b885b293af27442f349d5939e17d24e9c9d313a227342f449d3939e17da4e8c5df134e17824e7c5ed134217ba4e6c9bf1392176a4dfc9c3137e172a4e1c9c7138616ea4e3c9cb138e16b24e5c9cb139a242c4848586939b26ec2ca49cb937a168a4e4c9bf138a17224dfc9c3137e16e24e1c9c7138616aa4e3c9c7139224244838584939326ec2c949c7937a16824e2c9bf138216da4dfc9c3137e16a24e1c9c3138a241c4828582938b26ec2c849c3937a167a4e0c9bf0b4e27044e18903120215fa4e1c9bb0b1927064de859a937f26fc4e08905120616024e0c9bb0b1d26fe2ce89bd89c216624ddc4dd0b1526e6004855b001526de0048559001526d60048557001526ce0048555001526c60048551001526be0048543001526b60028513000d26ae0028511000d26a6002850f000d269e002850d000d2696000850b0005268e00085090005268600085070005267e00085050005267627184df09fd266e27084dd09f9266626f84e309f5265e26e84e109f1265600584db0011264e25e800a9323102c003498f8812001a4c6c3fb0005262e1a9800693130d440034987869e001a4c2c3390005260e19b800293030c64003497f862e001a4bec315000d25ee180800292f30bfc003497785fa001a4bac2fb000d25ce171800292e30b84001496f800e0b7c002496d800e0b74002496b800e0b6c0024969800e0b640024967800e0b5c002496580060b54000496380060b4c000496180060b44000495f80060b3c000495d80060b34000495b859600224acc2c70011255e146800892ab08ec0044953847200224a8c1970009253e0ca8004929b064c002494b832200124a4c16f0001251e0728004928b038c002494381c200124a0c0df000924fe06e8004927b030c000493b80f2001249cc077000924de03a8004926b01cc002493380e20012498c06f000924be0248004925b011c002492b808a0012494c0250001249e0028023000d24960028021000d248e002801f000d2486002801d000d247e002801b000d24760028019000d246e00080170005246600080150005245e00080130005245600080110005244e000800f00052446000800d0005) (q (ReplayFast.packedGroup 6 0x27124f2c86513c92b0e4318ac294c721845318a9910d5298e531887495b71fc44e0cac90fb527ce3d689f293f71eac4fd49fd8f5227f2565c7a514092b265048ac915961e8c4e087b295972b2c3e04ac995921f3a4dec7731379283e3b88a0e941b1dbc50649af8ed6282a504cb5b141226bc3b48adb0ef126be4d7878696b71d4c56ac73f156f1ca4557c713159f1c144f1c6ef13e31b6c4fccac10d8d28063358aba95832b1c5608a0113f21a3433489f095832b0435c4ac78ca6279e316864093d317044f44ac58b7e27a2508ca11158a279c47a4ac5958a23f2508ca11158e279c4794ac7958a23ea4d9c9b3117a2b1c45a49b3936623124e2c9c511762b1c45949c59366230a4f2c9e5153221ba4f2ca6310f12b0e5618a9910d92b0e531887693e727cc56189c10f752b0e56587c893e72b243eb49fb93f627cc4e087b893e72b2c3e349fb95921f524fec9fd13f627043db49fb95961f124fecac90fa5281650289fd13821ed24fecacb0f85281656487d0937b26f45028adb0f0128164d7878e941f283c5028adb0efd28164d7878c941b28345028adb0ef928164d7878a9417282c5028adb0ef528164d787889407280c50289f50d2227f2501cac10d792aee55d8a0313f627cc3474abb95821aea4f4c9e915762b0c4f289c513c62b3a4f0c85f13c2217252cca59046e139255ac3b509de0ee41dd83b7156a10044ce82e9084a2abc55b4aa59082210c5528ad496b32684028804c9467129c5194b57934201ec031804c94a7294c27b4b559342019c0264a9193422a42546c4f308c2117c546821694d329a42774a41858629025a9c385021e199c3328333016e2b725a8c29909ed28f651e84f49487290c2764b4f86ea13a25a6c29509ed2d2e14e84f696930ec42754b47875e13aa5a2c3ad09d52d0e1bb84e896830de42744b3f83be13c259ec9ad08192cee21084ee936f26dc1644b39843213ca59bc21709e52cd610a84f296670f6c2764b3187ae13b2597c9a502e1288651084ee965b10ac2774b2b884a13ba594c25b09e9268e4d180c4964f07842784b2583c613c24d8c9b104792c8e4d0804c9643267c0134b1f84c613d258ec25f09e92c6e12e84f49633098427a4b1781e6139a58ac9a700952c4e07784e6962304f42754b0f828213aa586c9b709ad2c2e0e284ee937326e426c4b0987ba13b2583c0a309c92c1614b84f696070cbc2724b0193420c0a57fc33109c92bf619484e495f70f7c2764ad187b213b24e7c3d509d927d64fa89cf0cde19c433386650c7e02c432786550c862b44314862b15db021427949cf939e193c576863f0c862b44314807f0c552be627683d70ad20f6a57bc0f109cd2bd637583830dd92bce51181e495e3029c2724acf959e174a4e7c9cf0cb1291e52388d295df291c4684aed939e196a561cac30bfd2aee55d860e95d70dcc2744ae9825e14c40994ae7916e12dc45c4ae59006073c4024ae38e760ef439e4ae19082113c4214adf8e760f0c39e4add871604444ce89ad13352b6e3bb89ef0ee92b663a4874b0e761cf439785410e4d2b5e401843710092b56229850295a70eac27549d989e60844293821893a70fcc1ea49c9837e145c0dd49d794f60bdc27249d5842a152410849db89ea0604157825a93db026428b809493df13b44f7816d07ea13a24f7c3f709c9295e52b84f6938713a41a48a7c937f0d9c1b4899892e3267c17249cd86ca0d7c4cc4a2f81a628bc273497389ca25cc29080aa959b2b344e68971137e27dc34b89c313de27b44ed89d513ae272433b86650cf218a431f89d30c52199404485fa93a7180c30b89d30c5618a433386650c16183404e831f09c9274e31286130c4618e432489d30cb927b64f686330c7e191a4f7c63f13de192432f89db0cf1273656086c0959b1b543698acd0d8627343624acd93ee1a4c4ff8a0713a32b0435f49f793ee27444e7865f159a27bc32549d18cea273c32c864f0ca219cc333852b0cc9273e566863f0c8d2b464f5862e959b27ac4f6863493d727ac5668ad1139e274456789d895a32b0c3004acd95761842567cacf159a13942e782f70ba12b3e2778acf159a13942e882f50b9d2b3e27485d10086173a566c5cf14f617424d7c783135e1e12565c7bd135a1efa564c7cb0f9a06942794a9995321394434823710cd2a664338a5910d12b1e5638a9909ea22bc25488b0958f139c457828711612a6645782851161291e52388cf15322332523c4f5148e233c55088cc948f291c27b49e791de26dc4784ac591ee26e447c49ef93da18e44f78abb13ae18524f6c9ed158a2b0c4f34ac59576184a561c5fb00b617f2560c6b509da0dac35b4abf827613aa55ec73b02ba1cf255dc60b138e183255cc99d1352266a559c9a5033e2aca55bc4410a052ad6277842108560ba4557899d0876140a557c439155d2ace0bb81709563226c137889c955f10fc4ce4aab89d61394184832b13020eba556c4ef09d212e45128aad08062aaa556ca8f08412aae51289989553106c528497989d20dd44c389791339261e2748a7d130e0dd2553c1db03aa266a49fc4eb127e01844cd4aa59082210c533845709e12a8e0a184ea95430aa454c84f4953f0a6c27b494b83ea252c0fc4a9d88da11bc4cc4a9b844a13ca54cc4c1055a13da4a7c1bf125a13d4131825b129e) (ReplayFast.packedGroup 6 0x2e4a61dc7ed09de202c4068ad70fb22e2a5bfc6eb0dda043c088899a928304ac4a0812e975f06345d749f192a2266a52ec4f7054a29724ebc04313ae13ba502c939126604a2500c9f7140230243274bb9863a0d641778bb8980b13bc27484bb144a301451d4ac59356267253cca79161130662798c190a9a308a517ca2f0dae2b1431f8a0509d229c451389f0940728bc36c84e909ce1b145f98a030dc21bd24f0c9e116fd298e4f08a6296bb28bc5ae49af93be26ba564ca2f13be2b1456487f893fb277c4fe4ab7945e2b1455b875a93f7277c4fd4b6b93be2daa4e8ca2f13a130e65178a0295832b145178ac096bf28bc5af49c1945e277c56289c0959f28bc5628ace955f28bc5628aae95b72b1451789df15b6206261bcac5145e28125c1cac5145e2adc3aa4a99945e2b144f849f9945e2b144fc4a01945e2b1450049f7945e2b144fb49e3945e2b144f1873096c327ac5b04ae795ce2a624d9cae71365271657389c4982330445c14b8198222e02561c9e1158527964f0885b13c930d6608887c9867304443f4c3189da2b1c1f9836313320c6c4e749d393a613b2617ca6f0e9130b61e883cf133930ae04b851501292e7e273803502c62e7a55cc80315722012614c22500560242613c4ef05e612ec59d4c25833e068c4cb4c2389e6088410a4a4f89ee0aec52749d593aa13ca610cac5145e27e453889f115ea1b6260fc1c90396140260ec0930a3a025a60dc0d118352a1601a822b15092fae1578bea983700d414180f4983313cc1108216982f26d45778a5b181d2d165a2856d15a52b3616289ce93d30fbc1d189e8981b0b1427b84d309d9305627981a1044a084a4f5ca2f13d6305436b8c13181a2b3260ac9d11599304e5f986c2982311dc43d4a2f8d1228bc3454c0f91da2842606ca0316bd302e1768bb8944f2bd43624aab89ca13ac1848aab15a60bbc5134c098cce02c43324bdb97b613a25eecbdd09e5301e14284f4980b100c4cc4b2380ba2c8a601c22f13b130061bf899c97d701645f54bff8dd6042c3764bfd8e760f1c39e4bfb95ea1b6456a4bf9906e21124f4c30d15a527de31f89f6958b2b1401b89e897ef1f843fb4bf58dd60e343764bf38dd603f43764bf19082081c4214bd997b213ba5f7c88511212ba602a815115d125d64ba84e894bf1c4438c4b4189d213ac19e8b411316297a5f6c4e909d60cf45a4898b16812fae068812a929729b44a58a1a97d31cec1e5873c95032104540884297cf06a40d3899696570ba45954a4b894e292a5f2c6eb070a1bb25ebc26717ad25d61a484b5138625d45a04be1876a2f825f1c6670cca02dc05e899a97c30eec2814bdf90722122591c04f1645277e3cf89df0f412eb601e8bac97bb08845284bdb896a270a5ecc40509662cb25ebc2650a012f562798b350a9629425e9c7190e5d29a61798a6897672ecc2754bd187c629aa5e7cb4d057613aa5e6c0810106265a4efc9df030613c25e5c11f023a2e5a5e4c4eb16922d1c19e8309143d2f1e27b82bb14ad28fe50f83c5147d2f1606080bf0a012f0e4e7856716652f0627484bb13852a8e275814701ae2a8a5dfc36106ba26625dec9c700d22bf25ddc23100fa086a4bccb3b1656263c4bc4bb985ce25c25dbc02915092a460408a90960706e42a281bc962313ac0a48061162126064bf898116052956275834114a92ed64ce8a1f08022cb25d9c30907722ec652f8565168d2a8e2758b0f0a4a2a8a542c16315092ebe0ba8b2e975b00a404180e916412eae1f784ea975313dc15d8b4d174f047c08e8996974b13dc153811916092e8e0b58b32934703644d14ba1849609244cb4b9f89ce0a0c0688b130a6a2bda5cec0f701f6266a5cdc059167d2e660c08283036d2a46033805115212c0618d8b00972f06ac0d68996947f28fc1df8a1e972b21244258a67106e20844134b9389da0d541f18b089723026428f8092971f209441a4b8d900e20625c5c7dd0fe52b2e3ee87f8935f26bc5654a478e821d524f3c7410eb52b3e4f1872a96b71c543954a0b8e2a1cc24f8c9f10e0d2b0656086e294131b243714a0595821b7256ac6c90db92b6e4e08adb1011270656489c10fe92b265648ad5140a28243d34ac995921f7a56acad514162d6c3b64ad5956e2b543ab4ab7955e2adc3a14aaf93c62abc39649e393c62b3c38b49e393e2278c38449f193f227c437949f9958227e436f4ac194022b043654ab983b610f422181d515712b761c2810f15b92b1e276836107e60c741ea4abb89aa0e4a4fbc9f70caa2aec563866c940327dc50089e70cad26ce4d98a4695332a645234b89912e22925c3c89911452e1644b88a2970722044464b819102222a5bfc85913c92df641f884e96f720f44274b79907e21325bbc83d10992dd640f883096e71ffc4094b719002204a5b7c7ff10292db6400881496d727cc3f449bd8ec226f25b4c76313792d9e39c874c96cb1cdc3a64b638e721d3a5b0c70f0e412b3656686fe93d72b3437e49f793ee27ac31849f78c5a1912508c8e7142127d64728a1093ff239c4754a0791ca23aa5afcb5f0dcd27465af86e4959b2d7c56686e89407280c3664b5f96be274450389ff13ea27dc34a4b5f94061b425aeca030d9d28464748a10936b236c4da4a479196291a577c8c915dd26ce45689b2953322ac4d949c59152))) (q (ReplayFast.packedGroup 6 0x31b45b14d0f842613ca5a7c2eb169d2c5e0b08b169a1b017c5784971991e26641778970934704744d14c4389ea0a9c6214d0b991e341a684c99916030c3c5804d0787e6274c2b78ad092fb323c4be4adb95b613d2682cb8b171924fe11281b699f72a3c67d4a5d94ba13da551caa3127d2eee1128bba963b2c7427a4a278dae13a461b8a26959321041028842944f29c45138ce498a321044218bf118a22a02674c73b19d21cf24fcc341133926a64d4899c9997123c248850296fb0c3452a4b2d89de28542ae8b2c94b710f44ce4aef95de296a53bca7716f933966728ccb13f128be6658ce5145d30866728ccb18412e3640b8b8c96bf33946658b5f15912ade6658ce5156d2dd640b8b7494cb205c5324ac199962b02567cccb19ca2b3a557cccb19ca2aba61bcccb186d2e0e6658ce517052a666658ce5153127de66589f694e3339453849e399ca332c4f14b6199ca2d824f5cce513d61c3c39149b594ee26d252dca7714b5340e40b881a9a0333943864cff99ca1c2a67ec817103932262798c890a0208b459c4cfb89de117c1778b3a99f313dc14f82b3169533de27b8b4b0a7e2c12590c02d16412b6e06882a7165127066728817199627045c68ceb15b5305e53b89b3182d33d65378724975704545d589ce997f32fc5e84cf38e8e1c445ad497985e625f44bc4cf199ca332c61b8a7118262a62677c1530a01279e4f38a0c99db139c01a84e701922bde1418af699d71fb462f87ee94ef29dc46a84cd11ad29de53b84ea95b31cd456c4ce982b6055c4cd4ce798b22cc24d1c0c9134533963808ce30e0530be27587270e6630ba671c4ed074a045c2754ce189ee0aec54f4cbb99762d8a66fca9118d92a7e27b8a9f16992c7658f8531163924be497899a99bb13cc1128cce99ab13bc2008cd499b7314c4494cd989ee0aec5294a47948e26ba66bc4f503020a9458f4cd585e22852669c4011429288e51181e499a313cc59b854d1669333e2798233199b01f459b4a019402332e3148aed0c55332638d872f1951331e64087fa94bb0a941218a5d0a7e2d2a662c07d1669330e16184f29983104c20a8998992303446484a9f8aa62a7a65fc3990736266265ec24316c532ee1d284ec99730c442244c89843a3222562c20508aa2b125c8c0af17212a9e4018aa7100932de50687450eb131ee4018c7b100924de59f8937164928365af8a0c935f2d7c4d74a0f96be283a5b4cb5f16d126f65af89bc93832d7c4e04adb96be2b6a562cac513352c86043803b16412e460178b90972b046c0328b58981f13d4067826b16312df6413883b16fa31ac5c28ae7136a303c52d8aef138a227c4498c5318e221245ca8cb595c220ca52fc74915b22b8c52f4cb398b2134c5a54cb1850a11fc23b8b2897db13ac5a0856117d932be375838f0dd932b627482f307e6261a655c80308862012654ca6f0e89312e44d889d092a312a653c93313d9329602a809a9947250c58f4ca1861e2bf264fc2ed190d32760a581450a01326e05689ec99330a1414384f50942139a5afc76702ce1d92608cc1116be325c3704b5f96be1be264bc6eb0dda1b6429c86d69897226c625889c992b0b0c5ee4c9386660cd44ce4c9180b2058c095853b0251323e18d831d133124ae2728231125524b610f81811259323641c8893109231c46294c8b8d8a282427386f50dee2fcc36b8ad4937313244dc4a7b89d20bcc64349d793ae29ec2724c8984461402643c4e907f2270a642c73b02ae1cf24f9c3ef139d2d8e27b82a716092d9e5b38b630e761cf439987270a821c92521ca4315a227f662c84f693970c6c18e89ca98672bb459849e193c230ca4f2c9e518652e064f28b80941b28344fe49d193a21be2608cb5f0df530ce6198c1093bf30cc44449fb93f6277c4f987ea990727ec3f34c8193f61f92561c857158531fe53384f115020e241c38aa4976b2ed42774b9b89e20abc5cd4c1b82c6306a63ec4f3045e066c59b4bd197a213b25e7c39d09ee0e7c1ca8bce96030e6c1828b0098f710f455384431589312e1398c4a93d327a42754c79848206345594bc3978613b2550cc59154212fc54f4a0996ba28225a2cb4509d531de13f827d0a0131d627b8a89160931ce5448b2e98e321545614a7d85e629f2637c47109ed2c362628b0c98db0914123899694db258c4af8a7295e31394578851914d931ae4f08b8093f327e454c8a7117e61b5a4ebc9d705ea13a24f6c05513d9298e4228c35986a214c5314c6998ce273a49cc6eb021a1bb249dc937127604ba499c933127204ba600c3811801319e1d183a113313196492892317c5318e1f784e4952f13b454b8c6195a215c45984c5f9006153c4024c5d89da0d5462dc3ed1611316616284f298af2f5c05a80bb151524d6095893502613156275872515c61cbc3a24a018c7e28025cec17d17392a1e0a38a8697d300d40b1808e968713a419f84bb15d615a45a14bb78442020c5db4adf8e761cf456f83cd0a052b663a58ad90e4a1cba5fecbfd17d22672616c73b185a1cf2625c2711336124c6254c539866221a593c4f1164a147c5934c51934e08144cd4c4f80623072626c0cb0255312e4d3899c929f13d40c0894e989302e40af808e988f031c622c1630255310e0658b289883059c095495792aa255c2804c3f8062266a61ec4ed07da) (q (ReplayFast.packedGroup 6 0x13b2630cc6109d92eb60d48bac96632cc42764d4f9956353a580c447160133d667a8d9697f72fec645493d924224745bf4929924e248c5bf4abf93de0fbc55f4949929224a449e492b89ca01a44954b3f967e13c2513ca271a6d2c2e5098a3189de28c428d8b0a9a9713c40c08b9a967f05d459f4b2784b2033412b8b27126e27c262bcc571a9602cc5454cfb89de12cc67d4daf95a215bc4e74dad8af61262667c221199d36ae5e68c29132d365e6cb8c8a98e731cc4cb4b5780a62d5a520c4b31481279e65584ec980f12a46034cf59a8a2bd46454d378dae13a427386c315ea34da6cfc9bb080a07da514c4f5133605f45144c35908e30d269cc147029234e40e981d9133530ae02b8c2a9297252c2724a2382f6288a6cbcb5d09d21b643708d9697ff1c64617873514bd35a60c081e492e32a3c4b849e394022d743708d450e36278c6b48a70962f2c5c2734cd189e601f41128cd0936727144d94d61955e3582686c4e5015a34325c1c7271705332e665889a988b01446224c17878228fa4d9c9b3182e2bbc6558a0696ff1bac3768b7f09ce2bd42748bff1b3d36866d084f2956f13bc202845f1675282e21984b114293346279823119a129c65008b5d0dc2351456a8a7114161c445578ab719ea279a6d4cc8513592ca6067826b163531160688c449947328c5944d5182c635426d3c46709e9369608a87249b472a245e34bc387de0e8c5e14da1979a2942600cc0106f9367e081899a9a4b30d469288449b3b2f3459b4c9d8a0232740af812e983f053c60f4d09942e3422620c3e31881366e1f18a789b3305640aa899a9b2f2fec6098d449b2b0fac5844b5982362d626c9c115057628b26c8c15f01352fee5048d4517f633fa6c7c4f5019e29fc4a38b189b1b051c0678a7e9b1703fc082899a97fb0e741f18b309957316426984f696632cc42b18b0896df1fb42778b7316de200c4028cab0ff610f46408bfd141f1d145074d89882a29ca6c3cb331b0b0e9c5d84d5b8542356a6c1c9c717632ec4275493b9276266a6c0c80f19f935fe5238ae319dd35f627b823f057228b26bdcad70fb1327e64f84e8977706845dd4a2192ce2a025a6c477169928461128c7c9ab313bc3f78ae51ab130661188c18934f2ff44d38ce896a713943278b52936b26d45084afd861a2bf2534c4ef08be29a26b0c9e71ac22ada5dac4ef143e2ed41748a209af3320c3fd4b57823e2d5a4fac9f509d1270e27483ed06c20bb44e149f5977e266417883ed1385281e50389f495f713b41ca83ed15f5315662a8d1c9927199c649866496eb27dc56a49ff901e34026a8c035044a02425e2c667178a1992616cd411a0632ac5c58c2d148d282e3888719141635424fdc83b109133be3888aaf148e33d45c14d39993a075c69c4abd8e761cf455e8cee97572bb46718baa96d32da44fd49bd937a27ea5b5c9bd16d526d64da89fe940f26d45034cfd99fa2dd26bbccfd1059340667e882a93a327446804c1198223402507c75f141d33fe37b8cfe99e7133415e84ea95e7088457949f393e613b2685cd0b09d9358e6b184f29aeb0da46ba4d739ae613ca6a3cd4709e5332666484ec9ad735ac2794cc5998a13ca683cd0709d9325664a84f299bb337427949a3848e268a4dbc2bf136d2cce59984ec972b01ec5ca4bb988222ee26b4cd6919e535d627482f107da2f6a5f1c363199126b63338665135a2f8a6b9c22117a9318e03e8c631665332e665889c965f061c5974b2183462c82506c11d023e30924d7c0e901ce265a5c1cb83135d33760cd8cdc964303a45904d319a62226a498cabf12622c3a543ccc509e533261f68395139d35a66b48cc89a7334e45434ab7956e28326b8c2a718da2c1267dc4ef080a33ea6b7cc6d19ed35b65388a0a9587119c27a4bf997f22b0a501ca0319fd322e6458cfe99cf29e42b18ce69a0720346814d6b8336300a54aca9516112bc650d8af09ad335843a24d6789e6087c59b4d6589ca19446048ce496a729c45a986ec9a7f199c3328d3f17c52c7e27a8b1f0a5a2c6a6b1cbe7180526de14082a3045205a44db49f3991e27ca599cb330ad62bea6b0cae30e4d2d4e3628b5309cd26b64d68c929347039c4d14ccd84623332654cca909d5357e1388b1e998b08c46624b1781f22c5a4efc9df112535766368ab294b7200c4028cab14b5309e2018c269ab70acc5164c3b8d8a139c27486d917e634da62fcd0318be30ea6acc7f71a81355e6a9807d18c535562078d33180613ba6a9caed139d35466798a6f0e89353e57689ce95ef139c01a8af69a9b13dc15c8a569a9702e462b4b5394e233945a986ea9a931d745074d4784622cda6a2c6f519fd350e2bc84989a83202c6814d3f9356324a69ec487165934ee08a82bb14c134e60e88c9c9a6f2b545384af380b22bca69ac1190236265a591c0811645300e60184f29a6706942794d319a262272697ca710e3534b665884989a570fcc53e4d2994e22d6a562c84110862fc45624b8d88e213da63dcb8b18f62e32693c7e30fed2b1622c8ac49a4b20dc691c80b1a06209a690cce9135a2ff2679c71b0e4a31543978cf29a3f20dc5314d1d8eb2283268dca710e361cba68cca870269298623b847114c1345e0c58b2e9a2b13d415380d1050631b45944adb89ea0a0c56d4d1384e209cc4cd4d1189ee) (ReplayFast.packedGroup 6 0x304438e497f98221c7a5adcc1113d530866108b5a9413308438d4a01940228225aeca0116b927de4fb8a0896e32dc42794d9b9b3613b2634cc6909d928ae515897e997f32fc2764a999532358268bc1991a2d32f665e84f693c70aec4f14bfd97fa13b25aac91516a924d6489893499f7257c67d4bfb89e62fec6bf8cf51aca2e0c3ec8dcd1836338c65584771479306e60d8d97191613bc5dc83e307e6089465584f714d60c6c54e84f51a1e28346704dcd940213ac1f7839509de2e0c3ec8d9719162ee45e8831b14e52fee2728cf5195608945434c1b995627dc3278225198935fe3a88aed09e601f4272864f13ee2d746088d7f09e601f432789f716ba139457684ef1aca13dc5c187d91836365c6458bfb07e62ee46df86c3197e26945e689a308ce13d260dc07d0c9e27dc5ae8c110ea233d46558d6509ee306c38f8dcd137a2b8c6a48da519c228ba6bfc4eb0e4a35fc1ca83ef137a352452f8d9717a2322a517c46709e933d631f8cf51402359427b8b830fb228bc6cb8c8b07e60f8c5c9835515a20e6c1cc8aed198213cc1618c149983129c6608dac945f1d445008b5d182237341ca8a2f07c60d6c5984a2f94022d7460887511b9a0e545178a03173e2b1c27a8be306362a7267ac75114022d7460884e50ca22b046048cf5183637344de83951a922b646788c21187a1b12517c63f14022d7460884e90dae1b8467a8c1b0ea237344de83951a9230f456c86c5145e2b545a984e9072a2b1c1f6836317c60c6c193832519ba2ab261dc39b073233025b4c35b094e36b26e6cc1b1b992eee1618bba99e31b6427484e50ca230246784d659aca280c6b286d913a228046cb8c1b16d213b46b286d90c7e13a461d8c0919e22ff43284c3b89da2ff42724b6995b22da43a88d4894071b644e88a0318361d444de8d4918762b626b2c4ed0ea20e746b283e314022d746088bfd14720fb45b289bd1a922dac67a863f158135963628c391822139c3a88a011916306c4de8d4916d62b6431f8d6509da0d8c26989cb199136f65b38dbc9b9b26f45b58d4894ff35244de4dbd9b7a26f25b5c71f185d2e0e5c1875116d52e0e5c186c51872304460d8a0119152e0e5c18c1114022d725c1c9eb17061c745b3875116d529f653e84e8972f27dc5ae4ad98e3e1c6c56c4b838ea22dac60d8d7f16ca28042768711072a0f8c6cb8c3d19562e0c27b811508ce338427a4b8389da0fb451c4ad389d61c945718ad296cb1c9c27589eb14de2d9260dc9eb0e3e2d9a52fc71f0e66297a5cecb9d18352b06272865118122b026bfc72509d627ac5b28b6715c61c4438e4a2589d20d7427483f314492abe5578d7e9b1b04546c64c4780b20aac08c8c469887091c6214d7f9afe2e0a50ec4f303422872622c919122234d46224ccf9a66103c66784ee942328442794bcb86460c8459d4c9589e632545e58b96928f251c53f4d679a66359a6e5c4f30462308a4fac4e9097627d2690c22119892e2e4d28ba698bf34cc54d8d4694f729ec2744bfd86b6134c5fe4bb389d60e541f78bb29ab3356462f8d409237246c489891709ee2a2450c4d039a82340c6758b8a967f2cfc2784caf948e24f649e8caf1a41352e278822b1a9535f627b82a71af937260288d5096ab13d448c81771a292e5e0d58b97179a014c5aa4cb9899632e26e3c1a1058609da6e2c667016219926e1caed139d370627282311aae3432511c3c7029a13aa6c9c2a71b252cfe1158b3e994b02b465249219242288a6dfc4e90dae2bd46dc4dbd97fe3522695cd2b09d1289e5138b5a945f19442728c09145d2dc61108da096db2db45b88ceb0ff5330e6618dbc9b4b1d246d28732960f04dc09c8b0694f712ec53d4dbd94b236ea51fca0115a92f9e5f384f294eb0afc1608500932b10cc218899514ea28fa654cca91a3936ee2798b9713b1309e61384ee9b731b846a24afd89ca323c57e89989b6f13cc61282251b412f9e5f38cce961713bc4928927161536d627683f314d5286627b82c3174e28626d9c57b091524be27683ef16652b4e399874898030d546004a7d897229f24d4ccaf13512c2e1178b0a947b286427b4d5f89a613da5ecc4ef08be2f6259fc4f100b20aac59f4b0b89de066c5854af789ce034457b4a7d94fa13a25ccc22b006a2e62597c173165d262e1178b38989b0a9c62649899312262c1d44d1389ea0a946898d5f147a03344cd4d5f89ea05fc6af4c2d9a8230b44024c3b940230ea49ac0cb123634d4153893492ff31b44cb8d1782ee345a634c3ed18d12d265a4897f15a525164a2892e9b630c2c2268448951713b41ad83ef1b3534de08a8a7e9b370e546cd4c1789ee0b045a549a997ea26a45bf4d6789e608c46b349e389d633cc1a48b44985708846154973807225ca595c4ef086a2caa561cc991b5a09e45614ce580fa3072616cd41185a10f44014a2589d20bcc25d8a249857286c615899a97d7058c5f54a279402289a610cc2119ca139a594c4f5181e15145944c9392da25ac6048c9309c927464e886eb182230e436286c30a6e1bb2538c4f5050a12aa6b0cd6114e125c64df897095332a644f14d719ae213da631caed18c533ee4ae8cfa999f333c2794995932a305a505ca0b09dd2ff65fe84ec96532ca427a4bc3978613b26c9cd9309ed356e6ad84f697c72f8c2764daf9b5e)))) (q (q (ReplayFast.packedGroup 6 0x119c27a82bb022a2a7a580cb01151e117c4b88d09006e28342164c3b894e30ea6c3cb17160233ec5394b2192fe2c5c275839507de0c445908aed1b0d2c8658b8aa912fe28445808cfb14e52c3626783e509462c324bfcd3b09ca13cc112807d08ce25fc01a8b2102c632946e48b5509ea34544d78b9c92ff19445cb86c313ee25fc56984e706b60f8c27583950e4a13946068cdd0fda13bc5fd84f3044a1f6403e8c0915522144233888309ea18fc5048ae31902331c23888c71536335c62c82c314f22b0c453875118ba27bc23b8c550db21f846cb87f7185a2db44ed8821191625cc6e08a77181e223a66bc4f309ca089454349db89ea0a9c0c0805913b6335c6518d69024a254464d8a929a3304541538d18981b119c27a8b9f09ca3374277840f09e630345dd8b68981b13cc60684e5044a2a1a554c4671a9613d2598c3e306b62cc261dc3e306b630ea54dcd331536280a507ca6516f12c964f88b2495c713ac3928ae3141d36ce6d984f69b07309c6474c939926312a59ec3fd16792c5e2388b171b0613dc55484f3182a020c0408a89178d2c5e2758b17072a360c1f18aa909e6318c60a4d8389ee2aa416184f29a8b35145234c8b89ca08c403e8d0d09d6226c44e8d31189609c413989730772322c4f78d829b9713cc03e8dca962f2c5c23384f4962f13cc55484e701d609ec01a8b1709ee090c16189b71b8e068467c828905163222669ccd309dd2aa6554847114da119c2798a110106337c27a4c1f983e284a61dcb31187636b2536ca6d07c62aa427584f317262842536c47109ee2aa453684e71346119c27a49a389e62eb44d184f3159e284266fc4f719be364a536caa908e213dc5368c5909e6066c6014b6d96da33ac6bb4a6d94da119c27a4a6d89d629b41f7839509ce2aa45d180ed1b8628425d1ca6d09d6139c55484f3175a11c427b83ef072a28445768081174633b2615c9251246247403e8c2a99db33b45154a6d89ca33745544a2989ee0afc1518b4a955311c427b8d3b1551350e1b184b91a8529361b18a4c94670d6c25284cf1b592aa65548a33145211c427b8a6d09e52aa623384f494db060410f82a509d60e541f18a6d06b6318c5548c591b362a2c4f784e512e6359c2338ac308ee328c5794a33904213c427784eb072a28a41f1885116ba1d44536835b08e213dc27984b30e4a231c45388330c7e08946318bfb155231646cd8a8b18ba28cc6ca8dc113de0fc4272865115821b643ec89731a8e30246bf8c371a6234cc0d1897f1b4a119c5208dc515a61cbc62a8883094a35245b78d79154a299441c8b77109231ac6388c53170e26cc44f889318f2223a554c4ef096613ac1ca8cc5155227542728a5907de2cc449789b9099e323c55a840317962ec2669ca1f19a62672666c225199928a62338b9f09e9303e27a82a7181e28a263cc4f718f234d46be4d798fda13bc6bc89ac961706245854ccd999a13ca6b3c4f300fa359a501c4f300fa351a660cd33081e2e62645c4e500fa322a4b7c3ef15f934be3978a09125234ba6acc7e30fee3562594c2a71651303e27a82a7181d36561f08d9494471cf4511873a94b7249c4928aa692cf259c4b48a5a92db25b44b78a5a923f247448f8aa69b7713cc61180811b7526b64ff8d7b18352cf62288b3c937313444dc4929925226b25c9c39518c533fe51e8da097eb139c3618bf519fd297e3708d7e945f0e7427b4da59412304c69749a987720c1c5d84acf810228aa49bc4f509e20a941418181043e2c9449b819b1946284c4f88033038134066a08d769ae72f346b94d6f89ee0a946b7493783020a9449b4c1b8fc2306a684c2ef1a1135b66978d6c96970ae411f8b4a97fb2ff427b4c1b983634026e2c4af093a1262616c7d90ca2139436184e71a8230b440188051b8a2b3c0ea843d13512c962788181054a2c926c9cd9309ed33861578d6894bb0b0c52e4a6f94de32da506c1cf16052a765708833106d31966328b7e94d72b4c3888bfe9b9b1f846e64db3854a33da4c8c9911b65322e272823115e12e6e5cd84f095971f8c5654a5b94b62b942774d979b0233ac67e4a3f81022f7264bc99b142635426dfca011b7e1b126a8c2251aa133fe5ba8d289b7b1b5c6de4d45935234a2680c9ff1a0233ae67587f692e713940578972940328046a28cff192e28fa683c4ed06c6341a55dcabb072128f65488c24987b0e5461e4a7f86c60d6c5cf84e89aa300c45814d65948e2dfc6944b9b84422e6a6bfcd45182627da5adcd29182630826cecd9d09e530be1618d2099571c946944b1b9632151458d4cf583d628b24f8ccd7194627c2507c72f141d273e1b189ce93ef27dc6a28cff192e2dd25fdcbfb19ea32ac279819b180536f65cb86e119fe36fc3628b7496c32d846de4bfb97f630bc3628c3912fe1d445ad8b67137a352456984e709e635fc6b28cf5195635440938a4e985f30bc53f831d063629ca53fccf509e608946558a8709c930be1f184f3044a2fec3a88cf5195630bc1f1875106aa2bec53f8b97150e193a617c6d913d635845b389bd1a9230bc1ca892f150e139253fcb5b12fe2d9c6178a7e9a0320446804d77902235da67ec81119f92db64078d769907320c5b64c1b99061ff2640cc8116d9373664087fc9a3b1d1c68e49d193a21c726b0c9d10e3d27ae4e889ea9823) (q (ReplayFast.packedGroup 6 0x274c5e18c61130a0dbc4b84c5d87da0c746478c67068631741b6837c95cf336c5c2cb8515ce2dec5778a0693a31b642748b170e222742577c47115dd32f62388cbc939f273c27b49df88e2277a573c47115cd25ae238896a97f311c45fc4a4988e229225b8c47109ed36ce2388db298f311c463c4d6f88e235ba48ac46b09ed2d2e2388b4a94bb11c452e4d9388e2364a67ac47119e9246e238891a9afb11c46be4a1988e228624fcc47109ed356e2388d5a9ae311c46b8493b88f213da5a6c471169934462388d109a9b11c46a64a9f88e22a7a66cc47119b133de2388cf6997711c465d4b6388e22d8a63ac47118e9293e2388a4e9497292c27b4ba988e22ea252bc47114ad294e2388a5296a311c45a84b0588e22c12516c471145932f627b82c3197a119c27a4adb89ea139c14180d115b52c2e2778b0b192d2d1e27583ef061a2d1a4a0c94112752bf627284eb07de266457e89e905d227e24c0c4e509d60c244c08b469227244c48a81ad16e132866478ca11331287627980811439368e1348c571839313e0578c4e95230b0c5488da297e31c445f84da9962e1c443278b9717a636a468e8bf317e9302e20a8c0a928f29644ea494389ea250c0678b1a96532ca427a4b8797fe2e1a5cdc4f102f22e6a6d4c64f09ca1c445378cb7186e288e5118da89a3f350468f49cf89da134c4e74c45854e31124a1c943128d27b64f68c3d09d134960848d24962f2c5c2764d1982c6034402c8b911a312b965728b7698b70e5462d4d759b6a13924dac9b509da2c5c6ba84eb09d20d8c1f6839509e6066c1128c031a9e31f260dccef183535d663789b509da13ac1ca8b1709d20fb42778d751626279c2798363195613946668a73135234cc6ca846700fa08941a489dd12ea29e4279822509da2c5c27483ed06c6366c6624a7989ce0b0c5668a79152a0f940568dad132629c44bd84ad15ba295455d4b1389de13ac2768b1719561394279822519893296276836308e6342a56dc03509ea01f4112816315b60a9c6528ce5162605f44a28b18936b11c469d84f6940f281c4f389b49b7b13b458b86d70d8a193c5ba8dbd09d21d446544c1b97ee20cc60d4ca98e4e32a263fc4e9150231fc5a749a9935213aa4d5c9ab130e2d044eb89c7129525e627484e507e625e24bec03103b606d25dac4e509de0bcc25d8bb5184e25f260dcc1b12d220cc41084f117be2d9c64f8ac49837208460d8bf7104213c45ef8b6712ce2a02654cca913ee2f9468d4d1f9066299c68f49fb93f62a744fe4bf58c9e1b0c5ba8bf5125127de32789f71a5e1392494c64f09ca34a44948b5a9a4b04044cd4bf197e2349452d896d19d235126acc8211ab220dc510493d996e24f453749eb93d62d765ae8d60995713a41b18a7a94df35b45378cab1a3933a652d891f19d1273627484b5139932be5ef8caf15c2348a4efcc7113bd28864108a2093bf27944ef4d7b8fda13bc6bb8b771af62fda693c7ed09de349c5134a6399f629ca5fcc88309ea299c4198bf914c5277e4ef84f511062aa268bc2451a2d2de65bc8cb519f9298e41b8a63155125ae4108d59106e2d9c6388aa9144328844b58c3495532aa46298ae7138a26d26acc7ed1ab1292627a88831491288641084f114c6288461ac7ed186a13ba5bec4eb072e2df2524caa918a62b9c50389c595de2dec4e28a49111e2fba4c5c4f30336262a57fc4b91959289e6808d7b1a0535066a08d7b144d348e4118d2292ef25dc57f49df93be2e2457389b515de2a0c5bd4a9995322abc3f18b5e9abb245448c8d5c947f28fc2794b5d96ba304c6df4b979b7a2e5c52f49c5914227125bdc89f13892b9e4538ae69b0336045bd4cfd99fa2dea532ca6516f52dde6c08b769aef33f45bb4b7999fa2de2681cd031aed289e68188289a8335044144cff89e6089467f4b5b96b6289a6cacd9509d92e1e6a48b61170d33be4198a6717bd2fe64198a6717f132be53389fa92df25bc2724b11923a2c42610c7110d861c9461084eb09ce32bc6774b1189d624945888533154526e625984631371327e41b891f1a4527364e68c9e97e31c445f88ac91aca288c6428c50935b1fb42778d49198e26b44ff8cb714462ae26accd59104d25e627484ef12f2139261aca63186a2fc463d8b8e9b7f2d746df497f913634c4128892c9a1b13941188d0c92731bac376893916fe041c4bf49ed962e13b2611ca591845307660e89ed187d304e6098a00938b229c4e24c659a5231945ad497f8412082c280494f89ea0a944a74b2583022c92609cc131b71259e41b89671a45314e5c48c531492223a554c88515512e1e3f684ef16e635ec6404c5398a62e1a554cc53112927f641d884a96f720e45bd4b679072212a4f5c9eb16cd2b9e4638ae695df231c5774a37946e292c4fe4d739ae613ca6cac3951b29333666684f293730fc44dc4b4b969613da585cb0b09dd297652e84f69887310c27a4b1b963613d261ecc3d09d92c5e58b847109ed2c5e279846709ea2c5c554897f164211c45478c59057e0b046c382bb045e268c2798aa912fe2c845478c590586361c238846709ea30ec2738bad19bd268e11289a318fa066c273808101062bb41ad8a8b022a2cc45158c6d1b5e036451689ef12622afc14f8b0f03e2307c5184b3196620e64259840508e62c02547c4711642) (ReplayFast.packedGroup 6 0x29a44da4b7196e22c5c3a886d713d635245ae8ad3057604545a649eb906627ac4fc88210ea213bc4da8ad70fda35e45da89bd16e629924f5cb170dae27aa5dac4f3176a08945434bb590a220cc6bc89b509de2ed420784ed162e13a41b184b913f213c458684e5195a2f7c63889e11a560fcc23b8983179e11cc6188c8f09a225e4599845d07c2119c66584891106223c5734d7989e613b458b84e906c626d427784b913f220846bc8225150e139417983f31a56321c5dc847713062f3c65f8bd1131a2bb44a38a3a990f18fc58b84e909ca0bcc27683630972321c6de4bb589de26d420784ed176a28bc58b8cd109d213941f984ef1276289464789ce995b13bc2768b17195a13a41f989f909e226d45408c7f08c62caa5dacbb508ee2f3a5daccd109ca26d458b84e909de12ec27984ed07e60bcc5da83e507c2246c5e089c307a6296422e846313b206b40d5827514322bac5df8403141628545f08503098e2f2248dc4f309d6246c57f8a5919862764488891904ea2ea257fc4ed09de334458b8aff13692ed627684ef19a2139458b8a2509d212ec1f982f313f213c44da8bb519a2139458b84e909de13cc2768a5913b20d8c0d68b1714f62a442754bb5976a360c61389c3195a2d0c57c8bbf09d60c1408a82bb1542262265fcb1709d213b41f98c8f197d328665084e4995f340465749f993f213b448984ef136a119c27a8bfd167e2c3458b84e906c612e42798c2313ce11dc51a828308ea126c2398ca509ca01f41188c2b1ade0fb41ca834917b625d462d8cc913ea275c0b3897b1722278c6898a53160e2fb45a289a917621324242899d143e2cf45f04d6f9a7613aa611c4ed09de26d423384f5162e13a41b184f31b96139457f8a7b184613ac04080831add244e27982c312262cd42758c951b96270c52c89171b752bae2768b1709d213ac1f6834909de13941798aeb176626d45be830d12ee334a4e1c4ed162e13944e184ef144a13a417989b51476100c4b74c9589de2c5c25c84e8966b2cd427982c3122613b458b84e9136a13bc25d8c9509e60b0c1108a86992b139417983f30576246c6dd8c9514b208340408a3b177a2a244dd8d9f19ee07746394b3589e6297427a82c304422bb45ee8b351a6629642348d83150e13926c1c4ed162e360c2744bfd89de13b458b84e909ce0d541f18bfd15f613ac5258db5162e13a427384ed06aa0f8c5fe8afb09de13ac5258cab122630bc5448275147d30be27784e7195613b458b84e906aa0f8c5fe8afb09d6292c27984ed162e13a41f18c2f179e35d26daca2f1b6a1394279807d1831292e2738b1709d226d45258a3708ee0aac67b4bfd89ce13bc5fe84f3044232ac6028a8709c930162768aed17fa13bc2738cab162e13a41aa89b5063a0c6c2b182f318463012655c4f3162e13a44da82c3146d2ff62738bfd09ca26d427784e7162e13a45258aed183330642794d4b88ce352c27a4c8d98d6323259fc4f308ce31bc27884ed04422cfc65589e717362c5c274836308ee2e9c275839518b6355c0b38a7d199e30ac5c88dad19322c9253ecb9b1956279c5d384eb162e13a45f184ed072a1394563831b14e52e9e2768b9b162e13a465589e7174e29f463784f109ea2cfc65584ed17362c5c2748bb706c6279c1528ccf00fa2d5c5f380c9096a34b40bf8d1894fb1394683831b14e52ede5d38bb718de13d465584f109da2e6c23b89e714fa139463784f109ea0a0c5ea8477044201f46158b91164929f658b84e909de0d8c1f98d07063629f44c1899917163362592c4f109ea0a945924ba798de2cfc65584ed17362c5c274847706c6279c4af89611a1613945d38b9b162e32ac4f384e912be31bc27884ed06c6258468584e516ae01f459f841509ea0a945f380c9096a34b40bf8d18974f13bc51b8ada97ab13c423b8bd518de13c42768cab13ce2e6c58b84e906c6059c5db84f5167e11dc152822119c6047c08e8ba71866339c584817909ca27bc58f8ccf17ce13bc5268cb112562c9a5eaccd909e9316e58b8c5b09d132366468b84976f2edc2784b9b98de13c427a8c47188a2e6c5db8996995732ac2778c6f09e213d41108bd50102020c6368936995731bc27884f5054a13b41108b3f195613ac6488cf7162e09141238d73179a2cd452c8d2115ff13a420784e515fe0fcc5128bb4995732ac27284f104422a1a655c4ed195631bc2788b1717d62e6c5db8d34967f2cfc6a5891509e92cfe59f84f109e626d46238bcd1509256e5618c42960b016415581150412082c5828a2d12b6256464e4d1f9a0a347c6ac4b5981022d624c0c4e509d60fbc4c0831b1555287616181a1044a28744ec8a5101062a2452b8cbd1a6a07bc5598da6922f245c15582c3023231d2493c92712412bfe274836315fd2c3622d8b0c939b25844ae89cc979f2f3c2764bed97da26aa67fc917123233fa489c91309e5302e1ab8c0a95cb2b946bd4a6194c231ba69dcd3b18dd32ce6598d5e995f32bc6774a2988e228a260bc2b708e2305a5d2c24708e22e92548c471152131a662e841708320d6c6348d33044a280c2728475191d317625c835b093211cc62e84e513da350c27a82a7180e11dc1128b9513a6067c0d18c251a6a310c4a1817d0362286c67249d389720d6c24c847318ba13941128a0298bb0bcc25c835b18ba))) (q (q (ReplayFast.packedGroup 6 0x305c13f8956948f193c2728a4714463082519c4ed143a0d6c3a889bf136a1c445c689d10db2193c5cb8bff1a92139425980590556357c1108467146613d452e84eb0e4a26e4533892716fe35ac5ec8ab7106629bc2768a1d06b6119c27289bf09ea29742758d6b0fda01641558221124e299c5c686d90c9e2e5c4da87110e4a2f4c441875113a22ffc6a487d9170613a4428898f1a7e269c31f8cb7186e31945238d7709022272537cb3b08ba311c3618b7514de34a45728a47134e10ec56f4bd9943a13b44df87d90ea226d43888b8d13a21b643278b9717fe35241ad846709ca13d452e84eb1ad61fb4663822100b233840fd81ff0556249c533872517a6220c5c18c8109d212cc4288d5f100a2f6450a883308022ddc69f89a718d618fc65b8c3718ca2fdc5238caf1aee347c6388ab11a62292453a80311891311e4da8c47173231146124ae5910613b450e88510fb22e0c64087ed198e20cc5728c6b09ea06046af8d4b044235dc6938d3117be247c4be8c711a3e32ac5244d6b89ea287427689bf1abe352c1108d6b033632ac23b894e932f287458b8059132e0d6c2338bdc932f139c6238163132e020c6144997932e02046e44997932e2e845d74bdd9abe352c02c82ab044a13d40c0823f196a33845ee8b3712a60b0415f8cab163a27c462b8bd700623642655c467058626fc3a8828309ce32ac38886c31872304416082bf0586357c115805919c22bd44f38a5d09d631a436c8db917fe35245b0872517a609f40fd8abd196e320c0ff8bc5110611dc42882a50fb22fac6e68a030c9e18fc4e08aaf1532350468189fb16f22e045fc81ed03d2079c5168d5d0232367257acaf5127213a25f5c9b50586279c699819f034634d45f584e719ea301c6d64cf5833e068c69a822b00b23384152818108ce11dc6218cf516b129760c0811514ba357c4df8a7f1b66279c16082bf08ce3634699895b1479363615289b51b1a0454115805919c227244a689551a72266c69b892d03b2094c64e82b516a1272615289b51b1a06046a889c9133609f423b8b049b6736cc54f8cff048e09141488db69b03048c0908090996b13cc0418c789a0b34146388d4113f5283e5078cb51b01357e6af846709e9357e6af84e517d213cc4f38225150d2fa65f48d5f09ca33742774be998de13cc5f484e7191a2c446af84f309ca01f46864b1198d213a2646cc6f191a2c442744d5f89e62fa427389bf18de26d46af89250346067c69a8b231a22309454b8934924b357c63789bf136a0a9c02a84f3044a2fa427389251246247468b8a51152e0a4c60e89f31409345e48e84f3044a294448e8c6f137e26d41538d17194d24766af83ef18de26fc4da82a700aa13cc1128be909ce0d6c492891d15da020c0408d4f1ae2290c160820f02ce3104097894115d224cc047893f1b3206cc4d88c769a9f0204637808318da0fbc6718d351a9e35744ec81ef14ad345e5f484e7152e357a49fcd5f18de26fc153805509e62fa4273893f019613cc6378d1702360a4c4b18db69a2f032c279822518de345c6d58245052236826d5cd5f07de31bc4df89b5054e0154279822517d2139c1ad8b631646279c54b8933194e36ac0478aed1aa6269401b8bc3074225c249fc9f316a2095449f8b23005631b24f9c0cb06b6338c08d81211b5626941228a5713ce11d44f94d1789e6357c1f78be909ce0d6c2778d1702ce257457680830102290c6b84d17819631bc4df89b5054e13cc68b8bcd194d257650884ee952f279c1ad8a9706360c745394d5f98de2e3458884e892c735740f789d897d313cc637846709ea0a9c4df822517d1300e4f38c0296b32d644cb4be9936a058c02a80d1140a2fa24dfc473137e13cc4b18d5f099e13444f3895d1342355469d84eb18ce29145d282a71ac613bc2598477196633cc4ea84ef09d62d1c4f489951a792756272807d04622752522c46709e9258e4b1846709e9258e5c684e9173e26fc69d84eb12ba319c4b1835b148a27cc2778cdd09c931766808b78937f2e3427489bf18ba36246d6849f094e2e7c27a4c5d93ce317427284f3044a2a1a62ecb8d09d231746b58b9f09de2ee45394c5d88ce13d25c6cb8d09d631bc62e82a7022a0aec23b8b5098bb119c27a4c8d88ce13d45c684eb08ee364a588c4eb022a0aec5884b8d971a323427784f3033631744f38c0298bb13b41b183ed191a13bc66e84e518ba0c745688167158e338c4b0895f1a162734279819b044a31f41178b39133e13bc66e84e509e6066c23b846714c213d41478b9f1456250c60589351615317662e8a7298fb323427784f3044a020463e4c5d991a13bc276836319ba13cc27683a312ca258c27289f313ce066c6014c8d991a3174273816309e613b41b1822515ee2e7c53d84e5150e2e5466689e71a6625246a18ada991b119c27a4c5d98ba125c2798c6909d9317627984ed18ba279c23384f507da0d2425a8477191a0bc41538cbb16c635346598a4f174a046c6798b491ac63004200899119a9323653984f309da11dc62e89e7069234ec52b8cf313d213941128a869aef32046e68bf71a0635dc6464a458966291268fc7ed17ee20cc68f84ee96e334ec2768b1709d20d8c5b889e709de11cc23a84eb07da0e5462d8be313ea25ec6c24b7196e213cc2728225150d2dc65b88b1709d2) (ReplayFast.packedGroup 5 0x32d2601ccb50336300c65a8cdd162e13a42728d0715da284265ac467196a13b427a8b71143a29fc11282a71abe01f45438c5f14062e544f38ac308ee067c0d18c251a6a310c4a1817d189e266a65ac4f509ca32d46c984eb09da0fbc53f822519c6046c08c8c251a9e343c566831d063629ca65ac47709ca32d444787ed143a13b44df87d90ea22e344e88d930db2193c5cb8a6b1a92331c5b887110e4a2f4c5c38a59106613d42748b9f054e220c2778997104221446af8d4b16c6250c4f38aa7135a283c31f8c6b1b5225ac5fb8c1b18e2277c66d8bf1170a324c61b4cb589da13d450e8b8d09d22e7c11282a71b2613ac11f8cb5169635f45948a2918f2305c54b802b1b46360458d4a5989da364c6a58a5919f62964277840509da13d45b88a1d14fe08945c684e909660a9c6af8a870462317c5018b9513ce0b0415f84771676067c0d18c251586275c69a8c4314c2363c6ad817d035e06c40f6899b14362c544d88d251b16140267dc4e519f613ac26584ef080a11d450b8cb91b62112c531896515f9296627a8b71143a2e342748b9f044a13bc1538a5908be2a342728d33033e068c03e8a87172a11dc5208d35184a32644a18b51188607cc0be8af09b2711dc6c9846709e9317e03e8c5e932f265c50e84ed137e33344da8a7f17d6372a4cbc46709e9333666689b589da28745c684e9136a265c0cf81a31a6a0ae453049b5943a13b44df89b5188e119c27a49b588e6287427689bf136a1c446af805905560884272864f111e25fc519892716fe2e3436c86c316ea139c1ad8dcd08ce13d452e87251a5233841018d6b0fda220c5cb8d6d0ea224f453382ef0aba27445ff8d490fb22e0c4288c670c7e291c5968405106635dc44e8c4b09062602596c4e5143a352c6b58a67111e1d4427689bf136a1c445c689d10db2193c5cb8bff1a9212cc5968ae508ea285c65c4dcd943a13b44df87d90ea226d43888b8d13a21b643278b9717fe35246af8059055608846a5888f12fe28cc4938b7f0d862dd46b684e7127a37345c18c8110a234cc20f841d0fda201431f8bf71a02317423384f5110629746988c6b0e4a2e146948cdb148e3412519c4ed09d6297423384f492ff25fc50e8b8d09d22e7c23384f492ff25fc50e888f146634cc27689bf0fb22e0c3a889b50e222e344e886d90c9e2e5c5ff8d49190213a402c82ab10a2357c6a582211982297436184eb0e4a2dd45e9893d124e18fc6e68c65148e2b2c5138d3119422de46778c7113ca2e1466d8467110525fe23384f4994313941f78419082e34cc5468475194134c6110805919c207fc1558d3112fe00c44968d511892)) (q (ReplayFast.packedGroup 1 0x32d4112898b143a13b44df8083010213d46368c03054e29fc65a8cdd09ca066c1128d5f13ce2eac4a18a13192e2c0c597808d011631345e64a119422) (ReplayFast.packedGroup 0 0x31bc27984671422)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88804000000000000001000000000000000008420000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88804000000000000001000000000000000008420000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88804000000000000001000000000000000008420000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 77, 82, 87, 156, 218, 227, 231, 235] 0x88804000000000000001000000000000000008420000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

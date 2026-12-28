import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e440879)) (.fork (leaf 0x1be2844f81f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110e1a432)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf8dea25a)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc2d7e23c)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d653278)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xb1d5c2b6)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11de34270)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x105e04406)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xd1d9c244)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(prev h 0 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3ac568ab)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1368bc)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xc9d8c240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13466127c)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf0dda256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb9d6c236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643484)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744a81d) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1338b6)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd8daa248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13f677282)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2022043f87d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe0dba372)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3545a895)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5602c)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfbdf03de)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x13165b27a)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11318d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb5d64234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121e3c272)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10960b414)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be704de)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c668cb)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1378be)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcdd94242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13766727e)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a22c448889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12964b276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10e615266)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14267d284)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3b47586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdfdb836e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x111e1c436)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x160eba572))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xfadee25c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12f65727a)) (leaf 0x1be36c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeadce252)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x11a804)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11fe38270)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128820)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba354668c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x117e2826c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1308b0)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcbd9031e)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13f84e)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16224446889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c828)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbcd722e2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b846)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12589a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14167b284)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f63ac718ab)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c5d89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114e22442)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13365f27c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3945a875)) (.fork (leaf 0x19e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeedd63aa)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13a844)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744d895) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x124818)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13de74282)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2444688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe75c738c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11be3026e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x122814)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13866927e)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1a625449883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12d8aa)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc0d7a2f2)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13c8c8)) (leaf 0x1141dd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10fe18268)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdd5b324a)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b736c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be27c4d897) (leaf 0x2b7))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11161b434)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12e82c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13d84a)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2b44888d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb2d5e2ba)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd259d338)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11762726c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4b817) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1005f93f0)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xcad8e240)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbbd702de)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x126645274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd9dac248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1428d4)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f861) (leaf 0x148689510))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12789e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c5b897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5a034)) (.fork (leaf 0x117195) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfcdf225c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13e8cc)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeddd4254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb6d66234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122e3e272)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c416)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xd5da4346)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1418d2)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe6dc638a)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6d8cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12222408809)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xced96242)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e6827e)) (leaf 0x10f1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc758db)) (.fork (leaf 0x12e25449883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf5de4258)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbfd782ee)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12a64d276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x134838)) (leaf 0x1141d3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e284)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144858))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe05b9370)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x4e01c)) (.fork (leaf 0x16a2744a815) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xfb5ef3dc)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13065927a)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12a824)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1398c2)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x108e0a264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1025fd260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x136e6627e)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16228448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128649276)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10de14266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x141e7c284)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x115623444)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfedf63ea)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120810)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x133e6027c)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b8a6)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb8d6a236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x124e42274)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2844e895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xd7da8248)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13e675282)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb0d5a2b2)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x138840)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x140850)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf7de825a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11e80c)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12c651278)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10218428821) (leaf 0x110619430)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12681c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x144e82286)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023f44087d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11161b268)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023c460881)) (.fork (leaf 0x16a25449815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf95eb25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12de54278)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2744888d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb255d2b8)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e635270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xba1540e815)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe3dc037e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x116e2626c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xffdf83ee)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xca58d240)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1346614c0)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf15db256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba56d236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x20230440841)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10c611266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd95ab248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142854)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x2022043f879) (leaf 0x148689288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc4f897)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5702e)) (.fork (leaf 0x114195) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc6d8623e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x10716d) (leaf 0x13e84c)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11718d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xed5d3254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12263d272)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd5da4246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141852)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c678cb)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a62d26e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xce595242)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1376674cc)) (leaf 0x3c43c8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x340580a012223846010) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf55e3258)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10e615428)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdc5b1360)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x14267d4f8)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 38 5 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe05b924c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1358ba)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x87)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfb5ef25c)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc4d82302)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12fe5827a)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeb5cf252)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x139842)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1288a0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394668c5)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11862926c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x101dfc260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13666527e)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a224446889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b8c6)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10d613424)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14167b4f4)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2d4568a5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11562326a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc8589310)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13365f4bc)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e27c4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2744d895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x124898)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13de744e6)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc758e3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11c63126e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122894)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1386694d0)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x110a1f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf75e725a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc157b2f4)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12be50278)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110619268)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdd5b3364)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x144681286)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc768eb)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb824c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xce19431823) (leaf 0x111e1c268)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x85)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12e8ac)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc3d802fe)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13d8ca)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14785e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb355f2bc)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c1380)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a2334648c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11762744c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x13225c4a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x130830)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcb58f240)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14224446889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf25dd256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbc5712e0)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x126e46274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xda19426845)) (.fork (leaf 0x13a2544681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12581a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x140e7a284)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xe25bd24e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5b036)) (.fork (leaf 0x16e2644b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758730c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x132e5e27c)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee5d53a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11b806)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12363f272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13d673282)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11b62f26e)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1322240c809)) (.fork (leaf 0x1b22844c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x137e684ce)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16625449883) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d82a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc05792f0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13c848)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1348b8)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xdcdb2362)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe0dba24c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f88e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x130e5a27a)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10f18d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a8a4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb5563234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12163b272)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10960b264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13be70280)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de39c678c7)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1025fd3f8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x136e664ca)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1a228448889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf45e1258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x128e4a276)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10de14426)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13683c)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xff5f725e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x120890)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x133e604be)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb956b236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ba2844e895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133836)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd85a9248)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1388c0)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1408d0)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023f478881)) (.fork (leaf 0x16a2744a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf85e925a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12ce52278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c440871)) (.fork (leaf 0x17e2844f81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12689c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x144e82502)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226a21ac207086911b608f834688d70c3c2a385730a8106660cc88df032511a615782ab060d119e0a9889288cb17bc2fa88aa88c71ad449786b888c31b1435f8308827710040ba813b031d117e44c84450d8a1a52226c4f11119110e3928729061110f627a888c886b08041814077912e0fc403b817c886712142448427113510c607780f1060d10be42d884b079d10b61fa83c688570f1c214c25f04ba0c0a1f0c3e10b71109e44682d900e6032a11dc25504a60c0a11cc23904760c1a212ccff1a1d0e361c68b5688470e345aa4421871a2d4a20fc38d16a110761c68b4e865f0cbc53a441b865e29ca20cc32f14e1105e1978a6e882b0cbc536435586aa299a209c35514c910461aa8a62881b0d54530440b86aa297a1acc3591495101e1ac8a4887e70d6452343e986b229121f2c35914850f8e0058a3a87bf0dd44f143dd86ea27821ecc37513bd0f561ba89dc87a70d5c4e0435d86ba26c21e2c35d135d0dbe1b789a286f30dbc4d0435393260de41a98984877b0de44c043b9911619221dac88709210ece443844c8107222404143b18c5a22721d7c2f501c10e7e12d83028737149c29488aa872b227431087e90f8d0e3e072888e871b2d2c0008b4c871729342aa8a4e871317542eb85d90bb60c2436e86df11550e1e0a7889286ef22442c889070b1d0dc64dc89bb06b7123444a4081894a020444b4359947e0c3c520435594b62974090c12111250cce53b8a79066304dc449432f94d20c8c53540db945628a44fe88d513fd036650980d91429002e0058a2514262854196800b06e60dd451280db13a6278c4fa800b06ea0d5c51280db144e282c50689fd13fe27c44f0838713a10cb64f388d313d1036e50a8a13139223244e5400b8712036c1ba89e506e6275c1b889c706ba26dc198832f06660d541ac832d0016343468589468017002c4aa432d865a258a1acc35912d90d561aa897a86670ccc4c5432f865e266a198c35b1351036e1ba837306ae0d741b789f913f6279c4f489e313a627544e489cb138626c44d180db06a60cc44c1898512fe25cc0f7897081b7264c4c6898f01b60dda1c4c37506e60d5c5078a1113fa27fc1c189f513c627541c3c9c1137223144dd438393fe27f44f388d113d10de61bc896f061625c21bcc33112e50dde281888e86eb276418889da86e70d5c1b889c486af0dcc1ba835706a60cc44ca8997131e260c4c2897f12e607b44b8437586de26921b9c35d13650dc61b8836f06b6269a1b8c35d13690dbe4ce8003133d0d764d5830d13590d6e197835713310cbe199832f13110cce1aa833312f10d561ac835512d50d661ac835b1a1634244a2435b8016254a1acc32d12c10d5e1978353130d0cbe199832f12ed0cce1aa833312d10d561aa83571a12341c4a14357801625421aac32d12bd0d4e197833112e90cbe199832f12cd0cce19983531a0e34144a043538016253a199c32d12b90cc6197896506620ccc6818d0112790cce005894a86630cb44ac432f865e0cc46828d03127d0cc6005894c865f256c196c88912ad002e442894880130024482800a86570024481800a86530024480800a864f002447f800a864b002447b800a800f0024471800a800b001445d80068647001445c80068623001445b80068007001445a8006800300044598002861f00044588002861b000445780028617000445680028613222c44388a6860f222444288a4860b221c44588a28607221444488a0860321ac00542ff907a002a17ec79300150bc63c8800a85d3197400342e18cb2001a16bc655000d0b4632980068593193400342c18c16000a15cc60900050ade2b78006856b15b400342b38ad6001a14ec569000d0a6e2b38006852b159400342918ac6001a147c55f000d0a362ae8006851312dc0034285896a001a140c4b1000d09f6257800684ef12b400342758956001a130c4a9000d08c62538006844b11e4001422388ee000a110c471000d087e2378006843b11b4003421b88d6001a10bc469000d085623380068407119400341f588c6001a0f9c461000d07c622f800683df10cc00141ed8862000a0edc007085a00120ecc007085600120eac007085200120e7c007084e00120e6c007084a00120e2c003084600020e1c003084200020e0c003083e00020dfc003083a00020dec003083600020b8c003083200020a0c009082e002a096c009082a002a095c0090826002a094c0090822002a093c40b001104961d9800882470ec4004411b875e002208bc2fd001104560f98004822307c4002410f83de0012086c1ed000904160e280008207070400440ff837e002207ec1bd001103e60968004814b04ac0024093824a0012048c1230009023e0888000811b043c000408b81260012044c0910009021e046800480d7022c002406981120012033c08700090196035800080c70194000406180c6001202fc0610009017602f800480b70174002405980b6001202bc0590009013e02b8004806700cc000403180620002017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf642cb859906ba0dbc2c683528b330dc44df4597829e273a2c6c58d111e263422e898e8b1b263402a898e8b0f2cf40038b3e8b0b2ddc0028b788b072e143408b868aff15fc4478c4905f2311a2bfcc470f1a31222bdc891113a32c44188cb28af32274669851519a10cae677832b19e10f7e67b800919f10f761e989f707be053c1b989d287a70f742bc837107a515e60a789d086e326e444a89bb06e211bc446457596d607ac5b4417d82fa225a0a9c5530b71053e4e4807f13950246449814f0122054a25bc899088e1da425b456f86120c44183456d91321da444c84470cd21a422b5c1e30416071a2b4c89d05a20b243e045678c3e1a622b2c5d90bae11822b1c6d31155158635886bb08b214fc18486cb1155157e35d86b505a21164184453f8d9214fa2aec8331042207a2aac4850b8515262df88948a8b154c2df453f8d9e0c2229ec825103d12fe25f843b086d14ee3328823103d090e12186c7113114e664b836319310a2644e87c7125a1f2213bc88f04ee0a2428645378b6e225229ac245047e0c1a1cfcc0d181e05ec3a0889a84af095c1cf41818302225a299c51511390f361e6889e8a6307a41a345278f4a1e9c182451590b22252284c88f0a1e0984283c519061113ce279888c8a0b19d433d830480ab015444945018142028c181432186420c7c18144fd91361c44496871284c3223c28782610a1513ee386889a89e31f0c44e44eb8a6e14e445544dd8fd61f9c3f287e9061214c429988aa89b3325c3f68c9889671cf43a18308895724643ab44a986a223641a5449b8b42167445542958b3e1694455428d8cd20c12111c7350e620c22074c7ad0f560c1201dc66b0d2100e65568abe806f12642e7402b92161452013c0e9111d0066014802b006e00e400c805b00ba00ec001802706160a54259888d1132224441484ab09520a3444b88930ed2126c27884ad0c0613f426c8305093a088c2e944db8e2a226a26cc4b71132186c44e44b987ae22a2259c88d112212ac44c8769105212cc26084ef0cda145c3498691124e0c22259c49b112512b6449815911b2119a253c4a70d2512a627d88908937223c0d780ea891b15242a04477846209f4288432799820c9c661429580ba00ac0138893023e06a40ac428b835212920d9c6630ead05ee60682b1181d020612583cc80ff01fc040888e81cb2f845fa40df98aa0c9462b408599ba037a00cc085113e10140148037111a00e444c80190ed22244449805b00ba00ec015802700060c2c072829502f612ac23b81af0366223c04084c109de09f444b8891113220a425b8665091a0a3427e828b0ba6088c182861b11390a5644c8891105222343b486650d261afc2f68295061209f426484ee8923140444c448d91321184331869288ef009c015805d1126056446c846686530c4c1e3429b91e60f3a14cc5d3112d0a2e44c86930d7e12a424640e5913222442788477035e223a042c0270056017404288930366056446c8466810b00a4013805b003203943c3808481bb18fc1844085912200e444c8829006e22340148027005600ec02e805b0032224c072808101ba12c43b486650d261a9c351849109b20a641458461010a141a0bdc893035205640bd818e8533223413e84c109dd0a2e44c828d0972118433186ba81bb00a4013802b00ba016c00c889301ca03740ac88d908cd0396449888f035e039200cc89100722264414801883470ca467340df8652339200cc0190346224c02e802b004e037c0d984b28347101444f41278fce1f9445540df912613ac3c6849b01be020401c8899006e223402e803b0056009c26d84d909661414332869308c20a34042c1a90535020e26084ee803313ac3c48037111a00e444c8769112200ec4148509000600a4013802b0076017401c8037111a13ac24d889905161da400c80df1122226441488930102199434986bf0a0a0c2428381a903661364146829a8033227c44888290532224c06f80810036003426e84ad06120a542558527034e06a40d9828d0106021400c81a302f206441e681270341149e449805d0056009c0ac88d908cd142633686908a07224c19e833b02a905e644b81790a06225214ac8910bda0a52256c48511290a6e256829b0919141e449815911b2119a282c4851129140e2eb85d28a031aac351869289bb188444e44d989b2137428842958aea0a5227fc62b11390a56448858d052a162a25cc4b9113113de27b889089fb22442b985430b1513ee159829b0b11136e26d84df0a210a36146889089e313c444644bd897a11ea24dc4eb112200e401b803b113222343b484ab093513de15a829d0b1113d62a7830889e31da4255849a89d7231c44744c391260e8423344b98d3e1aa434944b791321a44498868e896b1ccc455432999c20ca46714491806e00ec01c8899112222343b48491093511de23b888c896312c4447428d851a0a3c2c444b39126056446c84668963142c48b850c8937126c44644af898a13b2252c16d031d11de3b484a50bda11da0acc159112512b644b85d3124a172a255c5f3112912a6142829b0611129e36086c3115512964468193071e17ec24dc4ed122e13aa248c5f31129123644888990b121a4c159846088f30d34475834e88ef22343b484c909d911d60fe81f7060511c618484610c7a1ae2237c073091e)) (q (ReplayFast.packedGroup 6 0xd761bc8a8e813f1944203841b0826027c1ae8a568ca30de4549464f86f22a42195cceb0655068e66f81a28af3333c2bc464d999a15e22e9cccb0ba50c9e65783268c9332b41934421995610822bfcca90841107e622841e8833310c20c40df9882037c2bf8c4e81bf037c62e462d97ce18a65eb86239782161e5d585858aea2e5a20bcb67082d10465b28410881b2d8c206458396be0fa22bac41d0b0616145ae857516d916162c28b7a8b07160c5c4438d965a0e321eacb2b07a90f1659483c48a632c941de441d8c3e10742c38b230a622cca2c3c5871681187e586861995f218565718613959a163655e857b9556105654c840b86662a221f2ca2f06e10cce2128333082a102c5288a2d07c90cce1998a7a884b285c211c9eb1401053e4bf814e87bf25f40a7432b88460f7c1958cf487bf0f7c67e4423884a108c1958cf288470f7c67d4327864e32fc2bd8cb6864f0c9c6634421884232f42bd8cb488430c9c662441f883e15fc629441f81be318220cc4190afe314220cc0df18bd105e20b84190aea2dd220cc5851705105e2c18b908823104420b857516e5105e2c28b808823160c5c7440d881a10442ba8b70882316145bf440d8b062e321f4c3e9081a15d45b7440d8b0a2df21f4c58317150e361c683e90a622cea1f4c58716910f5621183d50a622ce21eac587168d0f1621083c50a622cda1e2c58716890ef620f83bd0a622cd21dec58716850de61bc8419013e29542084379866629fa1b8c371082e10341f48a5286e30ccc53e414f87aa053c1b883c506f20ef42c64449889201044464563987230dc2b18c3705b630e22b1c76511350be63c682f9111d123e2ea85d90bb6175c2b0863f0612116435a853f0ac510ae44f83ef08550e7e6068c0f073e123a2b5c0010ce6190c309445d87de1172275c0010ad512fe18584be891b0c3c24644dd8fca1f9c27584dc897b0c34037824d00d9044e187812f023a044a0bcc30d0979022e0b6817881130a8c47582a480cf022403382a080d301a404582a08b830a9c46382a089df2234277890f087916fe0c888db03290f4644a85c1122216fa1e5c89f07a2237c1e5447788ee223a04ac31101290f3e1e7889e878f0f1c44f461187a2227a2e8c5d1112d17362e688968b7b16f444a45bb8b762252303c5c11129173e2e788968b97172c44b4007800e181a2c9c593112109ae135889a8c1f0004309460d8f8a2272067c0cf111913b6276888c8c1713bc44644bb862212ea0e3c001038d1826388889a88e7000c2394603864a1e6a2f6c699113109a6134889a84db09b444d426f84de226a139c273113509c6138889a8ae30c8c2b845c9861a01b2069c0d31119032e065888c819b033444640d181a22232114c229113100d6185803482ab05544494227844e22620a8c15111251506187854082ff05fc44b422f845e2262115c22b113116e63e3889c8b231f2444e458f8b1e22422c4c5891121162e2c888908a27162c44845118f962272287c695113114362dc88948a171f0444e40e381c6223a070c0e1111d0f261e4889e88f71444447444b861a11ea207c50b111d0fce289888e87b3143444743658a1e223a004c009081d0d7e1af836511510dbe44e882f0a2a13c2020c0411132112c448409f87e6027c5198a35145628a406d83d9013e28cc06d8a29145628d428f888f142a2864501836f13ce02d44f443d9911a03dc4478a131432280c1b7832d93ce13444f4409f8b920f6450a8a13065a0f6450985ed0b92027c1b78a0513d60f540a78371078a0de42c683bd12fa22fc4bf45ed87b2284c2e4888d13fe280c04f836e865b27f4501832d06dd027e4f3809f13d1088e6068223181d082e105820f06050d661fb811f06b102b605880ad06050ffe00483ff081d039e073888e8bc71ce439f88aa8b1b16344c843d987b228722bcc57919ad174e2bc8cd48b930f6450f437186e226f20a7c14f1399171e44b807d037205f22e1c89b0c4e1dc438645b7912a12242d045af8d2622622d0c8950bb216f21cbc3a3072e22a211ecbbd047a2efa2cecaf50bba2bda2ccc8950bae15342e04597981a1cac6074567800a0c1a298cb31035a2cba27ccb03160a2bd457b8ae911c22b8226bcbbd0d8e2efa247c73b1155120e2e48896845b08b444c40c9911a032c46680c888bb07a41a84437823e0d3a02ac05508ba223a1f1c4610ace0c220abc15711250f76240848308fe226c44682cd01950f4e393872311550e0e245848f06eb223406988bd019d06de2b98577060906b60d681b7112e180c447437382ee05d418142bf857e1cac44d4359874e14c21abc30b086d0d5644c866510461a62197c8950b8224742de40eb912e15642eb85cc81b31bac373830481af223c1c788c701d502ee15682a91151002e2cb8599065e0d541ae8a5906b20f741e9800b06ae0dcc1ba8a3b145228f44f3838301ae27a44f38a2b145226e44dd80bb09ae223206bc9c113aa03644f489e7145628a44e489cb01ae13e444740d993c627444f089f71416036451043d387a627c41f180db140d0f761f180db07ba282c511800b147916661998a828b2f2a1454a440786662a021aec4070b2e0f64511835d07ba28322cbca3907b228745098a15146e28ac46b8a2887b30d745048a0707060dbe1a989ec86bb0d4c1e989f286a7) (q (ReplayFast.packedGroup 6 0x167c44844838b96248c24146678cc2199c18245b18b6222523c9c5d9093217323c8c4d10982188a3b3c61d09e1002e1c58a851012002a399cc63063a31921c5c891071622521efc7331125053e448814f08920f7a2b1c7670f26226216dcc39186e0b6c2b1879111310b6e16d888c90130d7404f4807899a127422547f9833e1e3c2864167900a200c184404b82ce012c25642dd85aa0b7445447f785c60b1a033c06700d2034a150c07f09460a823fac2f90f060a9a382c70511391fce0f082ab0b8103de51580f714511fc60268787111d1fbe44e88990c4217b4174850a8fdb0b3416347e3913a154430d84f08fc3223c3efc4cd099e0c123edc30501d2156c235421d83ea08741ec47cf8c5a0b343ab41ef83de07b420741f388f607cc20747cb921a182a28dc51b0a3a22aa27dc48b09f51f263e1890d07691426447830908b214223e3c88f0a2e126423d47c58032011401a414d873a0e020a5c14d02960d3a0bcc49d02f10ed644a85d707691f0e44a85d70aa215223e0c6470fc51dd6449805111260e9c08f8133070d1dce2f9889083cb07940e341d1913a07440e584f11046226216dc7730eea0b6c44c47738ee6226a290c88f094612c213bc5230a4222aa118c23104ed1efe0d7888e8e7b2264230873d06111d3644c8461061218842f64275846209d41a9427b83521d3213ac275050a0f6213cc27b04f212a2118c27d04620f623dacaa702ce2aa23d9c8950bb212241a947b1912a17bc2ea83d08b7b2fb41b8cc01182d0d4e44a85bb123616f201bc89708c2159401b40db86a6036c1b847af8082111c06547ad88fa16ea3c7c78f11291eae5ce8bb08f532a9c2cd8aa88f43325c4028c9880b7033c02d80ca8577303415d8c0e86970d2c474834e8f3731f4645479995962b4a3cbc1af0325150e0db8542896730342598c0e8753079c1a3420d8752224a104c20d04120c0a3cac4590d69041e44a85d7020d1e4e5ac84ff16b51e4661b82df18711db60ce819b1151150e2a185408c1317543b6427784ee1822381c8970bae1c0a3c7c55311211e36448819f0a8a22523c4c46f0916032a083c895033e15242a68890820328ac5148101020e0c1a3c2c1e709511dee14e85488ee306c43b7c3a500111db62ed88aa8ed7301460d476796b2075c5ad474f835e1d3609a818e8e8708540f883d8835706ac252474188c20c2431e86ba8e7f17642dd473d8c42143a10bc513042e162a39dcc7f0e6f323c64f47358c8e20dc35d42bf857e0c1a399ccb9075232ea398c6490afe068c2e98379010a0caa395c203043e0f62394c6410c361e9430747278bb20c22392c5d909751c8e0d888a88e3f168c2c4471b8b5e24a4287471991321184184862106a91c5615b82910ba11c4e44e88230f3a173a24fc49f0895171e0cd81a703310fde44b83f7023e171a388c30905d20b5c28542818a1a0a042a446dd911a145c242844c8b9f227435e86dc8b87173c44b43b19136215c2e141d78762075c44d470f8eba1db4093470d913a164435e82150e0f08742c447058aa2201428547038ab21742085c6250a150426085810911511c0644684dd0d7a110427746378c2e18dc307409d85de027416345df8932177c2e546ff887e0d5a18ec7b1063a227a37bc32308d11b9613a828508f51b7e18484610c7e1aea36ec89d0a221644310855106111b1e2c882e109e11b0e3ad8767024d0ed62a885ba80e7226c03983b48d831e7c3d083048d7f186c30743e387c622622e7c4990bb215ae14c891f0b9d05863cf856a82b7056c0b084688d7b1fa4359c7eb061101ce039835b86b622320c0c89702fe232c0c0456b8c3a15aa355c1cb038d023e0f381c6811b023c04683c68d530c6c18c83028d4f02cc17782c68d171a1c34584f08d43145444e469f807a04e401a42df85be1dc444d464b8422084c18146338c82183a316c62d0eca0b6c44d462d8ed62262314cc1b183a05ec6008be317d9188e44680d31186033230fc071019d18665f48c028c2b2fa45fe461397862f62302c3bd175916a65cc8bac8b072e645d945318a62160a2c6cafb161d161e57d8b148b0b0ccc572457b959e2b922bccacf15d509161228abe8aeb2a2c550416b82d62a6a2b7ca8b1535125624a862d17fd125624a862917d5125620e862317b510761f4858717890fa61de8585175d0ef624a83bd07d210745b044958aea2e6a1dec495077a187c5934495882a186458844158816185457e440b8666184c5734333866616345684333848a15ec5604245848a1054557424582d6102c54e416b87ca0ccc546406d861a0284037816b00d908fe12286cd0dae08fc2b744538c0a1252228c60508a5109641d8450884720ec319440790f6192a1d6c87b0b510e4e1d6839286a70d4c203437186a628641b8842514610f961a983e50846286a193c3270af11936193864c8c931924326469b9926329234ccc9519451a5e6498ca28d2b31c4642469398e2320a348cc33083d1a3e6048c208d1b302c60f46819812307a32fcbe117ed19765dc8bce8cb72eec5e7465997762f4232bc41717490e3658d838c8cab2c741c6465395e62c1a328caf1160d106e5798b0888272b1c56d400b80162ada203ca1907c90d4e203835313dd101e4f58a04865733a4195437999d233b204fc09f1545002e04f800b1549) (ReplayFast.packedGroup 6 0x24c1a3427b880209ea032c24f0dda226a031c06300ca05f214fc55b024213544494087854e021c14f48c18596091c1634799960613e42ce87988e37223c02980d687c7226423083e3088a1c6a41dc36b06da0c1a2f2c5e5112909ee41d88cf04f522d655385a3155122ce5de86d7177d221e5808ac90af51f861b687e090cf085c45a858a8b27164c484858a90a30d6c2dd484d800a0c223f0c36b10cd06ce3c081b28e5f04dc14546f78a8204842ad8893074e0d1a34ac89110ae1f6a349cb2101c62c7a04fc09f152e2a7a329cbd517a6093c376889a8c5722742a986270c1b142c49c84f08217227442b85d90bae1af408583088bef1494295830888db0fc423645df913a1834495859082a3015c02f81508a2b305c60c859717f2185225ac72f096912fe12786e9113505960df84be82bb05740b28468897f06dc25f441b8ca6106c57a8af715da2b844708ade860313c418085b8872b087c10183f284e7173c44e86bd0a2a247442b85b9072a18ac18486f704e5158e3ea8897024e1af43ec85de883f107c2b1440d883e1a4a1e2c3c50819027e04f8ab48ac7213434a4417909a320206fc0df182630b2208c4110ac6105c5d344d188222e8a20cc4111741037e06f8850817330c420c40b7816e02e20c9c0b509a2223a071c8910bee2252054c0e30152064c0d787e08e23225444e88910aa620c4140858b0a92088415987108d83073c460463b8c761b023c7c1c31165067e0cf878f0b151e4e3c9889690fb067c3c785128f931f2444a47298cd61ca234fc2070d3d10de3ce889c862b0fc421b40e7838a039a0f2c31903c9080610083150e61127e378849e8a631b3429a86d70a61210e64b8c990a7221f224bc5ad08fa125c225471b8e3622620b0c6e702c114ce202853310860f322f4c16f066217a40c7462f83ae221c317459f8b3e2aa22bac38b0ae919f60d685ff0331187e30f888c8907120c44b44cb8cfe19f41824317862a0c5c18144ab8eae12ac0c984cb01522232463cc2f08312306460889c918b014401a40b981720c0a461c88d014e033a460c6bd0aa2183221dc89108761a42456c54b0a811fe607383048a1b2254456850c8fb722542fb8553115a1fe2271c4e31139039e0e081bd0b561f6a055c0ab015e0c0a013c88f01ce230401342db85b61a4a121cb95173909061208243115122fe60b88bd90a230ac06f48bb8ffa326245ccaa7052a2aa20b4caa702d22aa2149c29317f122de446844d120e13ca45ac2b5061103ee0118021145628a408080fb111a20f44474243977a090c5df46c18d82185c30748b38a4e18743074241977e2ef412088b189ae2262457cbbd11de2efa337c6ed0496226a146c66f05190f3e44f83c911ea0f3a0fbc4c508fe16b40fb44e38aa6209427844df912a1a8427184df07c222b649185368bf7224422385fb0a2504460888306914f225c56f859d15d22bfa413c891088e209a452c39d069a23ac269464f911a27fc32748a38afe1cee426873a9143327c2bf488b8f0e223a27dc4fb1135222644a85f30b310d7e44a85d706a5094e37786f1060907de37884a10895079612981cb03ee079209ec13d001a081c01e887e81eb00f411440f381e603d41af843089f32c1427c8adf15d122160cb88cf031d220e44685f30c152206057803490ff0c0c280803490fb0da4454460b911a1da4223860a90f702ac2e4486f95ea179457b422d913208b4472822a8b9301e42e44097812e0264181486d993e30bc647841910d7213463f486991ca09ba26ac39d068d134e1ce834e81c71354269830481c3038446680e289ff18b43af826e83af075c27f889888df226c13988c304d90d6e237835a90cf059c001830690c704741a3486180060c22322c6450c1d217e44981551182055a42ec1d70c3a09aa02ec88d007e0b64068404f80ba013c0aa485b8c5a1d7c13545b197522f1c5e484d7172a16a224fc4cd093d05be2d8816f112d10b644f816d0859216612380a705d61fb2283c5170a0d2156447836512260fca399c0f301ea22a2398c24903ce1aaa08ac115060d1a464488553104a144a327c0db07ca03dc509426988b61bfa117c89d0c360dba113c899044e23b41174103913609a4478826a81fb040c07e84668a630c8c18443df87be1cc216dc2db0d21037e16d80de87170e2c32743bd8ac614c20a7c38b0ac6053c1de8bb2881b158c20644118ac6104232bc5630cad0d761c5835c813f0e2c04f43e98716158c0a783e88c0b053c1c585630c0916161c5814f0b09102e1c5814f081512560a785630716125220ec14f0716158c20e8bd882d7053c1c5816a882b053c1c58415161d09161c5814f04890f961c5814f07c9036e1c5814f01b50cce1c5814f06662baa209c00b082519261ef8648864f0f7c193464d87be1932210c3df084115fe1ef857e8d2b1ccc34a46938e661a4a20cc2db0831107e16d8c35083d21463998c6c909b1ccc637484b825e04cc1814847823e05fa2f3c4f915922b4a2f2c5e70bca0c221bfc37f194d21162ec832e90832ef411f8bbe89f71d8c27d446f88de225241fc1ff040a0c0a41eca2b0a3e28a22dec89b17ca05ec2de483b826a06a40cb482b8c4a0c22413c5f30a25208664b8167193120360a7838b152e091222ac45508720d5a404c23d17622e4c5ce459f954e)))) (q (q (ReplayFast.packedGroup 6 0x1c0426e8487116d22ee45d8c968dcb07cc372816688ab1154182492d8fca1f9c49643ed87da0bca0bec89707e2047c0be4847912e0fc4423438f911e02441c7463b87de18ea03ec88f05ea01f2098c1310605255e57f83d4811f023c18148f9883223e22b5c56b112d25565e5865e92a316342ce88948b0b22542c2895092a7135c5ca49518b3a1632364cba909ae184a349c6c90d25247e18e891e914f2b4c453488b8136222a044c0790111253e24c8298929b1d8c226494b8c12152205ccc170171252605b828a8a2b145405c490192020c124a3c4d11769172621485c88ba70c842e9494585660c2248ac9150531222e0c9888a889b1304226488b91161d5a195c2b30885068e0d1832a9283229c1e24933945617dc51443c991fa0f22319c7a50c6523ee06d856e91f32ed447bcbcb0f1d218e12c88629197223c2fb841d08b20f62459c41d0b75218e1f783c6876324c447f88b30b5221bc2c640d381a60334311835b0761195e6038c1a82e707ac254407782e6225c0dc80768cab301c4654571992e1f8464c45518aa215c231dc013001e218a089c1750026044a0dfc1bf038618ea09ec011001e04f2208c65508210e361c6841086f30e3432b41a383460de232fc8f70cbd238e47b8bf28f1f23dc5f8409f813e23ea1eacb1907a91b8e55988f883f307e447146a788061a9a277c4ef111918ce37186328357064c0d540f581ea2262040c081113d05960b881648d83076436046eb837e1e3a0d0c0e3034116f6375893282f311fc0bc45158a2a16f21dec94107790e3e218838e882b10541de488782fa01ac0bf458795fe161a1dcc3b9110d250e44e88230c4e13c23b2c783125d1cd63c087348a0b191c2824039807215e227ec76505b213f24a0cac9082924fe3c187df125f24d43ab437186e202e247fcbc911fd038620180e0877324fc57f42a783d60ee2030c061054d04065158a29125e0402118c2310e920982171c2e3115124fe2ce8ae0927b1e7447048af910a0664051837280fb01f444742eb882e323a070c2eb03f20382406cbbd177e22cc40644ed88b2215210ac21509d916c647f88af0b6124ee5d88930921f243c4474247848e02ec15348eb85d223aa49ccb1707a9044664b883b193101860438061022124de55888f8811f20fc04749338902201a498cbc711fd24be19185f6925b0e6c35e48078b5a201a495c5590fd615442eb8570815b02b42e4492980722b52493c0390af524965cf8bb092472f1c47f8bec878b2c4c1e24115854e021c08a473783c6071a1efc69710d61cdc1ef491f8a762272365cc9711e2326228acbef180214543658c16804f01d4013491b809a026434f45d38ba60c0a070c259059e029c163407d80fa038248cc6271046215c27846138b52184a353c259059e1a9a48bc5ab0b5a0c12479c6250f99141628288f282a7225442b8152830b2bd40c28af69227223c3c584a308f513be220851909dd24460d68884921b243444a490f8e66035a486c8571217154c28641ab899213040d5888e921319dc226c7870ead085610a844c920f0dcc1e346338c3a18ca482c7c70a11193e44e86250c9d23ae16888ea8d6f190c35b490386220c22480c45b10a91b7e36f83088087006402146058c0a184a475c6b712161aea474c8570f9105e62d6817889f7187427d480d8d9a0c22365c17b17c51a4e2ec85d70c121b2c18445d3885213aa042c5d30109194e49a87630dc213043c18756816b23a405a880c87bf23ac1ef46138ca6184a0a7c8e9016a1a4c0a7465f8ca6197a072c65301c9181605a88e90c09161605a88e90b09102e05a88e90815125632988e9016a1a4c24a416b816a05aa20ac0b511d21052122c0b511d2091206dc0b501b500e64748038866723a405a8332882723a4209400b91d2002c5638adc834723ac0d1408591d6021247fc65317b923ee4748ac491f323a456148f78ca62f7a36fc63f0dbe242c35b402b805611ea479c78b0e4f116c3584043808600d220ec5d70e4d0fa64748653016a0fa430988ed083923c641d831102cd161e2c383c491df2094470405780ae017c25642f385e600220c0c897023e0602476c8af175123ae66c83f919b513e657784f882b7056c0ae80ba8ef70adc3bd41858bba061444b48e9957205bc55d45e7912e2b8457685e685bf0b7c44c48e780be0c1a465cc1b0ce119e64358c8e8ce719cc33c830481eb0b6407a464f913a1fa4288460b8a3617c4305458d8b1a0ef2224c449112101b603d824d00d90a9615288cb054d060e57a818315ed183e5158a290a5e14b629688aa87cb0c14129860e865b02d41f2864e816b279c4f4832d016a223a443cad515d2221a040c3f50101239620c8bb48ce3231c451466b8cd619c418243e587ca036c41e8a148e43128c39048e3816e0bac46048e1926a207a431c6a903d2218a089c6a90225237624285368a6b2ef429a8bbe91b30f1457f8b128a632ef42988bbe91af029418342a384960a8a3f9c5bd11790a8e23487f3054601d418347178ec6122c38b43c58d260f121dec69307790f5634983d48cab1a4c32a438d8d260e321f4c69307d118163498604883b1a4c20e48d591360c1c23481d304e107760ee81c691a70b6444d48d183d61aea466c05500a21fc435a48c98352063a058c0b1009a00d22adc1e908ba) (ReplayFast.packedGroup 6 0xf22009c015002602b23e5c053098513ce3e584f280d7224c44b839d00d5102620481a28a8b22542f9854484db0f041dd826c88db1e6449c442b95921e6201dc8230c3600ea1f6c84b11910d963508849079d0c561d583ec821b005c008889f063210aa035c893062a11b4086806a83db07b41b2465b84960c0c1b9887a8cb3196432d88ed17690a8e1f782a2930f2b243cc49858f0e190c33986b08adf0cb42b7497187de02ec2e042d58cca1d0215ec89b00e20af416a8270914b03cc45284a9023225c2218c97d113503b621880f303c212a203ac0ef00ea03b200fc025003e1b6c44d47e9913a18843f485109307094c0d948a79616229c1e24937953e24da3cfc8a707a91446288889c840f13044ff40f59132081c07a4083911a141c041460d8c1a227231dc89d0f3e1d9a26dc89b0dc2136a31cc3a70c75185e29388688763160c1d843e58c72185c1f249818f6a152c06c497f95da2c0a4bec89f07de092c1e548b38ff61ffc4554389913e092c1c447bb912a18843dd88b292232ea426b893a876324441d8497b913e05b448e497981362152172cc970d960ce402c42a585ca0aa41524903916a240a4bbc09108d1019644f85d111ea0fbc44d83c70ec60194497433d86760cf2194c329113d23d644f83ef0535235e44f842d11ea0a6a355c1e30d55211e0e5808e84271164109406b912e047c02c884702fa01ac46b496792ce224a0d9c76903650d9e1b388908407080c35d411d9126014c449811d12cf0e9c1c3495f86b6181a48fc5e50a6d247644f83f105350a36182828d123d1dfe31083088e67223c28e877f08f519fe02a820d070d159e10683868a23144448e85b8820b154c2ca4033820a00cc18141838306159c4374513913611a41364367888e144a1abc67f06ad03ce079836106ce1cca1b2c171037a19cc3c086b084c3226c038896682e71ae42318172843f09841b2821f061101ee03d8896922323b449846cd976224c43668bbe8a571494295873c86530fbc19448e7913a1e74271448392be24442414703891212ea36fc0f911cd00de2e18703006e1b7a199c0a3007a0cca074c1b701d22382481c7a912061baa1cbc3fd07d905061ad8102825b0504096839707d9229e0b688951592229a15fc3050c820f92111c22300060afa46bc8d702320c1a42fc891113a154c4128869036e217a48fc2530c89245620e8894918320cc41c8608917b011c06b488b913e0dcc1e442118422227a1ffc2f707fd084e362846284230c4c200821104260dcc2e847958d8a1e52434c89d0aa6209436340d1911a033c068804110f9067e412819e88af212c14544398872115c1ab484192e621021e8c88f035a06a41e8840e867b0cf41c346cd92620ec43668bbc8fe308343584675917a05ec60b46338cea18ca1e4c89f07920f323e6c0550fe21ac23bbc1db03b203dc499888e8a9f153c40287cc8dff0bbc46046f3813e2a141ae43919136223444c82d90eed093e44d824f0de50dde448837707210ece4468041076518ae14686fe84af18ac448408f84ae023a2a1c1c10a850cce0088868848b091419942b3856622422a3c1c50a8d14160b885048e031e7c38046458f3e191238ac2910e29218e189891e8ba3218c44f44eb814e222a14dc89f05360f1a04ac07101290b8e44b89150ba1044e12e84ea801f003c08942bf857e3032123c2e3048d25d600f801b0dd525ce01280210dd525c60f084309197232c44d4487890e22324b7c1f30611235e0ab805911ad077641284f4839307240ee496d842e1b622a3c891036e20a42a3426b83ae09aa15fcc0f05760afa465c1cb04d516862d088948baf175c4654557912217cc34845478a8e209a2a1c5570a85148602a85208b4312142d04505906e14124b5c1d704e125a62cd830880b3055c02c838692cf0abc137487b80de21ea4b2c37301561d3a0a9c153112920c644d8249039609c21bbc83111390a7615a829d06ed191630d864483bf10c407981de807f223401f80f101990cce19983c492c7016c2344097911e025c181804d01ad258617388a892bf225c2ff84828db30a043bd830882130424399885487c7226433183e28713227c1f786a907950d461a886d9071113ae18f84ea92bb0c0c23a886990962312136c89b10d209b23cccad30bce2bbc3cc490b912a17cc485495b8f0219dc32386b091df0cc4477476589821d9237fc3050fbe1bfa3b6c88d0eda188a1dcc24903ce170204ac2af00ea03bc04a4333865a0e2c54f893715aa0ccc1dc8894925b223c35e892d08b20d92013c88f01de009a20acae10829250e5c986c88f6b0c744a147018c861afa240c8950902243226ac31309a91bae5538aa911261ed438046db88d211ba335c66b0dd60c122a6c54d11390d4630486db0711077e0ef835088e7168c23944a7913219942534099813200d203dc07b02f9256607286808e2b0adc48a871482a712040a947238f5222d418441a7834e1c8a315c89d112a24342a9885709120a2436388668a9b215c31543d18946225a159c8950a9a162c15983d08c9f122c0a944f5913a1af42c8864f09e9217e43385908c572274417862a8e03057c183455b86d20d8c4544239860e08e4024823686570f442c58217065504c609c81308127024c07c885e83730fbc2ad407d911e014c0dc807c890f)) (q (ReplayFast.packedGroup 6 0x2166648084808f0d6c2254011808e224a006c011001a04c441b88cd0069092623a82488ccf0a24420400f801e227a2e4c00d0b91169e0e18666802f005c380420f841e2272181c30311250f9e2d388928773253c44b41bd84960f9a096c1bd077104ae0e1812c825304ac09440b5869602d2199c00d066515d63c7899a86970cb42ba41df81e60e9c0ef811906950fae072868c86b3013435442df91322e4c1ac42b385be085c4a2420f8c4a200c28541bb842e0a04159830880130fac0dd80088273094c394830481db0fbc076871a8133014c09c820f01311c7e44884450e3d1c1e44884450e0d01de44b811f00ed152e2a585ba91e716342d48926908324ec2c84425884a0eca417c2210b11187e01e8426849309242f5406980d2187a3e1c21711e501d617a805300e90f5644c882907a91d7e15787e087c72e4c44c8ba909ae23e21eac8990ebe0f8a139c787113a20bc331821304e5008e011884112810d665ce8910830726640b583d50305008600d8531101a00843e186a10a250d161a2888e860718e444b8359035205b418c877500f60c0a426c7a9116a21324cfca850add18a65fc86290cb2301245ecbf90d1e1a04602817b17c60d0a32cc659117a1eea11cc1b90471202664b8c99117615c440085d9091212642f184bb84ee12ea302cba91012135c302499b9752251c4cd47f183d61fc24cec58d09932e7c5d884c8804b254c3024023804a008c29a401d839a073c406401b8036007429a499b91ee254c1a148d591aa22624ccca850659213642686ea932f16f40b08304932b1ac40e986ea932711dc2dd49878af2261c3cf494f8bb2253a4c8c8c707bf33241ef498f83ca17aa4c6c3d515d11dfe350860d0f860a043bf498584a62612459c8b30611262e18e87a3053526262ef86c70db111ee2fb847a91bb09dc23d45e58b22179446e8866811b16341d8400f811a003a4c2c4970609241e17d8bec8b9f073c0ec85ce87ab2a142ba43af8db60ebc4488a850aea0f522aac41d0aa9077644e879d03b91a8e35186af120d25fe24e856a83072ba40c145a78646057c2d345558aaa0c224b8c9310f7524ee28886a104d524a65ce86cc920f2efc49d478f928e1e3a0c1c8d90306241a366cb950d990d0e5ce88ec867f0cfc1a183869083240c49446cd90821b343d4892690832e5444c8bb10d9a24c4420892692af132c0fac3e5061107c60fa81f10b1124ee5d4893a91db1ee4476472d8e5a180a1eacae115d2225c4ab83d503062b24493495b890a219a1b3c8910aa60d9a4a8c89f07de0c4c3084943886a0e02404c57b0b1a2e5444c861310820fa23c7c8f710121e3a424c643040513a641b895a87cf0f9c1eb83ca819f0d6c27480ce88631a8442b8849086123f609a814c877b16340c183bc8b072e7c2c145ff835a17fc0c746e98dda1ba41e3434d869223f41a6479781361e5a056c6a1015922c664b8801193114d629a88b0927b255445e865e91db23dc3c788bd91da2ec22f5c3330605064607185eb032120b644e855310a620b430646ad8aa622721b3c891105e0d9a078c88f01e222f22f6c6ad0d4a17b2371c33102a90cb619686e3152e15ba48cc0b3035e063a483cac9112a23641e2859d15c2249a29ec3c7113a0c7429e48ff8d4221241e648f385660a0418486bd11e5238e234826e91a7224c02981af0121232e4478a13107a05aa393ca8501b51a4e542857a8ce7166c2c743b982e219cc39343af8af2179a1a2c053075d0ade349841c808f0adc0ad815708ce04640238468856f224c1dc85c106060d1415b48c9913e092c4b883db0c211afe44a848b10ae242a333c6670d7d211e44c84470ed216ba06dc0db0dc62a5c47d47cd950a15d2236c41308d91f2e005857908360614464478f979a1e3a3ddcbcd11c5197e5e6865e8cb32f2c47144d189a219623dcc4d1176d106620c865887ab2c041ea43c596020f12379c6f315ad027e04f8ad68af3027c56c400b813e002a05ac0b50af115ee05a857a8aeb02d456a432d865a15d21c5c32d0715036e06d857487cb0f9418247158f721eea380c015108d04b60e28984825304a4096464f80a21f3215fc673057d151e327889480d701ac44b45438f96224a1ffc837127906d60da83fe87a306bc1e8433383fa0cca12dc1c50a8500ae015888e807700ec44c401384b6004a279c4f3111914160de8504838307042a346618cc21c02355c715112d19a62a989188c8b19a4377864488db106c236438d8de62c2c3558ad9071a24e45648798919324e41c6446d88da0e3233dc6f300162b2456b841b11920de20b2c67b02c902c610280b0919321dc58546db81b60e2a0b2c45b02c9061644b8adf0b3a25fa0c1c18512ea22d40c146ab80162b6420d424984921aaa20ac07b0d51102e20584148b27250c44c452f97522ec42644375945614bc51442df8b262242067c88d06ea0b7c06745f1888a16ba20ac95108290ade0268386800f17c4003406b912606a40b6813500d50a6614882b705311ac644d824b0db518ee44e88570c7519be483889e8407080c35845b1912a122448645a9992e3264401836b12062242264c5b1126112fe33784bf113d0e8e0c984c9031d0bee49888ff11da16a2004c2fb0746002243dc8d31195208e3ce853c8e432194390473d913220bc39e40ad9092) (q (ReplayFast.packedGroup 6 0x246c4b28001002a05bc04d84a5112e066407180091122227442b879d0b62054c42f40bf9122154c42b879d104a1f0a04ec877111e06bc04b88851122002404d819901c605bc00a889d0cee20dc411815302c206da04cc947173a22f45d882db12621a5c314878e812f005409a8891026e20dc33b88231139025641f86a6802b21d443b888f035e026c00a813b026a1d3c189819902ee067404a83bf07be09744528096812b21dc4478015001222444a886a1113a154c04d81af026a129444b88910332038c09d83130e9e05bc2db8107113a12041f7882507aa246c4b280010f0a083c44881b7104a06ea00ac0151139009e4aa893d09ae090a00aca1510ee223c542809b035e2b2407b8015094a2b7c004888502de22440cc80e30a8e27fc2bd8b0b01b62b4c4a088970b3a16345cf852f121a120442b878d0bba1b6c2bc87991272154c5d48947071a1a642d88107101a255401383ef111e06bc04d80f11122209400488570aa6092c38580950a16138c41d831d0a4e1e1404c402797c62fb40ce85c701e20fbc1ef80270cb22094653809d10ae1e3444880e3090220942a98633036e21f40dd832b0c4a18f426d87590ec2230447081ed0a4d02765fc86290c92300404e8577036e149c30e84f0813b321c10b84b30172107c34b844b034602142bf8c9f0cf231ca04cc30b0cdd005643b888f0012026c0d7812f002a05dc03b81950d2a0d6c2e4401590ee04cc097888f1122209400488570aa6329c6438a15150a036c1c68b0b0db615e404d81af15921e6449c8699175203dc42586a9085204341f7801503ce1e14216816f114e2f8c0a3889715be1ecc072899b01ae31cc2ce86bf01de27fc2b887e10af6142c2c681d70c4e2e7c2978899172a2fb404785311846184c30c864d118e19e464f857f010a068c193869b081a1a342cb88bc801321d404e8877111e026c44d81af027610043a78177026a0664004820b111e014c1d0819d080204d40d7809b0e360c5417a80bf013221fc19081e3070206f411b8123121d002644e809d10ee223c04d889b08021d3c00480f3113103ae10d882e8187107436c832f0d420502004c89b10ee223c04e809b08021d3c09a8891035e1294004819902de04ec0bb8553112e171c0ce80e3080204d406140c1906e225c073866301c621943c0864701da080c25080c101d611f416a40ed904a20dc3238645051a06dc0f6887c8013227404e8313073a21dc44781af013604d40cc819d0802043c00481b901d9043e43b888f1122209404e8313073a321c5f28a15150a036c36d8579026a1004215809b0e9e1e7c1c688a709a203940d784a5112e167444d813b02ee2b7c0b78199033a038c2e38ac901ee2c2c4cd867702f603c412583ef036a10c43468c73004e041c0798899172616845ce89ff122215ec5f6858d0cae1b2420686190d2e02e433c8c9f0262102404284211936322c63e88bf18460b34177864b058d03ce48d820106e503062cc832f0bb21d0205ec0e3020e0a043a0409d90ea227443b888f1122026c04e80bd0f3a20dc4778879051502f6447889b013a21dc04d801510f20a2a04ec877111e224444e8553035e026c44b809d01e603c438d80bd113a2244412813707fd02f60cc80bd018221e40d7809b0332038c03a889b0496014c4488825110a05bc1d3809111aa0cf4256897d0e3e1dfa079c89d013a1e7444788971122209444d81af013620dc1ff88ef10e221cc43c85e90023092c43b81af110a05dc0ba809b0332067407185c70cee2244412855307de0044274873500aa07c415b833d08621e32061c24b112220940d783ef002213a402a81f1067a1dfc4be401187be00441cc83410676232204ec89b10ee223c0d7809b013a014c1d380c307fa0fec12583ef002a0bd438d81df033202f406083b7020609bc087838e818702741d3889b10ee223c0d7809b001203c412583ef03d2005438d8199110a02f4060819d01e6077c1a483bb0232238a04ec87917ca21dc5858a150db6223c54280db0af2061449c8ba9035e026c0a4819915922b4c4a085750f961a64072889b02f61a341f7824b01e206742e38c87112e167456f8c73113a329c07b8885001e0f7c0b78177004e02742bd89ff0186025c18c81e70f0a0bdc2e088c906c211a22fdcb9512510bde00080c501c622444128553113607dc17b889910f606dc1f084e710f9027644d817b17ca16345cf852f17da195c20686970896068c042857f193e19e446380b918461864166809d107e164a013c88f1086009c08842f7912220942a981c103ee17ec2bb81388293226c00ac133025e223c0d7809b07de196c00a831903ce0e243c283db028e035c07982f707fa1dc20a3c14702920d1a1efc2f70edd0b9e20680b907bd009e173802684d7036c569889715be25042ce857b1339031e06380c504d612da2d0c899108e168423046558caa0212420c44b108124ee04281a291f32a1406d447180aa11c2466c6810ed60b6c4c848a38896228664f88419082068a3c7c44b118e1e3c0d1486b91420212420c57f01091e3e45180848ce31dac33880848e0331f43284699975219744a9841881bf305c06f4417882e3242347c86b0d3119464358c908c9b301c60e4649980a1a3a005c00b0ca1104e20986508837002c20d444b99921922098ccc90c99) (ReplayFast.packedGroup 6 0x1e5c05ec787113220942a9816d112e05bc3aa874b012a02f414884610be20c2205ec16d112e05bc4568305093a07cc0ca40958bb2264a015c05b113a10c400a80951032002444c87290f4e1f7c0b688970946029c336889b059a05bc0a98527130a07dc023802a812b226c12583ef11be02f433781e700b622742188611002a154c0e881c70422034c2bb8094817b21dc053805b0b8e226c12588df07de18441ed889d0862005416688250aa60c2c05e830b11322274394816d112e0024251816f0f4e149c3ef898503ee011c40c802a817b16440698211058e1fdc17682970ab612a2015c87702da225c00484a30f0e226443888df0cda20942a9816f01a200ac44c80e3020e1e3410b871901de02f2015c67d0f2e1ebc015858f0a560426147808a81df1d6c46040d391322274394816d112e0024251843111360b344128553049605bc1f7836f0b22075c04a8573036e1f7c4c2804704e20abc14187e10951025644e8553104a1644434887702da225c00484a30f0e237c05388990cda05bc40f87550e9601c433e8797081e1aac248890500821d5443b816d112e002425188df0f2e029c33e802b0e5205bc07781230a4a034a038c0e3042e262202dcbe510ee05b444b859d15922b7c2098b0b002a2e4c1bc889909ae2ea432e80e51136092c46f83ef0c220f6c44e8431037a0b3405388250aa631cc0bd817702de321c09a81370312212c6538827150a079c4ff835d065a261c45383e305be1a345f68657081a01c41f7817710961e140f380010012237c05388990cda04dc0a9889d0aa6209441381890f0e10c444d82cd049605b444b816f094621cc04a87a70a4e1f7c4c280ef008e010402d88c30236075c0e38271058611a43b8832306c21cf422c81088237227422f87050e79025644e889910e2029c41285530b2220043a58147028101c65fc8069180202e433c869b0896068c042857f193e15c408885d910a2016a00ac89b059a21dc05388df18e6092c0bd8be502da225c2ce8ac915be104c0bb8175190e2c2c070883f012a00545d48a130db6027c0c2893908221a64072807106260eec18c86a9194e0984425803d0f8a2a5c43f8111024a05dc354830b07760c4c18e8677113a20942a9889b049605b444b8009052e09fc237826d03ae074c1ad85b9060e01e441d8119057e0d342b9811a824b2fe43408125028a2a9c49b88a713361dac20686970896068c042857f193e19e405c8c0117da13242c68927150a23ea092c89b02f62f9443b80e102da2b240ba8177012a284c36d809f030a225c2ce8adf08262c2c49c84110d3203943408ba9014e092c46f8199150a036c47d88a713361dac20686970896068c042857f193e19e405c8c0117da027426489ff0b1a031449389730a25046e106881e80e321dc070867702ea237c0bb80a71136092c00a82ed059a20fc3fb80090f0e2274412855302da225c0b783ef0e6218440de866f0862212c1ed803d0f8a171c43f88a900aa0e64038811b0ab60494119850a80e312a413c834f029605cc0f581e102320664327830701c6041c3c6823f00e2159411582710e22075c40884e28467075c1194131865204c412ecca70afd090e18e8669113908e644d82cd04b221dc053840307de16fc44e88ff13161f6c271821d86b625aa09dc82907de16fc071889d0d22154c47f898b088a10fc09d420b899601d20f6c0e7099606dc03a41e38bfa180445541df913a1e943b340d7912206dc44e88250aa6038c43e81ef122e149c06b41c982da225c251816f01160b8c1dc846b061216cc03c83e48377133424b41b598e61e6a0cac16f01160ee438c4153899e09a20a4c5ad0b56245c0db845b0c55051e22286c50b5d050644c88290cca1fbc20e83530a920d6c2f787af094d04c6098893a8277245c4c440239752061449c869911ca039434082db0d2e112c0d180850afe327c33c88c70ed6266c01188f682271afc2a987b110ae1ecc31980090b7a06dc43986e10cee128c3c58877033219f408980ed060a149c12d855d06120f4c22c84fd07b217dc1c1412389461e2c0538755033219f407681f3060a149c12d8308822719f406687890bae0d4a087c8370f3a23bc202888481f700f4213850c81ef0c241ca855e81e7284c1ba816b13fe130439940f1843a1d0c2c4409d95be1324135809d0b1903562eb80cc8197032c06a84c10a3e244a04ec0fb0eee0272077c3dd093d03b63c584cf08b60f4206bc28110bd0276426892680fb244c0f9847709c20c2442f80730fc613dc212849280f31bc440340758fbe115200ac2cf107e0b1a004c89100ea002400a88990a990056447801510ee026c0d7807d112e01d4004889100f2100404e819901c622742a98857104a1e742d884810c76217a04ec89d106e1e74477407990ee0054447809b035e0d1403c807d112e01d40048891017e17ac44e80010aa6215c412879d106e18340eb811311de23840cc85e901c6027205fc12f02ea221204ec891090206dc05f4097912217cc14e82170aa901d604b8899002a0e9c004888f112206bc04d882901e201d444e855310ae189c3da850b1076117204bc01506660e9c44781af01360bd403a834503d218e403c84290bd61aa423a81c90471005620280091122005404b88990a99025e04e888f10ee06bc04b888502ea))))) (q (q (q (ReplayFast.packedGroup 6 0x34207bc8770862154c44d824b02da225c0b783ef013204d426985c703320d8c0d881a705ba02ec15e82710fc20d6c39f4095912e025414c896e819f19dc27588730eb611944a540a7893a226c3e78179008e258c13840998cee21dc218882502da225c0bb88df02de0fbc40f820d10720ea423c8099109622bc1b18325034d02664128553103e157410688c108f215244008464812f2154300839a80d301a43f0403f90ee05b444b817711be05bc0048373109600f43cb867d03e60492015c87700120fbc0b7816d112e226c12588df113a154c2188869104a164427181d70cee1e1c0ba8177131e0b640a6801500560cc42bb85730f2e00fc0c98501102600043c28305100a127424b80f6807f21dc46f83310f2e15cc2bb817502ee263c0048787113a154c41284310b2221a4271816d112e05bc33e803f02da225c3c386770aa605bc00082b906e600f40928813040500fe0548305125e127440380cf053211ea015c89b11be005412583ef0c2206f405382d9113a10c427181d70aa620942c8886907b605b444b817502de002405e81170056133424e880702f2011c24b8271055e1f843c285010c3e0dca015c0090f0e19dc44d88df113a154c41284310b22092c0b6889702ea05bc1f7881f0aba083441c88710056064c04d850100021e141d48801024222b40a3830480572f9443b889b02ea05dc4c788df002a092c1f78611037a029c5ca867b161605b4564889d104a2a5c379818512721a640728677103e20e42ae8ca702de154c21888690b2202f45d480090f0e138c1ed8c2318e6225c643802b00020ae41b9884b007a171c33e81990f2e06c450982410db604940e788b508b224dc35c81cd114e0884395853f04360414251846511620262015c89b11be22744128677103e20e40b78553086221a42c880bd04960fbc30883db037a0054004803f0fbe1d242a08121005500fe44d887711be2274218886909c6005412583ef0c2206f4053862f08461de4412887102de154c2c880bd05b200243c3867702da225c0bb892f02e620944388677103e08343c384310aa6212c04b878507520e4409082fd115a0c14105845b11e200fc42a41738cfa1e5c04a80fb060a096c284830902460e420a6c89b01c61f6c36c835b00061164138846906da046425487f108f1045e43b816f017a0b640b6889702ee05d446f8135040210d40a688af0a020dcc04b8385007a069c11381170199051e22d80fb04ee2152092c6d9083a17cc21385ba82471164294885481f70c2c21c866f02ce1e1205ec0e312d9029e0ba8177131e00243c38677113a154c41284310b22138c1ed816f07de08bc3458683125e13343ef8873036e150403881210056135440a88d08057002422684eb0f0e10c42a9816d112e05dc46f83ef103e157410683a908f20dcc4258363100203ec25581a7064a119200ac75310ee237c0ba8177113600b4015831d113a20941898a970d520c2c18c884b04960b341dd8261194e029c00a88990cda154c639817b17ca05b444b816f190e00240a280bd0ae6226c0bd8be502da225c2ce8ac915be104c5858b9306f2226446f817502ee00b426b8ba90cba03944128a970de6061449c83e30d1a329c053866d059a154c0b781b70272186c31b856d17f2117c20e89ff0ed6103409181250e9600ea05ec0bd113a213c43b81770d520c2c18c884b063a209418980090f0e226443880a70cda0b342a9824b02da225c0b788630aba21cc3aa874b028e2264412816d112e237c0b7825b02e620940b780e3030e085c106825b0a821c640908277070e19fc026885482e719f43cb81090e9a11842f84147828e12744038047092e16d433382170b160ad438c414791320c142d3861b0d3a0d5205ec4e310d21644038861b0cfa1e5c05e4145961605b456486f3030a24e41f188970b3a05e44ff8a85071615bc0dd8141959205b456f841316162e4c1bc889909ae2ea432e80e50d1a237c2b8884d126e229c49382df0b1a2fb42c986570c320b9a092c57d12be1eba091c89b049605ec5f28ac902da2b7c46f816f1616038c3038a8506b60cb42b7826f114e0aac16f890317da249c600858d0172164c33c86150d36037c08dc44b18fa068c6458085194215fa084c49911b900ae46f817502ee226c01687530055034622284a680b705dc1b9884b0616149c018c55310ee05b444b88df02de002424e82250fb616ec33e879703e62452016c20910b100ae44d889d0862029c00a82cd00b600ac40c8009113a1e943d387df113219b40b6889702de054c293849d008e125c069402b805621dc053805b0b8e226c12588df07de18441ed889d086206f400a8899104a154c1b7859103ae00b40f38785038e0d8c1618771048d00b644d824b11be0fbc308889d0aa6005444c836f03ae20942188591045e016c1ed82cd014e05b444b816f00120dcc0688573036e1f7c24e8807008e125c13882af0fc209e43f68771005a00c40ad83dd030e12b2083c8211141034e0048787113a2264438887711be19b4412855302da225c0b781091132227407181070f1a085c23082b30e3215a43ad80d2821319f43cb87af03e6163c084873c81a7230435d40d190ee0dcc185889b11be22742a988250862164443480151132092c1f78611045e029c336816d112e05bc00480710cfa) (ReplayFast.packedGroup 6 0x15d434682db0d2e112c0d180850afe327c33c88c70ed6195c5fc8bed094613242c6892701e6230401f405b8d320f8c0728a970d1a24dc16d88a70d2e0b7c02d408b82da05bc00481210232022c1dc88610d61021e44d824b08de0ab415782a9003e0c2c0b783050a8204841a6815502ba1b7c07c81c100e71db400c86b080d32a142b7405b88962fb432a81a280932a141ae403f88ca0cba011c02b103219dc015889b113a10c4412855302da225c0b7800900461edc02480230cee002444d88df113a00ac3d287a70fbe10c412583ef0c22154c0bb817502de263c01f8825017a203c475403f80b600fc40788ea80b700243c3867711be22743d287a70fbe10c42a9824b02da225c0b783ef0a4e082c22d80fb06ae076c2ec80410b76049413e89788093226422f81530a4e01241d3845d1006059c20e87ac809300240b68897113a19dc44c81530a4e12743db882508be1e1c3d287a70fbe10c42a9817702ea05bc1f7804906b611f411281670f9e1e14280884b01a500fe004816d112e12740b887870862154c44d817502de0fbc02d8253044a0f842dd890b0bea176c2ec891508b200fc04d8501012a21543c286010ffa0e6a01fc2d90862154c12583ef007e079c034878480b700240b68897093a226c16c817502de0fbc023849700b614043c2875f1061016e004816d112e127421885531136092c0b783ef007e079c3c281cb06da021a024c5bb06be17642b2880f0abd008e00487870cee226c43b88df113a00ac3d287a70fbe092c1f7861107b610c400a88250aa631cc0b6889702ea05bc643850b03ae025c024889b113a10c42a988250a1600243c38677005605dc0ba898f00460b5c2b4880f0d75008e004816d112e05bc44d889d086200ac2a988250a16025c0ba8177131e0b6400a809900e612740b881d719321e1c33b87a50f4e1f7c31786310c6a108c20384510ef2008c04d818b031a016c1298225054e16ec48a8459072a1ae202dc1710f0e19dc3d287a70fbe20942a984eb02f2125c438880f07220bc435a805508b212b41d986730611008e0b88b950cf621dc44d817502ee263c004878711be227401587a50f4e1f7c2188015184631cc125817b17ca2b240b6889702de321c58580a704a6089402d803117f2242c398837f13fe2a1454b832d0de6008a053c7870cee029c4848179092e0c8c438880f06120e4422c86cf0d69012644c81530c42149c06483a703d211740dc804904a6089438a8003022a08d439b850100b5032644c88710f0e19dc412855302da225c0b780c9044a16ec38a8565088a1e5407785ae819305b444b849d113218840eb87870cee1e943d387df1136092c0bd8be50b3a2b240b78b0b12121f3c0bc8047092e1a1440d880f13fe09c4653879507160abc1558a970e7a027c0808323030a029c49c809b07c6284c0644049874e00240b68897093a226c125816f0f9e011c05382710316063423483970092033e0ad84ac819305ac0a040a9950a0cb2011c56f004501ce3c38677113a1e943d387df104a154c293820b02ca116c1ab804100e60b5c2b486b880e718bc20e86350b76114c1ad8073019209f442a40998f0e19dc3d287a70fbe1a1c0a9892f0a4e203c11287950e29025e0eb80090f0e19dc44e88250aa6226c125816d112e05dc0ba816f01c606240c387db0f1a067c10b835b083a0b5c31085691132263c16c86b90d7609c402a804b041a25da043c0a7092e0be43c180870fc100ae43b889b11be227421884e303ae154c412859110d206f412583ef0c2205b444b816f001219dc3c3809900121e1c33b88771136237c44e843109c6075c2a988250b2221a412583ef0c2205b444b817702ea05bc4c782d9029a00ac16080cf066215cc0db879701521274112803107c216ec28085f50bb624543c2845903e61ff404b40cf9136237c44e843109c600ac160800907de05bc0b688970496154c43488250b2219dc3c381750c22033c0c9809b0a0208043c2881f0aba2004106883910e20ea409088ad028e0c1411283e10b7611940918914819f00241f7816f02da225c44d824b113a154c218859103ae1e1c0ba8177131e0b640a680cf099a12743788225007e16ec48581e70f0a176403440cf858200241f7816f02da225c44d824b11be22742a984310b22075c3c3817502ee263c16c814d0c220f6c0de80cf02ea05dc4c780090f0e10c42a9816f0d06054c182854102420344106839d0a7503460b6889702de0fbc1d4834706e607ac01e86b908b20492067c62f022e108c40f86f5041a1d4412784a30e3a00fc1d48121115a1e4c07d825281332264438822f01320cc42b981b70fbe127406780090f0e22742a984310b22226c125816d112e05bc1f780e3119e061c4c487070062116438f87cf10aa12b4029814c819f1e5c04a81ad0bfa180433e88af0f0a1ff440088ab019e1d6c11284a70afa0f8204cc89d0aa62264117887100121e1c33b843109c6075c412859110d2226c1ed816d112e05d40b783ef00e2054c0688193013614040f387850ffa200406780f70aa605b444b816f07de1504090829f013103de182849d044a16ec48a86e508b2025a068c0090cee22640a988710f0e226c1ed8431104a154c125816d112e05bc07b8121023222b43ef8305014e08941f085bb0bde176c48a88730e8e)) (q (ReplayFast.packedGroup 6 0x5d446f816f190e002464c851103ae007c23782b1055e1bac49b88a709a2039400e898f11322e4c30d8343036e1f7c346849d05b61a5c22581a3010a15fc64f8679118e1dac5fc8253127e00fe023885a803b1644429884f193231cc5d4899b0d1a0b6c34b844b034602142bf8c9f0cf2231c3b5865717f22fb4251887304a60b7c16c866706b6201c09c8b95173a2ec44988bbd177e007429886d5056e12ea015c875005500160b6889702ea237c0b783ef001200fc00285bd10ae1ecc020831d0f4a1e8c3d3852704160c2c0b3842900d1010643b816d112e001435f89ff02de215c3d985530f6200242de803f104a2b24024809f030a167456f8413161624e4208817702ea237c1f78c8700820c4c1e0831904861aa463981df10d2329c4708501109622645ca830b007a02f417f87970bd610641828a9714262ea412d872710722394499880d114e21c41cf816b12aa2e7408986930d9a18a45fc88bd0b1a10343098bef180202e433c869b0096325c404833700cd012e1e188a2808305bc0b68897000a215c3d980090b7a00fc412855307de01041d381e908ba1bdc0b381df041501060b7816d112e001442b87b3001216f441283ef0cee016c43b8553007e00140b68897001216f442b804102da225c41280e304ad01063c3867702de1ecc41283ef03be010440287fd1002059c22c820b0a82048402581eb068e135402b404182ee05d446f816f07de1e142808373109622bc185814b060a1a7c2a088e10242010202dc89907aa189c0a9854f04b612a406c805a80d31e14337405b83d619aa02bc20d11c1012e412855304061ae441c82210a7e086c23285948083083423c4005800a0c743d18022800b21d44128023062621dc46f800502ea05dc18c85eb113219b443988710d52014401f88e105fe212c28083bb002a308c44d824b0aa605b444b816f00121e1c35786a5108e010444c8871104a154c0b78187033e01c4256884f0f7a0a543ad85ec808319f43cb804103ae0b843de801f08de240c13a82af0ae22f9443b816d1592012404f8185112e167456f8413161624e42088b9308320394653889b11be31cc0bd8c870d4a2a5c423893713fe229c1a18b9d0d1a0b6c34b844b034602142bf8c9f0cf2231c32b8bed011a01a449340418d4a1abc3c38899060217b4287862d0e921d6c02080cd0a5a2152002c87702ee008c18c884b02ea14042e3803f104a0c4c47082ff041a329c44d88df18e61aa41dd80151846092c0bd8be50aa605b45648049013e061444b859d15be104c58589390822321c00486990f0e20e4072887101162094011831310e2238441c80090f0e19dc01f82ff041a21dc0bb8319109605d428086a907760054611889b0496154c0b6889711be05bc16c803d04c201cc412855302de038c0c3887d033e085c02d8057000a0ba4168830700961ae202bc89b05b2030c20e81d3065e0c1c1ad84e700ae0172039c79700e6075c17087bd08de040c09282b106b6073c0e684590b76176c460839b0a7e180c3a4885480e7226c43b88df18e605ec5f28b0b02da2b24024809f030a24e444b859d15be104c208869901ca0c4c54b81770632212c3cb8a130e4e229c4cd868d05b600240ba85010cfa092c1dd82d904c21aa401e87871752238417f820d0616329c2a9816f190e0c043078073192e1a5c22581a3010a15fc64f8679118e1dac32b8bf917da128c35580cb06b601e415f854102420d34141808708de023c10c81d503b611c443f408f9426226c639824b02f62f946438b0b192e1a5c22581a3010a15fc64f8679118e1dac32b8bf917da0afc26485410b1a04841a681e10506240c2378927043205ac43f852113fd022e1f1868d05b6022c1898ca707762f9446f80e3030e031c542821713fe0cb445382df17da195c46386790d36112c0d180850afe0b9464f408b915e19f43cb81b114261c9c45382df17da195c46386790d36112c0d180850afe327c64b853911620da416e826100e60064088408794262e545ce86cd0d4605ac25889fe80e70ce43f0883b021201143c8805f02a9016e08c815f02ad00fe43a803f10ae05b444b80090b7a20942a9817702ea237c0b783ef00b60c743d287a70a4e082c3ef830b085219bc3c2820f0a1610740eb85bb0df61c24185867702a62264047890880b72094144403f90ea226c12588250aa621dc0b6889702ee05d446f800900460c7418983bb06321aa428888e10a02212c0eb820d08de00fc0f485eb00a2226430d862100b6237c0ce81870252033a02dc8af0cfa06c4043849d01160d340aa889b049611bc15682af0552007c0ae86df01f2209c039403f9136092c01183bb10ee237c18e851103ae007c23782af0dd60c4c6538015184631cc0bd8be5193205b45648049013e061444b859d15be104c58589390822321c02d8be510ee05b4564802306260c7444d88df113a209454b86f3030a225c2ce8adf08262c2c49c84110d3203944708833107200243c386771752092c1dd851103ae007c23782af0dd6154c2c88853109e32640bb86a906160c6442581750a02329c00a8c2318e605ec0b78c8705b2199c1ad803f06b6075c412855302da225c0b780e3030e21f40cf80c50c0e085c34483b30baa0adc20e844f05920eb435c83e700961ac201fc7970cfa284c36d8937114e) (q (ReplayFast.packedGroup 6 0x16b4027801b074e07a41a68c97080a226c00283ef04960f3444b8023184621dc0248ac9013e061420d8b0b1272104400e889d06360c6428085bf0a661f6c2ce8adf150a066c07183d707b6209418e85530b221b1c639817b17ca321c09b88db0266212c09f887d10ce04a432d8a97097a2a9c27387770482284c4ff82450b0a13445cf80e511da053c346893105b62fb434b8657005600c2027c8850bfe06bc0a18a13152e2a9c06d88fb15a6249c4a0858d09a22e7c07288ed0d1a0b6c34b8131193e19e4463876b0cae2fe45f687830946035c1d8822f1729012e03683ec807f0d6c01f404183620bca01fc041113500c639d8130800716fc07180bd0db20cc400188850bfe11a40d787f5054203c2011c877003a0c6c18c8501000a22742a9831d1136092c01680e1061a226411781b70275006e00e889d0aa621dc18d83190a020c7444d824b000a0fbc2028533079a16fc27183db07ae038c0cd81d70036221414581b1112e14341ad80230a720102011c89b02f62f9443b8049000a0fbc2028ac9013e007418d83190a02006c145818508362c2c49c84110d32039444e8825063a2a5c44281af14261c9c569894113361a346398009049614cc2df80e30aa6225c28686c70b22138c01185ad150a23ec01f840d190e012c44d817b17ca21dc024800507de1014564809f003a0c6c18c850100360a2c0c2841b161624e4208869901ca2274412831d152e22140d78a130e4e2b4c4a0899b0d1a16fc54288fb0012154c12585330d8e16442718023112e16b4071850d0b3a0f341ed83d7033606c41208adf035a1e1c5d48c73190e08e43aa82af08ee213442f8927045e16345ca8b9f0a5e184c5f686190cae02e4206803080971a5c611886d0261010605d82dd04e100fe44b859d10ee06bc50981ad150a227441285530b221b1c3c38ba917ca2c2c3b5865717f22fb425180ed00fa081c04e40318cf21a3c64f8130803721dc00e831b0632140400284050b7e2a14024889b07de2b2404f80e3113a0c4c412831d0aa6092c29985910d8e2a5c5d48c7302f62f946438b0b026e236c09988ef1096067c43382170cb6083403d806d097a01bc15a877710de284c2868adf030a1c9c24289390f962b4c4ff869912821a4c072899b0b1a1a345cf852f17da195c206802b0cf21a6c0988c9f1942325c2d486cb19160ce4302801b18fa054430c80df00ba2e4c24a402b913605ec00288c70172308c6008239050e2fe2011c0e30cee1e1c05e877b0db20a0419885731026116410188850abe0ae40d681af0fbe087a00ec875000a226c12583ef080a0f1a00ac45b06ad001644e816d112e00240028577002a0c743d185270b7a008a00ac005104a154c0b68897001200542de8857036e077a00cc4cd0386094c49f804709fd005644d817502ee00644c7889900560c6428083c3002a0eec12580050ae60cc40b6889702de00243c3803117ca21dc0b68ac90092027c0c288970b3a2b7c2098b0b1272104444d817502ee00644c78b930832039446f88990cda00ac354805103d20e9c00e800506620c6428085c7078600546118313194e31cc0bd85730aee209464380090f7a117c25b89ff007e21dc0b68ac90092027c0c288970b3a2b7c2098b0b127210440ba8177131e2e4c20c80e511321aa40288c230626329c63983bb0786092c0bd88df001206740c38a850252259c256832d02b60ce44538c9706861a3416d86970896068c042857f193e19e4463876b17f2094c09c88070e5224fc1ad84fe807f1e5c33e8199142606c439388a706861a3416d804106d20ce41b188f105ba013c371805f019900c6271886903ae186c0db87df093a00c401f89088083237c6438c97069a1a5c090844b0392068c5fc86708033007401583c3002a308c43b8175063214041898ca718e60eec44d824b02f62f940028a970ae60cc40b68ac90092027c0c288970b3a2b7c2098b0b1272104464380090d321e1c072801917ca21dc585816d1592012404f81851272225c2ce8adf0826104434c80e5003a00ac1e18015184605d418c85010626329c63981770d520eec44d824b02f6001454b83310aa6237c0b78c8705b200f4130801f126e229c4cd868d05b6012c43b8b0b02da2b24024809f030a24e454b8937114e266c01e82d900121e1c33b8ba9049605ec2b985770662154c44b859d15be237c0b7876b0cae2fe45f684a3099216344938041036e0afc1f2885d0f7a0d6c3ed85bb12161e5c33e80d48097231c33c869b0896068c042857f193e325c2b8811106720cd41b585d9008a016437181870dbe10cc31185f30c0d006644c83e30d1a0b6c00c81d705c21ef430d846f036e1f7c15780310289006633b8175063214041898ca718e605dc35483c30662209446f8c8708be12dc4ff80190626329c63983c311be321c0c38a85065a229c16f8bed0cae231c33c869b0896068c042857f193e325c3658339009500663cb8a130e4e229c16f8bed0cae231c33c869b0896068c042857f193e325c41086cb06720cd41b583110032011437186df0c45012e19a8058808307dc4ff899e803f226c12582d904c225d44b98994803b00ac1e1801518460c4c6538c730776226c125817b17ca001454b85730aee20942a9887702da2b24024809f030a225c2ce8adf08262c2c49c841102ee) (ReplayFast.packedGroup 6 0xc7c1bd83210a0203d401e813d03ae0034116864f105a16e418086d10daa1b5c0f18562801700ac0b7867700121e1c001889710e6227441b8871091e002c0bb80a30d51002e005884908b207b40118463093a1e3436786d3002215aa005c0030012225c41b87870cee21cc44e882500560c74438848f02de226c002889905b200fc12580190002190c1b986bb0c9e002c0018837113a00ac18e803f035a0cf2005c5c30d7a144428182d70015006644e882507fe15dc2a9883701d2008c071832f06b611f435e86668023213c0f1400b8612166c495400590ee000c44e8677080a20dc015831d007e00243c38897104a1fa4109841d008e2f9426b8ba910ee012444b859d15be002c58584050032225c001889d104a00ac18e87e90cee00243c38213083a21dc41b803f008e226c16c8003106e2274015831d007e19dc4128553049600240bb83bb000a0df4190813d014600f4006864f008a1a0c13985b90faa0072002c02b02ee001405186a8800b226c0bd8be510ee0124564809f030a225c2ce8adf00162c2c49c84110d32039401583bb003e0c7444e8825152e24dc453899b0d1a31cc0048003049619dc3c3821305b205bc0028c2305b6329c3f4841d10e220dc01f887309b22ea40188bf90ed6231c347844b034602142bf8c9f0ca231f400888bf142630045f684c90b1a249c54288fa80332e4c1bc865d01ca00ac44d817b1592027c0c2893907c61a34189802b077605bc44e88710cee00243c380030426101441b831d007e209463980e71136092c65383ff0aee0064166889d104a0ffc2bb8753000a198448b40199846012c5fc84a30272094c323872105620062025c16f10e6136444d817b17ca21dc3b5840d118e1a3c22581a3010a15fc64f865118fa004445f8a1318021c9c5f688a705bd011e44281ad035e0c4c01bc89d10e2225c43988250aa620dc07383ff0aee00b40a4897f01d100b63c3889d0c86186c2d3802d0b7100c60b788970946030433e856a800b227441283ff0aee154c41b87530eaa001433086bd01d2011c333402d8ea2012a015c875113600ac0b6840511ad00ae43a8405113623d444e88250aa6000c3ce889b0012225c01b887301ce092c0b7817502ee0fbc124802d07962264350822f06de19b443885df0fbe075c3f287e700ae00fc01580a30ba6208c0db849d00621af4222804f0ad60d4c2fe81e3044a1b0c3be87568063176423e835280572264438866d104a225c43980310d7a11140f6804f093a225c015856a809f013c44c4057913221c43368825112e20d43e887d30f261af422281ed093a1734027c5d506a21b0c2d74047893a011a01fc13511dd00de2028003106e225c44d824b10ee00243c38677113a1e742a980571132084c02c81930136028c01b889b112e2274412879d1132154c125816f06e600041f783cb0d4216442e787e50fce00fa01bc3cf078e013c11783f9035a052401b4059912e000c44e88250f3a015c44c87e90cee00243c38213083a154c43b8059112e000c44e88250f3a015c44c87e90cee00243c38213083a154c44d824b02de0fbc1e586a1045e1c4c3c68031026a008a02cc3cf0b7e0d9411781490f19015e00180091136015c47a80a30136064c44e88250aa61e7444d8897049605bc1b9800107de0f2c35085910fca1fac3f3803e80af226c47a889d104a154c001879d1136092c0b783ef07961a842c8824b10ee0f2c35085530cee00243c38003106e225c073887110e6123c2dd878d0a8a109c01e866f00021f7c01181350cfa1e5c2e1892c809f043c09a888480971f9c3f28109125900fe33b8787106e039c4388873091e16ec2a48465007e11f413e8900807f14fc2af4031912e17642e1802b8f1a19f2011c8250f3a20dc44b83ff11de06dc33e897e803b05bc44d82d9113a225c12580090bb2170c3c9867d01c60cbc1ad887b0cce0dcc3ec864f0279001633b87550ea6198424b87f9036e09a2001c875000a0fbc43b8405021a000c0d480bf110a04cc42584290cde01ec18e802280070014202810d003a000c1f788770012225c015831d085e0f1c2e886e904be212c44281ad035e22744058819101e0c742de893510e621c41f785530f4e1e9429380750fbe0c2c21486390f0e242422d812d04620d5c20786b503d615a418482b709521c144028709076a24342e285810aa100ae44b889d104a000c42b855310ee1014002810d0046097c4258885035e06b412c86ed001216f449a887310e200743c381df051221a427181b700560c3c3ef8075060a242420e845b0eb21c2429b82310bde22ca015c5010322095a011c003001216f40028405021a0fbc43b8533001e138c280889d0c3a16fc41281b701c6095a00ec003000a0fbc125840510ee227442b810d001e262c28084e30b7e1c2c34a801c800721d4001401d8096225a00dc3fb07b60f32001c877003a0c6c18c850111360014202804b10ee0fbc00d83a7080a010400e831d000a226c125853309c6075c18d83190a0216fc0cd83cd07ae0f6c44e88250aa6164444b80030fb60d8c01f40038036101444d800507de092c1e688970046308c43b80491592027c0c2841b161624e4208859d15be007418d83190a0216fc542889d104a0c742a985330b221b1c0f483a718e605ec5f28c870012325c1a681190006)))) (q (q (ReplayFast.packedGroup 6 0x10140394079950a02d203bc88d11361afc4484075952e2fe443b8c01161602e400f841f0c2a037c175869b18e6046a004c8750011016618983ef04960804337400980122272021c5271122154c44685f30156209401d8893035e0e9c425895d08ce0e1c22481210b1211ac2d1859b12ad004e056850c801301fc03c8073112621dc03b8013184621dc5858895112627f41c58a97015201fc03c8073007622342ce8891150a17cc2b7805902de05b40bb8175130e229c2a387cb09a22f940728043001204d421a807503ca014c1b98881089220743484075862607dc3c0816f0cee10c40434009911a22540388013007601cc03c807f10ee308c2ce8a9713fa2a142b7805911260e2c0548987114e22442f9816f0a8e2f94585816d0f961344072804303ee149c034817502ee154c4128677035e00240f2805308ea0dcc42580ab095a01d446286ef0c6e11242c485a312d100264468895112217cc039805902de151c5f2889313fa0e2c54b80a90b3a261c43b88a713362ea46538071002600ec03c807f18462a142b78b0b02da1f2c26880e5008607dc2938adf159201a40bb8677035e092c004813310961aa4000843110bd0026010800910be01d4350804d071101de44b807712f605b40228319015e115a043c0710a4e22442f980690aa620943e488690b22217c18488670c82205c10140098a4e19dc0e286ef0c6e04e43918b950bf6249c5f6858d0c260022010c88d0a8e00ec010880d06b6222203ac527104a0c140db848d103e04842b3404382da2b7c564817502ee2c2c44981af190e0fbc125817b07be31cc0308087194e0c4c1ce81350402254421a894300ea06f41b980ab07b60e14026804303320a8c07e896080c3092c1f7817502ee224c0d781e5074e014c17a81e908ea212c46984ad00c208da043cbf917ca2ea44cd8025119a23cc2644059911a225443b889300fe01e403980179122154c41285f3035e0fbc125810d001e262c05680ab121621a42c88089031d004e43b8893035e01fc03c80730166023401d807300f201fc4498013035e225444687730cee21dc0fb889100e2149c4128553011605bc03480170266013405884ad08921a442c48573010d005e0bb83730d52005a009c0b304a20fbc17786ff001e08140ff883f11160dcc02c82670025023644b8077094a05b40998044811722442a9877304a202b448c850d0d8e1644044c13712b5021e2d1859b03e901fe202807280fb226c42b86e709f501e6446889b00f2224435f889c80f3225c039816d07ee224a038c8910be601c203ac893073a01d4048804d062d01d64498119012611e200acba9002901ce43a889e80e315dc21d406f911a122c2a9886909de247a036c55910ca1fac41b879d0f8101a6242884480cf0aec45f405589320152012c89b00be00f45f28bed0096107c5fc8c0102f61fcc63980251139006644982a9055a056c00c405f97f205ec3b54041911a223c41e8036801300fc4638c870c320104175817b18e6002202ec57f00961cea02dc4c10f7e0e8a02cc24d011100c6018888e80af06a40c04055890a145c3924047816e17fa01dc88d112a22643b48891088e17cc023803b1139013e564879880972fe40bd8370809317e42f1403b9132224422385f306ce00ec0db4047911a11fc25740458d522472020c6190ce900fe0bd8656807b05ec346403793fa284c34940318a3213b2016c897023e06a41f8888680572234260860b1155009e4fe88cb1119009663e8417003a00242258c8703461364435402389922fb200fcba9004a0fa200ec68f0d3613646434019834e130a001c00310ea227a00ac947004d00460d7811c801b21d444f400380062242004c68d117e0b6c63e869b191632844204005994e228a001c677080a21dc00281a902da221409980bf085204dc13d83f5000621d441b853c800b000c44b8005001221dc44e879d0aa6215c41281df05121f943f385bd03da13d408584890d2a004409a84010f2e12643fc81b701ce1f7c3c3800d08b607bc42a88710a46078a008c897093216f40db80e7099621cc3f387e5104621c43e887d304ee172c381873903c5003607387f90fbe0052002c877000a05b413d81a9000605b4087889c800b21d4002400b87560102002c005062600aa002c877000a000c41b802b063a227401f8405001622140d781ad0012003444c83330022028435440118012000c015831d113621dc0028837113a00fc202800b110a06b40d7800d11320ccc4128553113a0c7412580ad0d52164425e87dd0fae01fc241400b80560c4c00280110006227444d8005106e00ac18e83bb02ee00fc00480191136000c41b802b063a00fc0bb83bb035a002a00cc00d035e002a008c175113605dc4c78898801b227441287e907fe15dc41b88710aa61e1c44b887301ce00dc016841d01d21f7c24e81f280170e24028833c800b00ac1898877000620dc44e802b063a00fc33b8405001622140d680090f0e225c439882507fe21c42bb848f001a000c41b889d00560c7401f840500160014004889b049604ac02a8011014602843544011913221dc44281b111360b6444e8553112e06442df819d015a140c473850d02b60872006c0e9122e25fa005c0051132000c44e86770012225c43988250aa620dc015831d113605d40bb800b06fa) (ReplayFast.packedGroup 6 0x2274039840500e6001444b816d112606a408f83f102fe21d444a888d002621dc007401390ee00240028ae1152e2234447883d00e6224c44a88750ca6226c56480371616225c4bd8c7306320c6c5f28c2313fa0e2c50988f90af2106c2f380270056005400f8ba902da06a40be811f07e205fc01684c1190e2244542818313360ef4492808b05b6004c25f825504760a4c0d983ed109600bc5ca84ad120e029400e853503b2088c03340139122209444a888d00e201cc002889310ea002444786531136225c4bd831906360fc40b6898b0cee047c0d4817f098200ec00d83c911fe0f5c00984e300c600cc0eb8039109600bc0148197070e03fc1068399074a068440f88a9034a15cc169839313060ddc114400f82da003c1328263058a0fb2007c03f1136215c0b683f1078e003c18e8319003100fe0b683f112f6262c128831b063223fc00cc0b70025005603980050605004e3b9872f1122155c412855310d211042f2400b91f22632002c875000a00ec034801500e60c4c4498891111a002444784c103f60fbc0f480131136092c03b88f5113a1a841ed816f112a209448587c90d5a17cc23f8059026a23f4005830b00a20e142938787003221a4150850700fe1552009c891111a1afc44e4005913a27f41c5888d0012223c41e8a1311f215e45428045000a1e0c2608891094601d4034803b002a08f420d8073190e209444a859d03ee17cc43b8553161624e4208804f1846194c5f2801302de05b4453802515922b7c26880410b1a015c47b80810112248c01f88c70116107c34b804b0346021402e867918e5004e027888d112a0014448800900ea01a40098072811705ec1f5408980e2160c5ca81c1027102064478c9719321e8441088030a0e01fe0f883f2802701c40fb85270aa617cc412888f0f06130425183ef04960f3447f80870026217c43485910dde1d9426f84e507e613dc0f88308809f224c01d801500e601d403481e50c7207e2002c88d00e601a403a824b113a00ec00a8891112a17cc2a98087159227f41c58009111e20f450988f90af221dc585846d009e24e435f8be50b3a31cc03f817b17f2079411e8c87112601e431c88d9150a07e4268800500e60fbc449800b152e2b240f4824b111a0024447883d142627f42c6840b00822a9c554816915be058c0b68081054a006c25c40059846256402b82db11ee017c3c388c700620012043c895090a00940b78012800b19e4410800480ff002444784c1111901d644e888d11221afc44d40058d360012033c05711ee1dac463841f124a248c60088bf05d61a6c0258067034501a6202807280cf02140da8068802b01d40338073002a0c4c01d88f512fa01640b786a10616223444e87c9112a00244478787098200c444886ad0be6242c2aa847f0c2d01de125895080eb01cc200801480cf226c44688910d7e227200ecc010c9a231c33c801d0096068c042805d00d215c4033879a8023224c097801080d3328412e405d993e097202bcb9f0f71012e653844a8093255434040478cbe1a02022c34b09f100f617d87ba8073011444f402b91f20eba012c0691129008602b88968037006c44f401590ea005200fc4110d31005644e888d0012223c2608787006227f41c58a13107a23e42bc8a970f9a13e46538ba9083601cc03b802502de237c0b6879f112a2b2456f84110d32167457480370b0e251c00a803903ee011c5f2899b007a21dc585858d09922fb401f889100e2149c44688950be601a42a988250012223c4398787003e2a9c55487a90e461694363884f10a622e428d875d0a7e1cb200fc88d0012223c2608787006221cc02488771616011c5f2889503ee16745648677194e2ea441e8a1300e6321c4fe824b02f631cc20686970896068c042857f193e19e405c8619003e2a1c0b288250be6154c29380690042184c5ca88710272220c4c485730a3a213c2ae802a8093225444788bb10421f1c02a80690bfa17e425a4047912a1b8442b88e908861c5c02a882a807327f40048a13111a223c41e88f90f9a2ba444a859d159200dc2c38ba9190e2fe443b817b0d022c2c639858d173e1324314840d007216a444886970d7e112c5f281a317da01740424039881a2ea44fe800914262234447883d11f22a5c3e68ae9112a167456480370b0e21dc585858d099205ec5fc84c10f0e00c46438039112a1674564888d0012223c2608787006220f45098c8713fa1d8c35f88e9150e181428a86790d36112c0d180850afe327c45d88210f8e1b7402a85fd0c02012201ccbe517da012c03a8679150e1a6c2f9844b00d2041a012c07700e6092c004888d111e01cc44a8025007222440fb80710a4e154c2f9882510e613043c38031112602b400988710d8e1644242886710be0c2419880010dde1fec3ff84f70a3613941f789130eca003c0234039880a01ca012c8950b3a01dc004888f111a27f41c58a13107a23e42bc87cd09f2224c653807310ee0fbc125817b161624e403f810d131602b40078ac9010e2f944488a85104a242c2f9855310d202d4242859110ce236439183311336017c4fe838b0012284c446888f107a23e42bc8a9702d61f3427c889310ee2c2c49c8be5007223644cd8bf90836104434c80e50d022ea40398c87081613245f6802500ea308c4a48ade810f223435f889080ff)) (q (ReplayFast.packedGroup 5 0x121423f86bd036e03ac0f886b6801306bc44f8005111a005c0b781770a921a842188389009a0cf2003c89d10f2223444885f310e2003c4478553104a002443a80050f3a039c00688730026092c003800b000a0034125888d0f3a07dc265888f0a0a01b41f28087061100260048875113d002643c80090026223c002800f10e622743ce887511222094438800b849622440038893113a154c44685f30982001401d81e507de021c35e85910d42213c47f8431111601440fe8133067a140c0c58035089216240058294800f22742a9888d0be6130400281cf03aa110428c8083087a1d74316835b0cce1f943f3812703c6182424d8006801327f41c58a13111a223c41e88f90af2106c5428045161624e400f80050cee1e1c0078873106e227444885f310e2123c54b8553104a21d43ce8019098200c45d4801304961674564808700f21af446c8591128e213c00487a90b3e1c8c31f8560801714743ae84f280132234447883d142627f45858245000a22743ce84d918e6308c260800f0f0e00c433b88371752004c0bd8bf91592102c492800b008e017c16d88c70d1e012c00a808500ba1c0445f8c0100122f9442b894d00361be437e812d00aa1b0406e4019911a223c260800f0f0e00c4009824b111a22440b280050be6004c01d82cb0cee1304007889d0f3a20942a9874b0ea61b740bc86bd00321fe433380ad0c6e0d6c0b785990611006e002888d0916058442b8997122e152a00cc89d0aa622342f980050b221c3435e844109e5003e0078875113d003e44988971122006400981a902da21d443c800f11ad006644685f31126225c0098005106e21d433b889f02da092c1fa887910e221cc29984370a7a21a444e81371242154c0d585910fd6137400c84410612121429b88b70bc21c3a00cc00510e2223443984dd0cee20dc2f984f3087a1d14242847f0d7a21240db401590f2068a009c891113621c444685f3000a22743ce8857104a154c03e859100261314263883701d1004e44e8005111a226c3b18873090d003e3ba841480132ea4011400580e60024189800500d5002e4b889530079002644e8009111e01cc00280131126225443b83030f0e27f41c5888d107a284c47c85790836179c54b80270056007c44b816d035201ec010802d161621d42608ae10016047c1f88c87001e1014032810d063a1aa41f6884b061600bc0cb838702b2038c19a80a51592325c29a8037078a00545d4894709821e1c202806518e6308c33b8bf9049605ec299804905b61a5c02581a3010a017433c88c700be266c4b88be50f5625344c08b94802b226c42b806f1121003e201800e8027) (q (ReplayFast.packedGroup 4 0x224a000c00110ea227a000c001112a224c200889d112204d400588250012001c0d7888d0be600340b7816d112e009443a80050d4201da002c005113a1e7444a8553111a17cc0078000801722440068007000205b444b8401001621d43508076801300340b688971122001c0008401111a223c2608787006222740008825001221d43508076801f002438680170a85002e44a889d0aa622342f98005104a1e7400486770016085a006c0010802001c125887506510026002889d0f3a22542a9888d121621a42c884850d65001e4488895113a154c002888d0be6000444981350802226c3b1848b0a8e215c0b7853700b622dc10a828503b9000644a8877113a001441b888d001e00540fb80051122039c265879d000e004c41188ef10f20014448888d03ee01c43fc80010be621d444981af001a00240298011067e0cf4055829b0bd205dc0128042801322340fb80051122039c265807104a61fe40df8553104a17cc43a889309d207c420e8008802f224407581f1088211ca00ac01510ea227a00ac89d0026003c446889310ea00ec003801510f2018400b4015802a00143ce889c802b00144488879002621d433b8837000e003c44e882311de002c44981af000a223400b843102ee0d6419e400b913a154c4128005106e22342f9890b0b22) (ReplayFast.packedGroup 0 0x44a80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000040000000000000000090008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000040000000000000000090008000000810100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000040000000000000000090008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 100, 103, 174, 207, 219, 235, 251] 0x800080008008000000040000000000000000090008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

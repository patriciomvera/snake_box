import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3)) (.fork (leaf 0x2023045e8a1) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c4578ad) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xb6565234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11318f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d452895) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb255d2b8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c457831) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x85)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xba56d236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x17a2e45a895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec39833) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc758e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346588d)) (.fork (leaf 0x10a16f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x19222424809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x2022043c841) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17626c4581b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1822844f89d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb8569236)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1161bd) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1111f7)) (.fork (leaf 0x1822c4568a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x1422644a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11518d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c48821) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x6604c)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61ec39863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a25449815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1de3ac738e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x10d1cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1da2c45682d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11b806)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10e1bd) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x10e195) (leaf 0x106605262))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb355f2bc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc48831) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1141bf) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a899)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x87)) (.fork (leaf 0x1141b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11018f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1111a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb155b2b4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434831) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc54831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x10d197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f460881)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb956b236)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110a1f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3b47586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xb5563234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1101ef)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x2023045f8a1) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5702e)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11d80a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5d03a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1da3ac728e3)) (.fork (leaf 0x2023045c8b1) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622b44682d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762dc59893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xb6d66234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a472869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb2d5e2ba)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc29833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c457891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235464859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7)) (.fork (leaf 0x10f1b3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbbd702de)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10d18f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x73066)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb0d5a2b2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c437851) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x20220438841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578a9) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd219c32863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x102a03) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb4d62234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61dc39833) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10d1ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x112a23) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x11718d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5602c)) (.fork (leaf 0x1722d459895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f821) (leaf 0x125643484))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xbdd742e6)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6704e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a859) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0x122814))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619431843) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1181cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf61cc2d853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xb7d68236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394568a5)) (.fork (leaf 0x10f1bd) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11a804)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439833) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1e22c457831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x118a2f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(conC h 11 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11218f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x105159) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb1d5c2b6)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc5789f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da39471865)) (.fork (leaf 0x110197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x5)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132834))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xb5d64234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2023045e8b1) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x17a2d459895) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844e899) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11d88a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc310861887571fd446443a991a22ec446743a791b62a74465416f82de2bf21d2c96512ce07821d1c299052a23245528b0c874323444678bb0873f16e457b439b86960e6623d8452872f11fc55a8b0086ef23641bb43939226243458c438f86260be41c3c29f0542077a1bdc29711620dde46e81e686eb16f457b43738c7e259c30c436d95fa1a6c5ce869486cb2a5c542845a86c321cc43b81e086bb0c4c57b4297961222b40c388b085270a5c14981de86ab2bdc18d808501950a7657b831b0112032a14dc29d0536077a1a7c27f050a078a1a6cfb31f850a2e1458df086730a2c6f74337851637b219ac28b1bd50cce1458de88433086467f4331843233f2196c21919f50cae10c8cf8863f086467b421d843a33c2186c21d19dd0bd610e8cec85e3087467542ef843a33a2110c22119a50bae1108cd085d3088466742e784423332172c22119950b860058cc285bb092c63842db849631ba16cc24b18d90b561258c6a85a7088c6274243848630fa167c243187909161228c3084c30914617421f9842098410f8c12859b098460742b995ea15aa159caf10aa50ac657a8508855f2bd428342ad95e213ca028caef00a10aae18582f885532bf420d82a78c721a62152c69f0c4e19ca147c5f50bee2c62146ce050ff2381a145cde50002379a13accd50c5e335a138c86710d62c620b5c16b15f909ae042807e84bb25a44b581e0829f053c33a402b849e00ac12b424795f619cc5bd86708477311c62482258a9e2bfa110ccc703de332210ecce519ce04463238afd02222c04324421b99aa2cfc66b421999e6081467a42178b322c0a052ccb51966322c59d8c8c8017002c6508cb0801709ac052824b18e60924632824718aa090c622821b043208741108225042e002c7e08fbf17a9002e0058be2842f085c5f84225844a2fea110c2211811087610e8c1884330864614421b847630da052c24b0492088c1218245190e322463b8c7118c2318c62c8c51187e30c412e821f043630446098c0d180202945ff425d9842097460e426b849609241118c9d193e322c6468263190631c46318c4f188e2cd46244263991a322c63a8b3918ed09861308bfd03d22ffa130c21b180109762e88af88497319c0f98c688493088c1238c52844709241258223043e086c6118c25183a30446098c0d1802028c5ff424b848a30ca124c2431881091e1238245047630d2123c2431885091661580031859090e61c81eb187508ee10c8223184d086610e8219182d0876110821d180d0886112822117f10896112823b1f7e3ef45e9423b80162f82112c21717dd088e10c821f1829086610e821918090876110821d17ed088611082231f7a3eec5e8422380162f7a110c21717d9087e10c821b1805086610e821917e9087610e821f1f763ee45e7421f80162f7210ec21717d5086e10c8bf3043608747db8fb5179508760058bd88437085c5f342198432086c7dc8fb71799086e0058bda84332fa410bcaf317c9002e5778bd6801300245bc800a842b00245bb800a842700245ba800a842300245b9800a841300245b4800a800f00245aa800a800b00145948006840b0014593800683e70014592800680070014591800680030004590800283df000458f800283d7000458e800283d3000458d800283cf2bd45788b1483c72bcc5778b1283c32bc457a8b1083bf2bbc5798b0e83b7002c576800883ab2ba400541d395ce002a0d8cae3001506b656f800a83572afc00541a99496002a0d2c9450015068e4a1800a834320440034197901e001a0c9c80d000d063e4058006830f20240034169900e001a0b2c805000d058e401800682c32004003415d8ffe001a0a6c7d50005052e3e88002828f1f3400141458f86002a0a1c7bf001505063de800a827f1eec005413d8f72002a09cc661000d04de32f8006826b197400341338cb6001a090c659000d047e32b8006823b194c003411b8ca2001a08cc64f000d045e30a8002822b183c00141138b02001a086c57f000d041e2bd8006820315e400340f98aee001a07ac573000d03ce29b800281e314d400140ef8a66000a076c527000d03ae292800681d3148c00340e78a42001a06ac51f000d034e28e800681a3146c00340cf8a32001a063c517000d030e28a80068183134c00140bf89a2000a05bc4cd0005029626580028147132400140a1800e131c002409f800e1314002409d800e130c002409b800e13040024099800e12fc0024097800e12f40024095800612e40004093800612dc0004091800612d4000408d800612cc000408b800612c40004083800612bc000407d8946002203dc42d001101e6199800880ef0894002407584460012039c221000901be10d800480db0784004406b83be0022034c1210009019e08e800480cb046c002406382320012030c0f30001017e078800080af0294002405581460012025c09f0009010e04d8004807702640024039812e001201bc07d000100d603a8000806301cc000402f80da0012016c06b000900ae0348004805300bc0004027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bea0acc15915f518260f78618836f06dc58041b983722c020f2c00703c906ee0dd8b008c0f19c457d45ff8ce62bea2fbc66d15f517d610a8ae484fb09f4583427384e62c1a2f1ca73161900260048aea8bc329ac58645df8ed22c0a2eec71715fd176e53a8b0c8bb329c458645c594da2c3222ac4551619170e2ef8af88b8307ac29c45bd8bc62be22ddc5d915f116e62f08af88b5f176c57c45ad8ed62c0a2d5c5dd15f10ba63b28b0285b31d84581424585d20b6465e8cbf014a16ac16c8cbd014a32cc65a8cbf0bda328c6538c91048a31d410b8c768b572bdc6508ca7192209142d4cc75015631da16ccca105b1168675684891d5d16663b18b0282a7054c57d44cb961a2a9c37284ca8b0f2bdc3bb854d073d160e18c891105f51606362837688372bdc274841a8aff34d43538d36868b0d140ef42a795fa1a7c153457d95fa0db426786a303cd00be01781e28af728bc2bcc9ff176627da295c52b183d0b6616c8caa881b10347c34577881a3e1211dc23b1895146628c8c5a8aeb289c4ff457384562c1a2b8cf6114623d8a2b5ce5b050e39722b4cd8b0e8636322accaff16021cf438f81190e69154e75688df1d5d01be127806f04a1154635a819903ce153e00281e28a8b372c1628dc88a8336646cd8d8b1b1a35fc5a98d768a771cb458042f785ee2cdc18045378f4e1d8229ac7750ec514ce12b8531965a094a297c201056914b61c3845e82e705cc57e44d594fe29ec58c439991b6235c58c432790ea21e4182c39916190b86100846907190b6e182832306010b4e20c812907d10b1658187ad15f10a461938af904f3159c2ec426395fa190c252424b95fa28bc1dd4249858a237c584422384f22c1a110c34107e20e3210ec1e909a9086e31287168433396c1488e5c8017086c2968219043a090c671822105b60b4c00582230492092c6618cc504c60b8463b8c75196a32cc6238c49015a16ac57b42e1989e318c1708c77196a31642e08af885c331c462f8c6f190a32646508cac85a70b4c63f82e1014a325216dc2e1014a0b6c64c8caf00163312296cd011a15086e68f8d1d0a5a343410d8d0e8a5b090c66f830d06620bae6808d0884870bac29682d9195e090c16d8c9a8a5b330416c8ca119550b661218c97192a098c122c21f18f5090e10f82d31901087e16c852d0a5e090c122852b043d14be11d8c4c8a5b146462e452b960e14ac57c8c1d0a0a306a295cafd183a017460d45279bae001c6ec45259c26001470a4523960e38841208e228a432be4773893f1dd111ae7ab84071eb110362068f8308d63e02206c40d1619147e7d182151f490b767d580091f590b6e1698c8505ba14641248c6085a70b6c28f823b05a5147e28c8c5e8477311c57f8c490476022457b41b5836a2c0228ecaff1506146e31687168a33315c21a8c588a2f32cc65a86090c06079a28ac4dd0b69144e0f981e28a1f138c33a45098c721a5a283c925123e2c6227fc001046207dc0f644fb8e3a2bfa241caf7062a0c2c241839e878f3cdc1e38f3889f3283c4fe44f58b12137426a44f3822210d439581b489e328344fe44ef87760782269c8ab1611134638a8afe8337066c58b44cf95fa129408d8694899b362c6c6875115fd132e5868a6b177629ca0dec1bd1601116622c8b0c89931e9c2ec44c7961a2a944ae8a6a898b25544ab81e0898719bc57d44c195f2177425984bf8bce079a03ac25700560e541c6807500ca078a1fac3ed07ea2c5a25ec313062a12ee2dd8af689730fcc1a1838c86b30ecc1da81e286af0d641ab81de896f219443781e6896b2c244588baf116512ce57c85dd01ea1762258c8ad161112be50a8a190402093a256c6050c0e2c62255c9b9136a26cc4db81e70bfe180458c44a99e6e26ec79c44a7941a205c4fc44a58d262bf20e5cd8b03963632251ce8311423a12250c60b0c1a2c6224ec6c30d7e2c6224dc6c10d8e2c62248c81503c110367c08f83081a2a1c584448f8d322e0434b448b8efa1d8a244c8ed11ce079a0b8cb4102e1121e4de89c1163112164b0895f03c1120e2a48b0884ef09dc58344819a76354223fcaa5111211f63fa847791a62e24466446f8ed62c0a236c8b51611107619d841c889b234c5c588d0887f218421f444b8b8e17441ba42a988320aa2221cf6b04223db2220cf371e72271c4e481e6887f17ac4a4443d83ce1f9445a443b92760ea221ac56915f110ce73f8e94885b3bd41048ef688473e34211442b96ca116a214c7371601109e1a084548817102c7cb442388163e52210c9b513662c6220ec46908b9105e20b85de88372bdc3be858b0b6d105e5c085e0882b2bec3be811f95f619bc08f866c88231b5430c440f8d421a9458c43b79e6e0edc79c440d9f0211c47c1440b9f22084c7c944098dda1bac0f043e791160f9a1ffc76517561daa1f2c3e515ed0fbe57b877d0b1616d21f5cb030efa1e9c2c58ad90ec903c607881e087cf22240f0417582ea2bf2086c10d0242079a1f2c5b5171a16ca089c11303cd0f863368afa8387362c0e18d8c86f70dec58443d78f4e1d9213dcb0704f62d6c13b427b84f62c1a1eac6e516190f2657d877d07850f1622b8b0c87872bec2748a150cd908be117822903bd0226044855116110f064648163119d0efe5428a6c877b2c0408181bc87772bf431f86928773) (ReplayFast.packedGroup 6 0x2bdc19e855709c6116a3ccc4e104391e5e1288b5704a91e5657b85490bca0e7a3c4c7750ed91dee0948afb0eea16b22adc55b0e7e1cce2148b9f0c9d155e4db89b903cd14262ab8508844b04a42458afa82e3089457b416f95fa05c40b74345846602a4399434386860d123b7c1d703b22c5a3b5c1f50c2d1da601e80a9024e00ca20ec41d16190d563bd877715ee029c1aa4767833e06740ef476580821d323b1c1f90c2d1d860e886308eaf0424308435386a60d440ef475382a22d1c0a9475182f205f40f1474d84021014127473788d2117a39acafb008e05f40ab4733807e04c401947318b361702190c32112522c22397c917063a2c22396cb030eea177a395cf151e591b2e78a8f28866b3c2476e83348d1b3acc763467b9d123a8a33cce891d3919d67308e768ce70a3472546719c6a392a293ce351ca1148e29385228cdf36446d3466d9b2236b2335c5351af519866b28d7a8cbf35946c0431f863e3542172c2e51a5919766898d2c8a8b0b9469345259a26349a199c3330cf63b22199c3330cf23ad2199c3330cea3a7a199c3330ce63a2a199c2f10ce239e2178c2cf0a8a398a167c28d0a4a3932146c28d059e0bc41998dfa851b0a3471b42cf8cba0b3c3378dbe8cbb15bc3368da88adf14f43358d928a7b14d43308d7c8a6b14d432f8d668a6b0c7c32e8d52863f0bbc29e8d3c85df0b9418f8d2884d707ac009829b04d50b9617782e51a2910fe58181290a6a2bea104c923041210fa194c50f0651154635681910aa110464a881ef0c7e18942084511948214422aaca411449147e56e856e8a1b2b74286446b95b61e52221cadb0d95077656d855480a70774029421f843e1a32130c21f194e098428f8cba85df087c177846b19511036221840c8d0b110c342467f8cfe1a12391cf351e8d1c7e7998f468e3b3cd47a2471b9e663d1238ccf111e451c5e7888f208e2b3b4c19c470d9d563b0237bcea91d811bb67558ebe8dd33aa475f46e79cfe3a5a372ce571cd91b7e72c8e6c8dbb396473746c7865a3902145cdb305151b066da828a8d7336246ce46a19b0e367234dcd891b3d1a666ad8d708d2f35746b9400b8016352234ac00b1a8d1a3665382ee843f1a3410f8c7c8d1b31e464942dd9f360b72198cf9905b90c367cd8f9e85d73e647cf4243848634c2166c2431a5d002e121800b1a6509161668d1684871a341758331061a09141218ce08d1b0b3468d468b859a346216ecf9d05b9102e7c7840a881b3dfc20646859efa10322bbcf7b0aed1a0e7bc857688873d54221467f9ea6110a295cf510a5514867a7852a8a333d2c28c43399dca0ce219bcee3066d10b6770842d0a423bba216c42d1df919ee75886799d3619d674386739cea19c672f85459c9214961468e32865b380c196432b9c020caa17acdfd05e9148e6fc82f0851b0ccc29185251bee0a3470445258a4a385a291c5231c490a2e6e3828a85cf371417342d59b820b52293cdbd059d0cce33783330a4e36ec2a28dcc8a4f149c6ed466f9b4a19b66c7866b9af219866b1865f9a9e197669c853d9a4a0c7e1728d1085df32e413042e58a3e14f418f82ef19b232dc172453d9a02340a28fcca508d731e4647423b981a08ea1a6cc0b04750b761a682dd0a3e3ea216ec2dd1f610d361a6846b0a3e3e9a235c2dd1f5d110e2218f6908d63d7a221c4431ee514ae2958f6708d63d72295c4431ee1146628c8f6508d63d6a28cc4431edd0ce619c85211de50ce62168f00866f0cdc2908ef0866f10b477f4335866a14847764335885a3bea196c32d066a0a3470843358a4a387a196c5231c590cae195832d051a383a196c5251c390cae2918e2a85eb0bd4195828d1c190cae2928e1a85eb148c71442f185e20bd41468e0a85eb149470c42f18a46389a145c28b05e215146ea42f18a4e378a173c33905ce15146e942e78a4e378216ac33705aa15146e842d58a4e377a167c335059e15146e742cf8a4e3772166c2cd065a091466e82f4859b3404683426184c20cac17882e719b509866808d0484770b5428c823b059e0984166852a89d713ac0268af68a733b6418a8ed68a1f24fc57c40f783de04bc08480f68a1307ac29e853889eb2bf434f8508867f07bc19f80fb01ed12b657d86a30a1d12ae0f484f4867b26cc4da84ad095507b600081f7067a07b232dc20911de252232cca09144e27f2152c2a515f516de16287b286e707bc1b9439b87362c3222dcaf70b6e2e141ba412395fe1c7c5c3871c820b08141da810502f203f40914457961a116c5b3845687ff0ffc58146578d2a2bf232ac45b1619114e2298b0c88bb117458646538e6a2c02328c71b15fd193e3998b008c9b1cbc580464b800e1f22324c69715f9191e34c8afc8c8b19d457d42b5856a2c2231ec0010fb108461088a4e8427084c561449f800a204a10ac215093d16d62da8af68b6716cc57b46338b6e2bda318c7671605188e3b18b028b0b07cc2c2461f91662c2230cc8af16110ae621a82b88c2f00040f6461591622c22294c0030a51184e10489488c2307bc07b42b7856e2c2215ec2bd16110aee15d8b0880ff07ac03f40c981922bda065c0cb15ed03360668af6806707a40194227800a089a307c205024510be108842e82db05b457e415b82b62bea0aac15515f501c6001807082a3054457d415782ae))) (q (q (ReplayFast.packedGroup 6 0x1d24d4cb09057a2ccc15b453b8f4614ea4cfc9b1173a26aa0b8c7770a9a16d2044c08902e1266e36c8a8514ed266600181e6932f080403a49938fea18f24c8c435087525f64be8b028a3b147457f49818fe623324a6c94d12ff2a9453b47c1929a1f024bec7a10e59147636c851c81e303040a680f08f832a941f38a768b3b0c3c14c87d4819716743e040438196010c06641919a6a34dc0c8819903c512fe2f284be92db08041f8824e80c7054c031815492d707ec12b496980ee078a491cafb0c5a283c2fb4427961a11a4213405d80ba2c1a2c7caf70b1e0e7a436cca10149216e14987fc87af168c1eb48558932177a3ecc923125e2c6238acb0910da18622b8c57110b515162c585ac863f09d46908af710aa32342a28afd090222ac18f424584ea348c57e8afb1a1e06041228d2b1a7d14e62b887d8869b14e438a4335869a14e419a45198ae21462216c53908591a2e13a868a8a471f5c291428d84ea1f5c11d828d1ca10bd63eb82f48adf09d411d856f1b590cae3eb832a8d8f1f5c36342cd84ea0b324b3c27504890b9611d827505c9090e13a8242859f09d43eb823b059d19ce11d82750fae19ca335c275047619aa29ec275047614f2178c23b04ea1f5c1788e7692cb08ec13a854492b708ec13a856f1b4d256613a823b063d0bbe13a823b05dd029613a823b014914d613a823b0a6a360234cc00b0d311a5e00586968cff15c433f440d8ae21032342c5710d0914ae2b8852a8a4315c42904719869a1c6238bc34d0e2d0cde29c8336867314e476a833892930d347864947869a3c3a4a2c5910b260782494c777125114de29b8b029287043c0dd45898b1208724a0c5890f4924fe2a08d5f1ad124d65028a0b163124c657c809b0a02130248bcafb095a138c3518916925b1d3c3a581e692531e9c3b6491d925617d248dc619175a185248ccafb0c8a245e5cb84c290df2454437490f807e1e5a480c285008a0952044c08915fd23fe118823503bd23de2af88cc91eb32d42f68cb28b5331d463b85a90b1e2bda07ac8dd01ea233a479cafb09ba1e1c2fb48f1847609d41778481063e15fc69148ef84a223b61408283162d09f61a7820b04f9231e27e84d90439230658182e90bbe167c20448bf960e39a42b548bd869a14e47898e47160e38ec7278e6b1cfa3a447528ebb1d9e0cdc7878f1d11723c64786842d1d963adc7508e8d1cf622ee732856a917315c479888590e461a1429088af88161a0c21188ae8c9b19345d0853a916f126416c48b586021f5411c87ba8d2b12645868ad1160517063ba8afe801709d434a88b51a4222cc2e0800a916b0b3400548b3830234321a6cf0312c63c1213accd519ae0d3413a8afe869b03fc57d423b916608ec275834c91672bec1a6804f047522c618e8af6915f3e8416e45c1848a090a2b0c59d0ac21702456c41307d122ae2bf8d0e830f061c0ae88d0914b1fc431e486590ca26ba3f6c7ed15f9227e0f084850c820ee23e6c7cd16012256567895314ed00f657d81e10c421fea019c03d006516be06780e90b5d170e2e180c70b7522465c18632911f17a42f58b1890ff2c24101886f8a9a12c2436cb8508d9064e0c981690c310f9657b878709d20f923c2caf70bd21e141ba486b8bba04843284869841a185a18ec31d125a2c22075c0410065039e07580e70b651a4e3498afc90cb05944d3445f88c2117a2f8c5f10bde2c62144c5670e71023e14481e28103023c040485f8d3e079a42ec5671191216e79887230fb221667a08f43076e3c9479548578fba18f20c6cd35031a34da130c57f043f348c29240a5843e02941304855869a013411d48539cca212e71c8e4e908f34d435e8d36830334d40c08d36908b0ddc23b83a90fe615740f3483f95fa18e44d781370c8d20ee46e855d119d20e678c8f2a90171fcc0f347ef90162bf2303c7ef0c0d20de1758330900f2bf41318643100d20d669a86b51a6d20ae6b08d688c9f193c08e853a904f28544fc4815847e08e40ef48138c420782408cd350d5a34da3ebcdf3040637d21d8c3b10fad03e646980f91191203e3f5897a901b362c3a58d8c8c37186c304480b8c8628bc1318807819e191a3d6c73b100d0386580873d0f59036e65a8cb301b603840f148098c1207820c5c18b085d201e3a08b18900b3a44401cea51d750206040807e9003016c3b4420f841e185a3ffc0d3018616ba3fec30f05f11fee2fb80d50bfd1fde5048a1316311fbe5ca84c28fdb28bc13147db9e5e3d02124c24903c51f6633f852108161a0c175842306611f5e1d78b168e7f1cfc0f347d585fa2d7c17c47d39aaa0f066b48d7e82272be42b388cf0782044c2e147d18a9622da3e7c4e103c11f3639f855f0c9d1f2e29f85c089b7136c10e4653960218dc39e86528f9316f45c485aa887b2c241bd83770a9610f23e3caf90bca15742e147c587e60b4a3e1cb090fd62a5425847c18ac617023dfcaf7124e13a43decaf70a9a1e1c2da44fb8a02195c07485aa88e32a5c2388b08820f177408384fa8ab72bdc2f28547073d120e2ad8b0086bb0d7418985e5090511be3ba846e8f77029c05481de8f730da41c2845c8f6f0fe4024824e8f6706dc5a081b88f6308740f047ad8c76194a0adca071401039657d8155167a056a071c0e501c62c5a3d2c4df04391e6e09581de867b) (ReplayFast.packedGroup 6 0x16a44ff800903622c62171c32504560c4c17180a7015e227c3cb845308aa0a0c23a846501c522061158313060216a45818ba315fd1e062cb8ac48deb0784440863c857311dc15c88cc8aab2c0c2bd89ff05d2101c5d187810efa1bc451185550de92bae5748af9194223d4177486d90da2ba663a80ab18ed2b9e6b58d7f152d05760ae818f133d1b6e36d8b0295cb0c741cf4ae38f16394a570cb09124e2b7e2a684d295bb1ea458c40f388d20d042138b5108b903be07980ef11992b6e40b881d03c12b665b6845895a71b5436b81e095972c242698bb90c312b265808643145e2192562c77d05d12b0e4e0899f02c6084a560ca2f129627f255fc9ad176226ba55ecaf915fa1404125836d03c2158c2d74abb825e04c41c34ab986460c2417d4ab7825a04ac1c3486f840608044374311860e0c4255acb030db2166252cc2d51b2a36aa437c86f16110b9e07d838c80970ad402582bc85ab0cd416a423b866a08ea145c3350d3636141458d990d8e36bc37282e708661e2c3748e53143639a438d8e7d14b214e2291c3350a452aae19a82e68d830cd43604aa7866a0a2a167c335059d19ce19a867285e30cd41784aa3850e0942550c7a70cad2a7e792832d1e5e15c43918f190a723c4c2548f4088cf2c0c4478ac70f020ba2231c46308ce05ea1d6c10f075921ee72a88be877f2c3443d83be9537162c3bb876c92af255c512482b9b3215042b4882a92df101c4b78963071924b64968afe8d8b34d43628d369533203457f4a979b2e357c3304a018ff628042ff49998f5e190c39c46cb9e7a3cfc2548f130d95086679b8f3913922662047ce5b1cba08640474a9195022532547c64516fe17fa3bfc38d01ff03fc57f47718ee21dfc58c45a78b4e2c22544c00503cd2a1e1bb8a430abe0ea253fc0650729169e2d3837a91df140c4774a45961223645224a7b8aae1fcc4d84a75802e00441c344b79cb612dc72e4a738c8218223ebcb0d111a17823cac47108d2178a32dcaf70fae2dec3ca46018c02196a19acdb903a236da121c335048629c469542438486350a538cd351a6e348c5a78d2093333cdc4cc8f38884b109458347a58b261e92537caff0db22a142a680ff0eee1772536c49714d70a543fe45f98f422c0a2f9c5f30bf2079a15dc5670b85032604380c900aa0aea533cafb0eea248a532c3f103ee093a36dc6db15fd298e2cd859f03c105ee0bf817b162d23264648bb71195298648380df05f1297e18582010055296e69f857f14ad29667488f411d4a3cbc75d8a351375295e687865d15f634fc6a081811a42149252acf251345294e30a8314928f08ac4a3488991120eaa4a4cafb09c62522528cafb0d3e18a42ff4a4f9276293628782fa80bb017457c4a4b81120dd2524c643145e269a523c21d009d29163f4871494870ddc0f387f311a52526067891886230c4458b494786160c023ebc7d715ed23be57e87af04c51f5e2a485e509751c663d182d88d732a2c109469b8d721a6c6c58d8d1b0635dc5a98d748e2f20844fc41018c6604042da45a987fe0ba424c8b0c885b02ac31143f595f232842d480a4869b0fd44774333869a0cca19cc33906650bd619c871685ab0b5417a42cd859a350a19ac2431a890cce4a38718865b251c78f4275885a3acc766423b866a1f5c11d827506650cae19587d7065a390a3c7c32b1c7d1e2e1958e3c885b10b44a443379da20cda0a7c4eb029d1096517842515f907463c58aff0f1e074457b478b95f61e2c57f4353802a0d4a40dc093103524a62c589289443024c51046d390ea1b4a2a2cb030f4e1512498c099126129062c5879f0bd216aa237c46f16051cc636b85430e6109ae006826a928320744a04217812a085a442c5030955032e44280ca93330f3c4cc491b92362c2251fc6d50c421822159c08905651976345865c8c9b19345804a3d9042207c0f045db954a176a51dc40107f62c5a51cc6d90b8928de31085dc946b3b3c19b4a3392c6257422a435386a621a2518c4e909d6093a514cafb09ba248a512c6250c11250628189408b13140c2c44a21811a21cc3fa881a8beb2a4c2fa49ab8fe61fbc0f346d3950a1b4c4d5489f868e0d240ef424195fe09042ee42178122022c367889e815702ac10b8af694370d3438b450585de256424081811a410b2e16585531611017602e850515f9286675b8a1792923b2c216449b9a6a126c69b47b38f662c02503caf7073e2dec25d485f8d46217a2c0cd351a6e211c2c04a038dc61b840f04a01826e079a165cead05963aba010c021003e036c57b88f515f127b63d18af893d32a3c2fa481b898a1f8c31e468d8d1a0cd2248c81b0921279e58186310f462be24eec96113ed275e48a890a8f972c0c16c8b8f0bbd11c62388afe8acb1b442b287ca93ab28bc4fb42419742134206fc241160d03661d880d901be0d62039c07303c5274e5808d750ad227466bf8d9490df2a1443749cf90de2c220e5c1cb03862c5a089cb010b86193c0894881910222140f049cd807e093a2a0cd9b0a8235d46bf4417882e2be24bfc4dd04390f5e1eb8b028e5f362c4968d8c8c5f0e944bf452f8e5e24542978b0881ff03fc3178afa93330f340f189c71331272e75d8f411d9e3cbc19b89bb928e3c722d3c54903cd16962d385a503c126ae5548a768a630fc4116834f0a62)) (q (ReplayFast.packedGroup 6 0x1cfa3e9c6ff161a2bfc58388ad05a62bf436d87b711460d94559847715f11ede57f854d0eee1d1c57c879d8a9a1ddc2c584bf06ea161c3c4cac50eff0c74127475f81f618423abc95f0126025451e8adb13ea052c0a3826987ba1bfc1ec83d107b60b4c57e83df115a2c342128aff0eee1d543ab8471152a0e3422a80fb070e0104127825305ae09a4075475795fe153457e8747009d1d5636d892915f1013e586811709621c5418e837704ae093c132804f00820c0417d8387015603ec308845b0222031c07486488ca3194409184710efd046639484d10266046455f47478c721ca44d6813309a11ca608e813913591bfe18987b685e3058c14c8ae91c8e0bc237dc5550d0a22ba379cafd0a021ad455046f1941e27e226dc4fd09b51bbe33682d48d2f0444252415395f601240a944cb92ba132a2fecb0d150628e2126cb5d0499054e57d80fb080a054a03bca0d12a627e2034c07700d2078a2b9c7a30d9a1e222b6c405049915567c48ab31f150a6673882991ce221e4739429996120a64739446d82c6355c34b44279b0a15021fac39f16fa0dd218fc58b15f10b8e3a181c91601077624c8622834b137440941a181f61d5a0cbcb090fca2b820b1cd4b0db635320b0cb011aee360c49f4117961a11a414a845481df2c3424b8295084d03063f98a491b422bfc3788b0703ba2c34115856d054635dc5818ae91ce21d6c3af8acd158e045c04680ef0182027c04d87f3133e155c78989bd13823a640f4808b02ba07745868f7708da3a0c0cb8ec302c239740b18eaf15921b6c6a58f8b08823c941fa868b0486355c34b8aff0aaa143c57c8ca10a0616ac4478af7191a0c4c2fe80a7113e11546af8d6d0d36360c5538e470342362c6c686fb0e8e134c0d28486834336646d78aab06561b9421986e914361c6c2b98e531cd239f47488ea51d7628d44dd8f2f1e821a1429c840b1e9220dc1f889f508461ec43418ac50a563cf47958f19142e3adc7508e8d1cf6399472781a10f3238c41718a65049e38e465981df07060b5417280f71b56296c18f8d951aaa35ac32f41a18db6352c6878a571aaa068457386611b5619bc16a86ee8de3045c5818ba315f21e9c2cf82e88ddf148c71d45738d16090c6ab8d6d1b0636646d78aab01161e2c3c78e3105aa2b6c3cc8dab14ae1f4c6ca456d910e2be22aacb0905ee0c0457b831515bd030608b81dd161a125c24c8b0313aa030457f8ba305d21e9c57c411788da2c245178865022e0d844438af885672c3456c8452805b00b40f141dd88da2c2407781631592057404f87f310ea1ca430c87150ada077415986d9160511b62368b030db22bfa236cb03013e026c3f9899f0aae2c341008197061611a414a846d145e219408b8a49137a271c07781630db61bc434a857313ee27fc203839506920d1c3778a2f01561eec57b8af90f4e1552377c2ff0a1e234c57c80f10f4e1bbc2d446f188da027c04d87f3133e155c5868201032e0c2c2348295145e219408b8a49137a270407786db08aa0d241a385fd01561eec3788089013e026c3f9899f0aae2c341a3834908da0c2c5178865022e29244de89c101de1b6c05587bb006a2bdc57c88ff113e221c3d381e90aaa07845668755029a119c577839f06ea2df415c46f195ee2be415a88870f4e226c4498555159a1d54233858e8ddf2e8c57f45fd8faa2c1a236c7f3133e11b458685fc8a3f099412b446d96061b6457f40ef82c603ba15cc201113e0094127419782c603bc0b1815d013e026c050851f0572065c584887108da23e452145a593763cba0cbc19714d22c342fe87f3133d147e08b8a2f10c90ae60cb815d14d22c340b18acb032e29a4586809f01360fc41a08af30db629a40cb8a2f10ca190c0b186f10dfe21c437d8ac30572147c37986ef15ae2c341a083f102c6057404f809b014222942d28a430fe624e44cf8557138e26f41748a230f3a2bc2579cb090fe6267c2ab89c714452b2e56585fd0fe6267a2fec09f0136155c4e383f10bf92bc61c9846c8de31b6c37886f30a3e0ae604f87f310e20ae20cbc16315e203bc0cb49cd86362732578ca2f13ee2b5c5814aef945e101c4fe4221840208823cdc12d0f3503be3f980ee95db19bc2914a6994d22bfa394c8cd0e520ae2511c20114452b16275804f15f529a636c8b02944711a41ca4881809e16d20cbca2f147a045c432416182c2065c4cf45fd88d208041a0839487a7362c0e38d8c835b07246af8d8d1ad227420d0cae90db6352c0028a2314d21fcc43685251a4228bc43286870d12045c0ae8aeb15ee2b2404f809b133e27042ab81a1138e26f458381ad145e22020d6c0ef07a617f44fb81ad159a2c0a0d6cae915f227dc4fe81ad194217ec1774a69961a2bfc36c8b029447120469a8d370afe2d3c57d8d2103220084650895882c7058c0d0899e910f1fcc4cf81a108ed17f6574822b06262be443685251a421b6c1a083f10832125c1f482d3025e04c455d8afb19420e3c3dd830105de02ac0008477196a32cc0f08a690f320b8a2fdccb5196617f42fd8b1887a72be436d84770dea29a4443887103d22c24234820106360ad4042889f08aa0e5424c83d313ed22065748af90db603bc23b8a3d15b629a40a680f103c20c4c11582a303d232841778cb5196617f42fd88810a1e0b8c17c84970932) (ReplayFast.packedGroup 6 0x11c408b8079034a2c1a302c4eb04a60d3c0f981e715f20cbe3f9847686532bec30a837b11ae236c27189f30b7e28245098605114e2c643d48b02854b2bfc1ec83d1084a0a9403c89df08e218a41ca41a595f615340d284e313e616d450a82f704ca14ca0d2cafb0a9a0ddc1bd84d310ee06941e18a650a3e079c189815d0f7a137424241a590ee21cc2a68621034a0d842da82f704ca2be44a0853280f32bec57f82a50c4e277c3ab84d080a72bf420c8b0680a30c744d683010176009403c832900a2014c1974a8188262c1a537c4bf08b529a63f584d291ef237447b4a658546147c1ae8af8922f2a7458c46298c72272455f424795f6283c48b894b096a0ddc57d89b90c522afc08d824694b72c0c56b862294732bfc54a862d0481273e4e78b0293e72bec35184e30985273e4388ad7122a273c485893b15f1275636d8622939f2bfc0278afb0efa2b5c410881f15a6188a4e0c9c7093d04061278a310176040249ecd21127a2bf2069c0d3073d086e2a68a950435214e7238b071c6215ac42949ad863a245417c49a7922a16d249ec789127925d62c58af892cb0c7448a82fa84d31534134495b85c6078a4accb0315a214da49fc875152124f624088ab02c522ee7238b071c76393c45d4009927a002235ac7e309611ab635686b503cd24c625f89310a0223e65c485bc91e328f445ec93b121522e66c58d94915f12fc1cf48a7818e03a432b48a583e6079a451c45b158a1dfe1fa877f073d147e28f830088bf11d422f4473937e271458c404f809e2c0a22ecb0d08c211cc22e4859890e127a41bcf1b0d962164341c52b0d0a1a0c2058423106d226e2b38ab111911b2e7928f2b0d95220634184229027121c25f47d3961a118423a86548f9b11842328b168aab11c454a838c8a0b1fd4524404f87a20f640278a6f0aaa141443a85910b262b4457f86d90c5d15562388a810719141657f8777009e1b6456886228533155454f416382c62ba4282423b85322ba40b1823a85170a642aa828a8ae315542b847c38aaa22e23dbc555053222f233ac16315d223c229cc5550a710cd614c8674851b058c5748335051915be57481630add1b9e14c86e688670a6421942e595d20b92167cae902c60b3a339cae902c619ca335cae902c619aa29ecae902c614f23c4cae912c91d56574816312b51d1e574816312b10bbe57482ee814b2ba4052448182c6120229ac16315d214d234cc1630d31002e0b1800b1ab635ca205c5550815108e2aa84228ca30a6473d458982c6355a2acc1631aa913b614c8e7c899f13b4267825689db249c27685b484d3249c3e141698eee161c3c4845a809f013c439826902d22c1a134cb0715fe15641ee83d907a20f6c1698afd009e2bfc4398589161a0f6c02782a307b21b6c22983970e522bfc4398ad308e22be41ee86ff0b260f641e883db05a62bf41ef88ad0eee10943d38269018227c4174455987ba0f641e883db05a62bf457c87770a89013e5838651009e0f741ec83d107b60b4c57e8aff0b122bfc3bb854515f105a657f854d0ab1039e073837703ce05a430f455996022bfc366877707b20f441ee83df07b60b4c4568afd0f422ac42ac87cd135629244f88961128a1db2394cb0d08ba2d4422a45998b1612fc2df458995a6250457c404f960e2bfc3bb83dd07b20f441ed82d315fa013c2cc8651160e2bfc1ee83d907a20f6c1698b0d07be109436d8ad303d20e1c07d86110222162457c464990d60dea2c4cafd0f4e135e28184a4899f0c74440404f95fe1ddc1ee83d907a20f6c58382d315fa013c3f985990ca22c1c57f83dd07b20f441ed82d30dfe1094569826915f1013e1ed8b0707ba0f641e882d315fa1924328804f160e2bfc1ee83d907a20f6c16984250db62b4c1598ab315f22bf43d385030b1211dc26784d706ed19262a28af88b33151457c426995fa1e9c28184cf0f39013e39489f50ca20f641e883dd07b62c1c1698afd15fe09a43f98599009e2074569892915f1013e58689f315fe0f741ec83d107b60b4c57e89f507be109437f8755009e1d1c2a6877715fa1b54569894503d202fc05b83870b6a03ec308892112560e440888abf0c9212944e289bf027e2b723a3c92915f116665d88aff07ba0f641e883db05a62bf44fa881313e62bfc1ee83d907a20f6c1698afd13ea109437f875508aa11c42cc8afd15a61f4c05f889a8b3324a457c42698ca22c1c57f83dd07b20f441ed82d315fa27d4134881d15a624a457c426984d2162c57c426995fe27d43bb8599084a0f6c1ef83dd07a20f6432889f30e522c1c3a38b0d15fe0b4c57e89f50eaa1bfc2a687770dae1b545698a3d03d202dc13483870b6a03ec45386110f6e04440c789ac8eaf18e409c8abe809f1bfc58682950a9a1ddc1698afd152a104443289450eae0e1c07d861102222afc4ba89cf009d226e31c8649026e2afa432c63913722afa3a3c6510e522bfc1ee83d907a20f6c1698afd13ea204c57f83dd07b20f441ed82d315fa27d44f984250dfe1d5457f854d0eee0acc22a8ab308e2269c3a3863f128a1f4c2cc4813903a2b4c4948af88fa703043ce8af88eaf1bfc0208af9049e12fc572472988262c1a328c3d107b20f7c1ed83dd160e22b43ab8a2115fe15343bb895f13261f7c3ee87f5084a1bfc3e986510e521e7457c473f8e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x148a267c4cf15ed18163028f36937f26fc79c4b418b9e1eac2e4839907512cfe49585f496770a8459d4b3d8d9a1db201cc1b5007206ea020c041113d2cee1c3889f0341133e2678252967336543774317862e2b9a14ccea71d7628d419c8299142e3adc498ce991d4120161bb8557100a079a2b7caf9013624c2155c29505550b562b782d482e305c457b4b1b8d9a2c6a59acea511752cce234829b0e511ed62ab89b08a2314443da48579d76215a597ce991d4914c649d853091f315742c244c195f212fc47c84c093032ac439f83771301184638d8610965b2b6c1e881e09657227c3944b298902197a3f6cea11d761fb2171c09d05c52c9e6af8754964b0a544a348f18a0612922c6c9150b1a23c2402c7f30fd2127a326cb011562159c3d786430c99056673489bb09da201451a415782b22cac0ab4245848a156252bca570ab12bbe42a8b9103b9194673386508c63162c3d1863080bf02ac3dd85ad00be2bba258c58b07bd100e71c8ac8862f19bc6ca41ad86260962002c481000a06b40c8421588e211a425841cf8806119418b81cf04292c8e1a4889f102a1da2590c6cd0e312c7e0248405062623fc12c471994c61c6258ecf130c392c6e3bb85ac962b12142bc4b13890603840f34b11950a2c32587c7eb0c4a25ea585c205011d2c1644783f48cdf15a46bb45138cde148a1e7cf371e7211041e783cd0a25256e00285f28e8b1d142c241c79b1636340e3895a834304940d04af582062bf2579c5e7088120d66bb8d95152e20d439741c99b16363439781c9038e153a339cf2f0f861c8c78c8f13095219ca578cd8b1b1a07240e3834e95df07440a94ae9865a3cba56fcac50b691b3e44f81168cdf15dc33745f98d9e17e21c5c39116da0e2a56ece31160e391c2b583d8906b20d424040d381a616d256cc22b160d2b2e6878afb15fa348c0c086d09593393c4cd4ac393da2a7e05582d8952302ac16c40dd81ba0362540cdaf155518c636687770c6129960a3871494931e8450187ca9473012412349df9a7e15624b5c27f12d5273e2a88d369357150c2b0499b9cca19424bbc28f0aad25be6ca896e8da3149424045618da21582113c27f044d25be7278dab05aa38e24b2ca0d129627f2302c6051e711fb651a8eb70fd922ee75d8a1b10af28d430e47319cd21ba42768a1b1d221c6c752873090a712046b5483792de27ea3f8c97912ee12c23f6ca17053115de24086608997132c58644238aee108a34bce3b1c9d06de34b81b68fbf285c71c8eb71c9e3a843edce650ca23a323d4c8bb0ca11ab669a8d37032207cc3564731939614e2365cea114311a0e6d582d48cfb12046b58d7e8cd7322c57b8af9194223d433546739e82148437d431184560c4447682548cdb214c328462984ae2cbc12a461d8e3626ec308c7db0a7118161e683cf03c517e63208a248afb1fac50683da8acb187431a8608834306740d045638c4e1dd408f85ff09c204d456981228aab3cdc1e78f388a6f1dd457f453192222064485451b95262a3458c45058c962c62256ca6307bd11b60f083e18ac61cc203cc5d10ba601e21efc7a70a6e2e8c17443358ce60cd42b543dd92ba2b44552899a87b718ac4bd43d98ce20cd21e8c7df13250f0e27085f6872b140442243298d9e1b440f042e3812e0ddc2ae843a854b237448d42478626093a120c7e912f503ce586829501e5069657f8a950a35059e6c582e31b19013e31f83b8805700ac581858b15f100ae0278afb00562bfc3c3815d96062b4436c862280a33c9478d86cb1e560142080c4e30bce116a03ec7f110ad0196287893b05ed014e1538afd03ce14042be402b809e2bec015877d160501467a186828057014457e802b0db6151457c405188322c1a015c04f15f6014c5408aff0a9a273c58683d907a20f741ed805114722ac41528065063a249c015824f04ae0a8c583841904ca25942fc80bb0fde1fb44518a870b9a2be2032c04f15f62bfc540805300a2085c03284dd03d20f644e783db0a9a28e408b82a515622c341e883dd07be16d403e82a3070e05742aa80ff095a0f0c1f08645150e27944ef850f062625fc52482fb02021a0433e89aa82bb2bfc2a6842504820ca407f81670c2101f61ec89cf07b6013c57d8aff0a9a014451c81171502014c1528ab1161a0f441ee845508e20694583406595620d842b281e1090a1412028c04f15f6014c2bf8a8115fe273c7bb8d0d07b20f441ee83db00ca0c744938a3104ae248c78981171d06014203cc377075101464938e311aee2c042a98e991e4a259c121846d0b12357c6b6869b15fe3b0c5838e47083215ac6908d2b1a7e156443681610a4a1b0424086c715ce1b946d8843315561ba43c58a1b1ca639a42768e911d4a3aec51a89bb1e5e1c8c03c8d8b1b1a071c028407990da14942408661160e15ac7238e311d8619b416a88530ca23a347508eb7142e20dc3468679066a19c42918da10cdd0146171834e8057249c18e802b04ae093c57d8a3108a6147c03e805080cb013c0298a8115fe153458683d907a20f6c212806508322c1a032c07905460a5412382a5065211c41b28555072a0e5c07f8065095a0ddc30f8b0715f60f0c25683d907a20f7430283e10b6a277c298815d114901e6027805315022bfc2a689cf161a0f641e883dd07b610942298455072e) (ReplayFast.packedGroup 6 0x26ec7978f410d0a0bac440852b1e7a3cac78c8a171d6e3a847468b7915da1d540e5807b1a6912ae57b858b0a9a0fc44fa89e307d2228c3bd8b010dde2c6c5858ad3072e12ac26e844b023e17643f985cd11912c6e57f854d0b5a17742e5862109560d821cdcaff0a9a1dd40d28a2915a50d4e1a9839b17350f0e57f87750fd60f0c54a862d0daa041c4bd87fb0aad29be2a681a48bb32bdc3be8a6e877f2c3436c8ad5077d16ae58686d9150a1762259c5ab096625da49fc32304f521be0c281e28d87211c3628a4284ef016413b449d91ae0ddc273849c8d771eec17f407f95f201fc58686bb0db22bfa35dc6bb172a1dd457f46bb80fe2b4458643c38eea18b41e1846c8227143c089407f847a01fa181c1bf11d908563dd8313060501fe1a0807e83d71b6449f407f892e2bfc10184190d8621c45ab83e915ae07ac20c8b5707d22aec03f41eb95ee21bc2a689151726085436d8abb08a901fe20c8b5707d21b0c0fb8ad704022bfc3ba820303d6284c504812f173621c43dd831306062be428785a3172a2ebc58d82e916162c043cf87ab072e1bbc1cc88cf00fe18620f5c7c508322d5c1f486c303ee2bfc1018b9b03d604bc56b88710eea1eec189830315f2143c2d18b95175e0ba436a8b0b16021e7c3d58a3d12160e5c377890d122620ec35d8627108a231c5d8803c80ff10d403f4bb1890a264a35dc7fb0bfe290c09b81350d760e641098b18975f168c3bd46c39abe1a643e28d0d12ce090c6b6869b0aa63a6457f877508323b0c2b5820116ae07dc3618e8307d22e6c57b8c8b157621b46d0897504c22be465087bf02ba35a447a877b1c623ddc6c285410cea2c042058a8116ea1ca41cd878b0d060dc41c28f250dbe38e479b8f13086621ec374858914363a9438d8ebb146a26ec7978f410d0a0bac440852b1e7a3cac78c8a171d6e3a845538e8c946f1b5451b48d1887a0ddc468477b8d9a1e8c3bd446d86c211b25cdc13117351a1e088868702d521563ba885492330984271c8b313bd03a6271845b01d2246224ec49d09852eae098812f070d242e56b8a3d12152ea619282fa8307060c3074977936626d44bb4ba788f60eb24a1cb0108f6250a5d0c77515a6188a5cfcd6913a327443414b9d87f20b4a130c65d13be09842ac42798f4609e231ac3a51325186e31a861a937f26fc79b4b9b825e077a1a2c05b06891b0e24b834116ae0fa4098812f03ee2e6a076c6c3093a03a407686138732184a5cdc7bb071d2e6636c877517292dd66af8d6916ea2bfa5cbc49915a22c322ecc5d9178e17125cac6231722177a5c9c7770b2e188a5c7cd9515552c5640e8b149717258c4fb453b96022ac429d4b878bf207825c2c50f11912e0e57b84e50bce18ca26fcaf70b26137a5bfc58b15411cce3998b0095c32edc5704b7d9cd213b2564caed0ad22bfa41bc83713ed23be4778afc8f3b1e7457b4aa7960e391c2b58ac889e32b6c27846b386ee1acc1cc430d84722a9a16ec30d05b92dee56b85a30a612cd63748b3496171b6c36c84528c6f18dc57f46ef88e22a14394442996021e8436684288cdf2a5415242d58dde19bc16a41ad809206b2152c54b054915be04c856e91e33adc19b47738ee60e7a435cafd0f4e23c23e8c78f1ca512de58584b68c6f15343bb886a88532c0431b873d085116ee46e87d08347068c2dd426395fa1e842818262900f2bf432188070c8e1aa40f34b799c8e2c1c71d8e4f0ad6266a5bbc6cd0e7e048a5bac65f062d0e6e0cf839a91731f8c4c946ff84661bfa198c6cd0e7e1c82175c2eb0661194e58186cd0f4216b2002c005117110a62148b8b0ca5274e4e986828be732d42f98cb28d531aa43558b1889bf2bdc49384df02e12dbe5b7845484372bfc36a877704352dce3b4838e96e31ddc2a24b6b814a14925b4ce690b112cfe74c867895530e1c182440388063a32071ccb501c632ca54dc6cd15352a5e7538eba8c27141c30941959a6a065469b48d1970e187a3e6c1cd0f9920d646e88d0800b35dc5808835000a2a5a4e7c9cf1a69225655488948caf140432b4aa7853e21a2360c1e706ee161202fc6db00bd032657b80c9161115964b086d50ac90cae360832a8dcf2a9c19546c78d821b1a205caa70d8d0c36205830c85d7102c17544ed89da1b9a599c4ed1d2516262768e90859b0b342c4424384861622555cdb1155515666a0855881cf039c5844467971a119a451c8a315ed1b3e3678b0c964f2ccc58647198e322c0a590cb21160529265248b02895b12b45814b1b8db6188a258c4b116052a8658d8b028203040457b43df87be2c0a4d5caa115f9206e046881a86a700441a9479383a21e4a411c0df10451e363c68b3e8c6318c4581487d90fa26aa0d0c3490341073e24681ce8bf325442fc426984d22c221fac3f515ed18064908600829f03fc0a74a4194822be2158c05d05610abe02e82ae80d3015c0344523964e148a596c48516592d9644f8b3296c72a745b0c74904252d6e1cc87491386084a320c5010b5514ee320853a84b7096c13282f692b732d4659895b01b52d6614a830f0fa92d564f685ac88e711cc79c4b5395ee249c0b884df15a514ee58085670a7501fe044807e969f2ac4320828896973a3414c4207840e185a2e1c7a30b852d1649589e885333ddc14c4b43824e04940ef47558eaa)) (q (ReplayFast.packedGroup 6 0x1f864a787e092232e64581427984f22be2400cb9316051e465b88b028cdf08b45ce42a5854a2c222f1c66f1611114e3d18a9a87a321cc1e843dd90ea0f72215cb0d0856114a2e2cb0d0bc62efc2e2422992222c0a0f6c22903d909ce2878272847f08fc40044818f2212021a8cb9516050c361a8830c95232e5c54843e190ee0f82124c2491d592cb618587648bb7176c5864b1b803a00640c640238046007c0c64b0b96061b643bb8b9495cf01243a94a5d858a1e8c0da47738bd21dca0adca2702b524f6023893c8bfb254c2fe47538ea62bea528c77d14a10e5e36d839714ba114a56fc77515fd2aee5d08b0294ff2e84581485d956221724b9c363146124f6142879691c308142d046d1927a1b42104c8e1126e08223ccc63f0d0e25cc4d745b786821f1220acafb142a13a420a451183c22b6c5318798855f16dc28882ae94f7027c2dc42499d5e0b2c1244a1d892a0c9418049e9813e026c5178a7a8b732be425f81e70aba16e2264caf90a06167c26440dd82522bea06ccafb0efa28c42fb40d781b2037406b835893832c2418780850569262e40e87a492db21c45bd491996fe2c0a489cb030eee2b4c5ca491185d22e8c16c45b38b6627ea47bc5d911e72d1c0b648eb941e2bec02445358a6a295a28ec0890a3907b610681ec917b2e5c58147ad96021eb4366873291733a9c3868a1b0e3619fc16e88810a4222c67a08f2f137628d4451c9311d790f0e1e18afe8c67116c1ba863301120bc415a46d19a422bf457d8d0d0afe1b4243dc8e311d62c623f0c7e1132521be2a98e8486e71bac1b9482b96061b64396481b811217042ee480981120ad23e5c051160d133e29984ce8ef705e408181728df70ad4127808915bd1b7e02580748d872a0c441894c8d4f07340f246878c7e202203fc07f161916ce5e289f88ae7258c4fb8a2e8a6b1a2c57e8d231a562462284cd6902c23614415439f95ee153448a839e89d71a9c0c28afc85fb143c49d82fc857f080415f415595f62e543e581d115ee01240aa431790da1a2c69589df1ad614d418b8afe89233d0418cc521063111ce50789f887ff3c944c543ed8a12079a16ac53d05a90d4e6bb8754866f11cc79b415782ae2bea0ffc1ff0ea10c6634286fb11022e5c17542f1863222c20c8c6cd05b1063669a8d3703222bec2bf8afd031a21ba031c30b12d900b6072806300590b3e5868acf1106131a13ac91313d1098628787c6847702ac1ff421f95b6206c0f041318f360fe41f44051847a014203fc47b078901ee57b892709d216ca028c051161a2bfc03d8b9915f1014657c805115ee162c03f8aff0f7e0fc40b485e508320d04343877d020201ec24b87c507d20ba45d585cf0b92172c585839711921fcc3fa81e715a6189c26e821d13ca23ca028c0510682106424b8572822b0d84596405195762be40988e311b4201fc1f885330d0e01ec08a8aff0d9a2c0457881291a1a259c121800b1aee1a8420585a307be348c5cc8f770dae1b542b583ed0db60d0424b80ef048e11541a987d31616328474184eb1d321194792839708f20294533855310e224ec6af82e30d86038c1308f130b1a35b410f8161191a2aac3418755059e0bc43c58e390a4e194474786790cf61b7c43d8b331d4e3af475b84330dda0bd419b827513763cbc39180511c8e08ea098c11500f61a1c57c89110b462bfc36a86d7092204be43888bc822b04bc1a0807f092e2aec17b8115092e2aec17b850f15f204bc343834100f601fc3bd8aff16160e5c09880ab0f760ba4000820f15a623242ea881d0f3104c624b812f02620e3a08ac3f1022a13fc12f85328ef71dd457f438d94fe0e32343caf900f62bfc3ba8b9484e71fe413945d9858a1a1a2b9c3e907e1158e3d18b3c8a83168c2b944ab88661ba2240ca1d16890fb61f682830a65087e6bb8ae715fe12041ef821e822b125c3dd8114893b040c0f1444b8f760be21e1c54303490e6e3ba862d0bfd0e462a58330868b253c45c407b80f62b44586407b95ae01ea197c8db0939064e2b18afe830f2ac447b407b95f22b441a0807a82330ddc19781e6822b08f41a2838e80f708f45cb8b9d00f6106403f83c315ee1df42c583f113ea27c44f589e307d22aec57f87bf0a9a1dec0b48b0101e60d4c377839b022a2bdc2a6877d0b16040447984dd043a03fc31384ab089617341c8837703261fcc0c389c0822b045403e87f5023212fa08acaff15a611b42ee8115147d0e6e510839a89572bdc2c5877d023e17621e1c23d172e2e7403d841900fe0c4c1a28aff0eea0fc44fa89f113c60fa40978abb071e22d43dd80ab0002083c30b877b04be2c0412b825901e61bbc15283c309d617dc08f80ff0c420e4423688c7087a079c1bb8bad107a27020e5caff0c4e17fc09a8122815f189c5bb407b95fe1dd411e8b970f8a0a8c20c807f10e612ac43985531d322e5c151886d0d16090c11e87c51a1a09846b78d5f1ad236142a08aff0eea002c34d84191eee3b0c03f82f719420c8c192856b07e20c4c4fa89f113c60fa417c8da1025e02ac3dd8a810ef60c3430b832b160235dc792825f0e5203cc12b82591c8e119474183c309d6011405d80af0dca3c4c2fb8c8d196610cc07f86210cea1ba41c8836116ea198450d8799118e1a0c28183cf0f1e348c38d8e531cd216247528ebb146a) (ReplayFast.packedGroup 6 0x2b4c1e140ad8ca2391c3384011920e037c5818ad100222c0c22484510db62be45f18af706260be42258ac3033a2c02008cbdb01be2f944ae890700222ecc57f8b0315a200442bc84250892114422784370db607e45bd83dd14a22bdc3fe842d15be0bdc3fe830f15862f5c58082c515fa081c30b80ad009602cc137825f0ea212740b64adf95be2bea528cb03063e1ddc311449d80e21272008c01700222c0c5688449089e294457d8af912222bfa5f2cb0316122bfc1ee4bdb95f22f9457e8b0315a2241c224845117c62f6c57b87d506252f965818ad10892113c06f8af915fe24443e28afa97c72c2c57f44fb95f220fc27d81e6920f2f8c57d8b031032241c22784370db6037c57f83dd0d860a4a5f1c81f1042241c4848abb15fd2f861ee8763161113e64a584f897bf26cc1084bdd95ee165c0b84891874a2c3225dc89109752f6e36d80ab12b12b9e5738afa918b1b6c3c88afe8d3b16bc280869c918723144614bd995f6287c27085f697af02ac16c48f3814224b2149c40516120804173830b165a0a4c36f416b91e605aa5eac3770e292f4e7238b070dca15aa11bc9bb046d2f4657e8d210afe2e0a5e7c5091501010e57b859700851f8640b87e0979b0df41c2824691c30bc43ea47cb8ece0c1233ac6750cc105ce0b98afc8d3f1a7c3e5836c8deb1fd437a424991c2092243dc87b1d592f2e187844a8cab0cec32a46dd8dba391c7294bc98472005418981f709fe0bfc5e3c25f163d14964368524933f043c4cf4bc3891a124c58b4bc195ae2002398c78b0dca394c2198730975f2ac42af4bad9aee357c6d08b9e800b001434149d790e2275a5c1cd2b13bd1ece189844a86bf368454040cd86be3cda017c0cd00de00ba0dbc7b3036d2dbe568895d0af5269e552887514ed010e4d38af6805b0334021802c94572c0c3d185ac8d6f360c6cc424d941a0932358cd351a6e1ac435b8b188d5718e451586ab0d3924a656d8076914b1b14452463389d218ca475c54d0b7d22fe25f8ba28fb31f645c1464195ae2ebc494841116dd17be43e85f91479176e50789fe83b7076c2f78976896712cc57c451995f2155c4bb864082e7040c0bc8172849b23ac203824c8847122415e440d8bb62c3215cce470f1e394c36e88bf08661624752870d14361c6c75d8a3513763cbc7a08521081a0bac21185191e7a3cac78c8a171d6e0ae47504ba38eee2eb24cfc99f15f91cfe5d18afa8abf079c39f855f0e71193e58087a30ace193a4cfc41f02d50936126899e977f2bf431c886a85131e8c144442b961a11ec2154aa995522c32528c22b06160a4c0fa876b128e097c31441f183e2081a47cca5115f51a262b786910d12155c55f4277960e0d3c20f827704f915262a488f88a1b143415841fb84fe07ea4cfc40711d6093a461c8c3133d0ae671c82b8977b18b433b4bbb903228342d94bb98f4e15ba5b6cd5f05a91f263e48af8954f2b143194009955a1eac516800890bf217c58642b9954e3a3201bcb0904022db415c8037176b00d415a487b90f63aba432ca2f10c913962f384e50c652ec61e9895a8a9f0f4c2a7872e975f28bc4fb4bad8a8e0fd2058ca1501612eae20383f113fd2e9618d80490e991d1e1f8841907d114fe5a28746819714fc065402b87e200ac1f44ba389d217da47cc5e511ba23e25d0c09f013602845588118809f1b544b0804e971b252c3168a95171928de51b8afe96df1b5c51e474f968a1e5a1a5c34b16dd0f0e57f87750785154669b8d351b1636340b3874f0aa1122e2458b02973b18b42fb4b999abe197c4368aca8923059c5cc42379e5e1c7424841fb83f609520eecb030eee2b4c0ee412d825a08dc0754b9b95662a941594737852a1cda5c6c7e9136e25ea03dcaf70f7e1e1c2a68b8d00f52e662b4872f1602000c1e981e296632bf428086a306d90f4643a859d161105d64af83d0816320645c940ad816202b415a417395fa05cc5988174972b2c0c5c985a3103e208453f485596061e8c42a4b9395ae16ca42ac6cd10a914de58186db0a6e0d42452c847114a06325bfc22b17512dee4ae8a2f13fd2de617d8b778a1e226a017c043005e1e5a5abc6db0db20c1242fc95316ad181e57d885f0c0d2dc62d0800304912dbe1fc822d11592d5e54185c48e4b28fc310872502452d5611981308687077c1a1875e897307e425c4b3f961a11a419d807e91630a54584427d84fa078a337cafd145e0a9a2f0c0510cde2bea29cce8d1d4e1c3450d871b116214e22edcaa50bb62e942f046bd8c4e1af43224459942e2cfc75c40b9961a2dbc22c40b3816602e415a425d95a209744134b4d80a22bea031c23300c52d161ba8ac48da32bec07e817902ad19d643686d082c719d40b18afa94a7294c101824e9683027c04e85f315f12cf62c58549124e1794468c4e90efa16fa13ac77904e91ec60f085030f611e660458798859b0b3469a824312ce343c6868b4d1a6d0ab657b804d055905560aa8b02865f0cbc57d46bf82822d02076c6bf01d905a60b48af683231e8c0c842d585aa2bfa343c08b0d0d064e0c98afa81d303a457d477f91a22c222c6c8710b191d1e3bf8af6862f1d1c18b41cb83962bea31ac0930c692a6e5bb8afe8a6321c42984895910622524a7c0ab16a915f654a857c8ee71dcc57b451d8b8214723bdc77b15f9))) (q (q (ReplayFast.packedGroup 6 0x23940f344cd8a4a15da25cc4e10b81089e0fe82268943288c1c6896887af214c4e8419987ae2b5c0cc40a5814a277c2ac8a7116d50666436886714e232844448541161a2c1c57c88671a461e9c69088491b42328426a865f0d361b9c54084b907ae2e5c18984091c623434687804903021dd44ef8acd158e28540cc823f01562cec3ea41998ca611bc6bb86b71b1a13344068af107a61be44ad82e5191a13a42b786770392066434086a500b201c425087c8911302944ef486799421354695886710da277c2ac81811a1a2daa436cda11092357c294486790923684650884f1abe14a2427c4d51a5615645e88d0f16d5212665084d51abe090a34cc269161111263b888531a1e15fc2248d0c84d31fac54a8ae104d114f619f8c8c8a531a6429445058cbe1e5434d81610a7904e631c89af138604dc09c888f0a0913ee27d8afc8d131a3c34442e589aa0b922c4ce6b0b111f867358b3289db39ac276478f9cd22cca36ec78f0db91f2e3c78e548f171e2c36e47b18f1639523cccd9715551a0e6cb8682859b0b346b7400b859a002a121c2431ad91e561218d6e8cbf090c005416382c6197a330c1630cc11dc60b18d6a8cbb21b432e468b90da1a2a052c0a50cb919064a586408e4b1b84392461b943e186a34ec69d15f10c5e18b8b6c84fb09f458347478e7a2602396c7cb16191bce11687468dd7298c3d842d5862e0b52343c0950d0d03a60748af68dbf29bc57f46518ca22c2234fcbc1160519c65d18af687a3220c1e845758aea2c32085c1250215092e1258b028c6b19c458144bb89762bda004cacd001105d640b8174868b21cc1a24535813223ca1fecb0d16761f2a1ebcaf910da150458684091c620ff429a8a570f4e1dd439683d705d21b5c36a80ab0b3e18d41198a6d1612045231aca1515b616ca1fec86d0d16090c6b78da107fa1b9c5408d5f0a11139e273884f10921dfa317c6d70daa2b6a30dc62d0aae1fac54a897a84df249c57d841509d209ba2feca150b65170657d8775173915d656885fc8a9f357c1e04541960615043388af88a83368468789670486002c6af8d6d0d361b9c540850910da295a294c69b0a5114f654086e68a532f3c37344d5814a1a2a204cda108161024121886d0d1512e65808d750ad21ada23fc16716361b142a7447195660d92222c56715622662218cad70a81104e0fe85328813002c34d8d5f1ad90ff60058d6f0d350e9614882fa872b2c0c19fc7a31231037602880dc859307441a8410b82160cfa076c53d01d9092e3ba815c82ab2a3c57d4007800e2bdc2c58af881f72bf4162811111ed001e00386d915fd001e003849706822c1c57c85a3047a02ac5ac8b0904ba2bf41e8859b0b3e0e945c88431154a03ec2128413049611fc46c88dd000210942098053107e2bec08c83f30f362b443798154849720fc53183bb0ba60e5207dcaf9000e125c1a08b070b4608f40558b591612097457e83d10b36167c2188aa501f6001c24b8341160e2be42d1823d01562d64584825d15fa0f442cd859f074a2e445528b3107fa298c30d88450ba6092a07dcafb145e0b241a98ad101f50ff65c88aa508fe0ddc34f85d10ba622221a9c3f30f360fa207dc3a50002078420486870f3218bc07d80ff09722c245428afe85930fcc1a08497115a1e6c53a820d17c22bfa161c979093909ce2878903062608cc17d425d8f8a2d320facb0904020a5436f4007800e2be20adcadb104d03ee2388795134e2c22076cac906a5005e10089cc800f2c1c0038ad1002e08ac18980490e9a2c241ee8afe802f2bec4888afe800f167c2cd801703c211fc00083e70b462b44004895d08622a94055811515b615ec3f08b0904ba056c31a8afd052a0c3c57d820308d226a402582c311c60b2457f86d914ee13540038b0716b208fc2228bc303be0ff407d40178b821bac29d81ef0b462b442cd859f12ba10c4055857b15fa2c1c43381ef086225745688579160e20542bd8afd144e10943758009154a2ecc00b888d052a0e1c53b8b09047e016c53c8a7d15f6186c2ba80ed126e2e241398771065e233200bc0170ce22bfa00bc5a303de10c44ae8ad1160e2054055852916120c3c17f8b59088a15ec57e8afb047e077c00b801501be1dac0fa8bc690cf097457d823f1676077c44f8bc88b831bac0f785a3086202ac47f85c107ba2bfa2e0cb0914d62bbc5848ba50b822bea294c3dd15fd03b641d8a4309ce0a3c076852910ce1dc41a84575954a174c2e88574920f241c57e443188622c241ee8afe920f28bc1dd4431886202ac57c85a316b22c1a460c56503c11ff6584831b04020ad22bac8751112233c46d88d707322be43b8879f1181111e504857488632bfc1ee8431088e2c244e0820083ff261c4bd4157930e127a07dcafb01f6049417381ff02ad0d0e3cd83428f330254375879914ed00be01780fd0ea51e0e0e880ff0cce2b9a3aac7830c95170e57c8a630b85076e0ed84208ce32b44488432b9a460b3400582451ade1a6c4368acb1ad6109c540832b0dca13b47348e530f1e2dd43414651952a29a223ec87308f918d604a83e70c69125611e84951751127602680490bed120e576875515322ec2228caf90a061e9c3e4444f96021b343d184828893060457e443793da2c021e1c88d161909be3bb854d0b31081e4aa8aff098a) (ReplayFast.packedGroup 6 0x6960d2833b07ba3ddc7928349068e258c6868afb0aa63c4c0798f491c623a643478d230016328426a8d2b10da0b3434d8b010b821b1c21f8ad7159a2b1c3ae8ec31b422a043c58b071c8e15ac5718b7d0dd2286c14582a3052a3a0c5b48af91d4a1e7c2eb85d51d760ea451a88d71376240a145c22b0ad63b0c1ee8f770aa615347898e311d321a3c6918ca109aa34ac43682cd00161ddc02e8af90f3e23d42e585d70baa0f5c3dd858f19162d141ba831d12421dc405183010f2e0cdc1328af10bb20a2c1dc84a314f110fe57d843709150f5e17c89ad0626281a0d2c1a50f462be20d2c68f1a4632846868b6b15f6154c78980f31e9238c474c800b09aa34ac43682cd0d360b1402e8b011aee170436381a51d8610fc5688f771b422a043c58b071c8e15ac4cf8ae316fa3c943748a1b13961ca414a8e8316d23a9475d87ed146a19b44dd86111e6e3ce41e689c7092222941eb49cb960e15ac74c84691abe3a0c6b48b691afe3a944e58a758cda1fb221fcafb091610de2c58af8871f10b41c741a595ae2002079c497087e2b4453a8a7d01e604a40d240f3961203cc21b4a7d94ea0f8c1198a7104ba2c1a53cc361075129de06780c3098506960d28afa94eb1bcc5834a738aca0dda21fca7312ea10fa539c6f3160d29c61a083f1046607d247bc85311ed29be4298b2894db224c2c347b581f21ed2286c0c70a191f0654187c094d301245a24a5787c20452523c8170b6508de7528236944b28e40b44a23821e107c0b540bd95f60684202840916e602f43a944cb89962c322c4c7cb0b1128866af83c1139526fe49388e48fb33cdc79c89bf088227143ec4a1f9aee35fc5808b8f0f3211fc4f6cd5f0aed274604489b0939711e423f8a58834b1ddc2a681a48a733a1429c49c3818e030c472404380922b1402148f98e362da447c42e786920b9a4dcc7a300711436061837489ef143427b42bd9612080423482bc92a3254451249b19612080423482b4935f08ac58349a9913e1bba4d3c6210d0d261e2ab897a9303258c1f189f68efb0fc420389f88b7f164c3be84dd0b7d1456045808d0a2925f657b8c8b11ea0b924b4cd8d0df22bfa3f6cb091d06154c74687ec9233125c07941c383862c0a481c3370c2124065b4856a91f33a944e5831891ef35fc23c42379d76286c51a823691e7080412c48eb96620462474cb030b460f7a319cda115fa2bec0c0824510a62e6423c42b7857a26a415b8af701120c743bb85b480e31df4319405982fa016403847b19c721ec2472c77711d5238e23487288de70d0437948cd94e6078245fcb030db21e420facb0908d20c2c0fa400f801e1d9c07b485b917e2bda427caed08fe148a293ce3b0a4d0aee3d182ba8cc319842bb8021139d20862b58b06811f023c583465d8cba13b240dc0a710b51ff60f1834f00891e4e2ac8bd11a1d011618980448d07348442745898b1219767238e4e8b4f20845234413971e2ce415c425384fe104a0fec27f03fa094a029cafd0f4e014a110c0ff0c5a11a4110457583fa18a2265cad10995156632e89df0ab229c4292416b82d62bf223ccd5f08f22bfa275cd2316d511e652c86830ad235dc2bb442d84562c1a211c6cd12f910261158b0688032c24100846913810fee559847b13610dfe5cb84970bb50c464dc855705db0ddc2a586a88387001c55a41bf88ea11e447640d595fe101457d837d0eea15d40df80d5000e057206ac40514ce2bec507839b01aa1dd43168b0d12960df41b186db0f261ca414a8b09152a22b20dfc40515f618b45078775093a0e6c4a583fb08020dfc1c0836f06fa0d8c189842d0db2115c23a8479160e0c44115879703862a545848295022e012c5cb834f175613ac0df860f145e2bd20e1c36306fa10b436c845707e2252c2028afb141e2acc533839b01aa18b41bf831303862e5c5b386f1016e2b4c0a687f5028e2be423b897b13720ddc21141c3885a0fc42028afb141e2c1c189862d0eea1274115879704fe391c71884090ad61b9420083fb06c60df436c845708f20dfc23a83110386299c1cd80d5120209240718e9908f62acc3668d771eee34344b3836f1e6e3d2408b872916123a0c15184330dd21ff41768ec31b42328405285c115022b8c5b48ea505323aec7468a350cda0ce452c85a71e4a2e3458e45a79afe2294429877116d6323469188f90b62169a3fec2a31296283c583822b01aa18b418987fd0dae1b544a580b7147a2b4c17d87e315f2143c4bd89b910891ff64fe8a2117262b042128ad305f62bf40f4826703ae06241c3810902d915d63168b0d0aea2a0c36c888d10ea206c3fe442d880a299c57d8a0f073603543ba894b06c61e4c4668ad115062c1c21683d11299233657d862d022e2c2454a88ad8396041c120c1e70aae09023c9caef15f1011602287968d4b2bf435287930421228e752870d1436228c75088b9146a3cdc79c86731392285c5b88eb691132be465088f50f1121b64ef88b3014919ce196867287cf0f9c20642f1861e0bc2433cb0515ed0bc617883e490932be431a8afe906b15dc4598660901f109420c89fe8f27260c4c486468dcf157441a46b3943e203a1ecc52307b11aa65848a950c3119de46d86a90d6512e657d8a1f097114564a2877d0a290e6e1cd8afa8287050c3c945c18f2a05822a0c21311d2)) (q (ReplayFast.packedGroup 6 0x10fe5848f250c22110419b8601108101c65868afb09d226fc584829508d21ca41a38349086e13a44df8b0900e2080221bc7bb16b10e767bb8f1313761844792841f083a0e740b54413961a11a459543d78eee0d4457c43b9941a13144fc43758fe6232a149c77715a20c7c311400b80162c345688a5081e708c43b540738616080407f82bd14be01cc314400b80162e5c3bb835115f103c6525852e804f357c6b4400b80161e8c57c402583d211b457c400b8d1e348c0058ca109aa34ac43682cd0d3638c42e086c71aee2c040138ec3004a03cc7a48e99058a01745838e470ad61b941498b091d06154c21986e901e22b447bb8da115022b8c5b48ea51d7628d419c83b90302288c3f6866d06ea1ddc36f43b985262c2401287770dbe2bea1bacd0f16d623da078ce991c8e1a3c691800b19421354695886d059a1a6c71885c10d8e2c1c2b586e505263a0c2198b090aa61ba458080271d8600940798f49058a01741ba818114460f747bb80f11a1e2dac429813d15c62da47528ebb146a0ce43f686330cd90dd6012829316121ddc36f8afa827b35dc6bf89ed0f3103c64a58b09152a15343bb8a0f0c5a120437885db088e203c39081d501f604f43118957073225140788a6485272c1c1158777063e2be42e581a505262b44583822b052a0c2c580802515f6283c3168367840211a406c83630e510a4e583822b15f2172c18f877709162bec0d2c295061608042348ba5154e1d32093ca83112903fe10084690095009e2cb877714b5009601287a315f100960138f1301e61a3c6918ca109aa34ac43681270526009420282d7160d009600582cd0d3638c465084d50b821b1c7428f490eee2bec68680ff1eee3684540878b08662c2414a830b13623b0c19d8f2506920d1c7428e311d322c1c723856b0faa08ac57187bb006a00dc5b48c8b113e0d6c75280251e6e1e5c14281a485af2c2414a830b0faa08ac01b4255968a0952149c7770b2e296a0d2c70d143614e4308866d137628d475d8ead1d5e092447380990d8a145c18b415996120c6c04289b0824f009c5848469024e0a4c1158b06824f2c040138b0908d22bec14a87290c6a2be207fc00702b902f63e8890080c3296423f8478804f009c3d18af8804f2c1c2b58e47017a154c78980f31e9238c474c868f1a46002c65084d51a5621b4166869b058a01745808d770b821b1c3728027080a04940938a231b421a7c7928a811d860f74571822b070e3ddc5be89750dd2286c07581590e51009e7238b070ad61a3c691800b19421354695886d059a1a6c71885c10d8e1b946bb85531e2603cc7a48e9915f634345b580ff06763c941ee8f77004e0b5c76182951d0610cc6d086e91502286c57180cb16d235fc75288531d762c6c3628a35079e1872013c0ff06760f747bb8347017a01846868afb1c8e2c1c2b5868f1a46002c65084d51a5621b4166869b1c62170436386e51aee2c042a9854d1e2603cc7a48e990eee009c3bb859714b5009e761843704562be447a85cb0bae17541eb80271b421eec3b38a81191604041ba8b9b15c61dc405188c916fa35fc3fa86e908da286c2b280cb14da211207fc68f1a4632846868b6b15f6391c583856b00161354695886d059a1a6c71885c10d8e1b9405e85531e2603cc7a48e9907ba3ddc07f82d71d860a5474184331b421ba45408a1b15c62da47528ebb146a26ec2b88f19142e3adc7508e8d063a19b207fcf77194213542e08d7716022c1c2b58e470aa615347898e311d321bbc39484691abe3a0c6b48433143e1ba45718b691d4a3aec17a80ff1d8608ac4ba8af90b960f5c0138da1034a272a18ecd7714422c0216bc7770b2e296a0d2c1ed0e5903fe2a687770b2e21c448a89c30c91033671c8588817b02f43d18af8817b069420285531e2603cc7a48e311d321a3c691800b19421354695886d059a1a6c2e086c7017a2b5c568875d1d863ddc6d08a810f1603fc19d8f25160e391c2b5822b15c62be45be85cb0dd2289450d80cc82b32be42e58a25019b033410086111d06056215ccd7f019503fe02e868f1942348c26a8d2b10da3a640798f490aa606945808d77017a2b4456b8ec31b421704540800b059a1a6c71886c70f163ddc0c08f13058a2c1c723856b133e08ac5718b7d0dd2286c075872916760a543b480cb15f2322c6bf88f50f12214a075c4691abe0f04065cf251d063c4c74c8ae316d23a9475d87ed146a266c4dd8e4f0c2238e479b8f3914b20f344e38490817b1a3c691800b19421354695886d059a1a6c71885c10d8e35dc58081a5080a06042a9854d1e2603cc7a48e99058a1ddc02e831d1a1e2dac4298d7f07ba2c1c723856b133e1b9479280cb1d8610dc11580bd160e08ac02e82c50d1e2c044cf8f251aee06046508d2309aa34ac4368b6b10a635fc00582cd0d3638c42e086c71e262cec14a876901d63a0c57c8c8b0cd6143416b88f5062e1e6449e83cf057102f607f8af90b9629a451281fd019a0d9c1008735017a3a0c0e3866b082503fe7bb85531e2638c474c86ef0e5211a46af85dd1d0615dc07f84330f321cd43748a1b0771032e2cb8871122a270c57c85d5019610ec539858c87733a0c7928f131d322b8c5b48ea51d761fb451a899b1376393c3088e390c0a059c59c431d886e122a145c0eb167506960d287a315f1) (ReplayFast.packedGroup 6 0x2a045718b7d15f63ddc14a8d7716023b0c7898117068e0d245e58c8b05de1dc46bf80610cda1e3c59785390e1a154c45d42238186033c063877715f629dc3228407095e1c0410080bb0a7d07f61158af9164a143c14a830b0eee1d342028b9b034a2e9408b8ac505ae171c0b888931142233a021c54d008507562cb8ad70451074e56b800b0b2e08a2039c0731611062e36c8ad50d85056e56b8228828f1a042ff413d90a604f2005c027160e051c0288afb00161b64586814f847a125c2db414780161b3458480270db22c3448c8b00827f235407cc1d3122d01b66bf8060804f0174162868f00161b6c36c86cd1602009c586894308f6043c01c833b08ae11842328067960e107c115816d00ce01b413b834f064a0c8c11183b1162e28ec105818b03c50316584884d0616080440485b4804f002c3ac86d70daa03140138115014626fc2e58af8804f002c062875b0daa1b5c56d85b3004e2c1c36c8b0d141a1d6402e8af90b962c2414a884d10a2106c25d8159164503160138b0700161b6458686cd16021d643ad86d70daa1b6c34782c50eee017411580c5090a04fc0f480a3080a068457c854d1676172c2c68a6908b612f451281fd0f2e07dc0ef86bb0f760994040816b02061ff2062cb070ad6002c6d08ca109aa1a3c6918d2b10da1b342e08a810a0a2f4c7238e3115c62df40138f251e921b647bb87590eb61b5c36a8777018a343c5b586330cda1e3c07c85530dda2be42e5858d1d86051c7418e8d1d4e3aec51a83390ce6285c75b8e991d41051e583822b0db2069458640f980162c1c11586d9161a1d643bb8b0915f2172c0d240c5804e2c1c005875b0eee111c0a7854d0456002c36c8b0d0d9a2c043ac875b0daa1b6c34782c50eee017420281a1018a08ac00586d9161a1d643bb81a50b962be2062caf90f561e7c2e58a2514d2080c0fb80c501f221e41b081e9017e028c0ef89f708b612f405384250f2e02040a3816a829f2c1c36c8759027d051e081834e818b235c46d80c4827f2c24586822b087e0692013c00b1b42328426a868f1a4634ac43686cd0b822a042828bd31c8e2c1c7928f490db23ddc586875b0dae1b5457d802712c6252c2428bc51e2602fc4fd8407142a284c718856b04562b8c0fa8b7d0a9a154c09f8e8316d21bb457c87ab0f3e172c2c685bf1d86248450d83370e360c647a08f2f137628d475d8e991d49009e57d800b0eb61b5c36a815b15f6002c3ad86d50eee009c584814f129228a42398a0f0c5a2a545698361028e06120a7cb070ad6002c6d08ca109aa1a3c6918d2b10da1b342e08a810a0a2f4c7238e3115c62df40138e8316d22c242a986ed0a9a2bec3ad8f251e921b647bb86d70daa3c4c0a780bf0b6627dc50981d515f21e7c2e5858d0b7e3b0c4908a1b066e1c6c18c8f411e5e26ec51a8ebb1d323a920a7c00b004e2c2457d875b088e1b543bb8ad306c21fd457c87ab0f3e175c2ea83a70752235c062413f880e285400586d9161a08ac0fa854d1412284c3bb830b05c212bc0a78af9027e1eac2e585d70baa0e642df889307510616188897a81f32c242a6861f0e2a248428d40c58732146c3fb891c804f2bec005875b088e2c1c11586d9161a1b343478777052a0c2c01389491452248c2ed8473141e0ac45698ac503aa05341cd850b027e110c15785d70baa061410080c5090228c2062c79701fe0d3a013cafb00161d6c2238b070456009c2a680c5017e16cc4fb8a1303aa2be43cf85cb0bae17541cc85bf11260ea2062c20106162bec00587590eb61b541b08af90f561e7c2e585d70baa120451888e511420ea2013c2010616002c36c8b0d052a2c1c57d875b04561d643bb89b10112128c742800b1b422bec3478d23194234345b586cd160235dc26a8d2b10da1b645868295004e35fc030866d1d1a0c2c4d88089160e15ac72385c1150238c45718b69040214145e98b7d0eb608ac7bb87590eee1fd457c85cb0bae03e412780c50a7d128e56980bf0b661df425780c5087e14fa0c2c205030a1b22240c4070f1a0e641d4447f837e0f1221fc5cb15f103e67898afb1e4a3d24203877d175629dc5ca814d1d8622e479c8441130603e220dcb0908d21014100830b057a03fc115838d069e1284023825887af2c24493820315c221fa1cec85102e10a4e4cd87e084d31af457d407191721554451400b87ae368456b8ec30eba2b1c5668b9705263ddc5868e47160e002c74c8ca10d1e348c26a8d2b10da0b1402e8af90f3e172c3d185d7160235dc2e0850515022f4c0388181144609a457c87a316022c1c005829307ae2e5c56b875d0b9601c45868295073a08fc5ac80a708250e7602e82c50d1e2be43d18b01160e3a640058e4705260f5c5cb8ad7159a2b1c3ae879f0b96368465084d51a4634ac43685c1150214145e98071030235dc47a8ec30eee322c33883f50f1215344298e851afe10cc23c87d112023a941ce877707ea15340448b0d052a11a43948369056a0c2a1cec70d11ea348c645878903021354695886d10a635fc23c8b0d052a2c1c5118f251eee3c4c48c84690fb2286c7a48729073a14e44b18a350f523aec291887b1a1e196420d882e84d32c24741854d124e154c4e18269137e10cc46886e91e26343c50d8b6b10a635fc23c87d112023a9475d8a35137610fc7a4823d0b6d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c1ee801d0d9a2c0423d833b08ae1194583822b083e15343bb805d00ce07640eb826f11da1dbc1d88a3b04f610bc168817f0f2e095c562820304d22f52033c6cd160211ec150829f02ee2c1c20f86cd160201745a18afb00ce07640eb815f11da09bc3b783b1036905de583822b083e043c36d805d0072019c0bb8afb02fa05e414582df04f90e8e493847b0a9a0cec08b82b316760c9c1b2841506f506d651d842e80cf1b34580810f0db601740dd81b5007210d4033850315a60e8c1bb861907521f742e6892d0d810e8e3a5862709a10cde00587770b5907560ea858b15f107560ea800b16021b343bb85ac83ab2c2414a801d08f6075436c841c84df2c1c11588ed127d075614a801d08f60754003841c83ab002c3bb85ac803b00742c58af8806b2cec159401d803a002c58086cd066d0076005801d0eee16a200ec035003a2c1c005877700ba05d41ee8b0d044609bc1d1823f0b5a2b4c05181d5137e2be42e685c7034204f45cd88c90792029c3dd8b23102a1b3c4d483d7041d0f2658387d506250e8e0058035003a1ddc0ba8b530b5909be3bb800b006a088c00e89271386153457d8415079223441bb85ad0e062be413785cd0b8e065c3f983a31736232a1e6c7e712f50e9e5b5851286eb2ca423c4035806a162c57c4035801600d45cb822886bb02b474642f19a5621b201ac0350b221b5c00587770b5903865808ab101c10b5e348841109e10abe568892880832b4442f4035806a162c57c403585ae0abc17886db16121b6458682951736045c1a48347003a002c3bb8b0715f210dc0208b090db61b645868117160e081401a42f185ae1b5400e86db16121b640778adb161a0a545cd811706920d1c4b182af0eee2bec1e48415142a209c32c87030df21c0453b8acd158e2c1c1ae84e906ea2d7c57c82f1116a0fd43c285eb10250dd65e583f515f217ac2f4881286bb15041158bcb06b9031642880c486cf027c42d404196120a54592830b057a26c42878261011214341fa848903ce171c1ba403596120a541008405061608ac07f89b105560d3c01a804104b10d764338af8866f1ddc2d642e19e4a1684220885685af002c3bb89750b590abe005859715ae08a211bcad7177507f636c8b0c803b07f4584801d07ba2c320e9c6e9019a08da00ec777001600742d4858b15f103766bb88f6803b037400e41858c761ce206ec0dd0b162be206ec00b1541007600e858b15f103563b888b310a5007600e82a303fa2c243bb8b0107ba2c1c7238185152a291474c822b01ba3d246d081d30626035409e8afb141e18b449182af01b1074e65084d515f22c1c2b58e4703fa2c242a983dd1aee153474181d31d8638c43bb850d12fa1cbc43685c10a0a2a043728ae308662da437482991d1a19b452c8d7f1abe35a2157c5b110fd061665084d515f23a642b58f7703fa2c242a98d771602153474181d31d8638c4792800b0eee3c4c6d080dd1e9206140cc86e508661ba450d813d15f6343405285c104ee2a0479b8f390196271c1e680451afe22941e788530ade13aa0c2c4d50ad608ac7188f250a1a25f44368277079e1104142835d0bca1d3a022c22b050a011209ec23f1675037606e86f281d713542e0813d03022bec6868771143d02ee3f18184803b1ddc00580eb1b4216b40fe8b09160e3284005877703a615341158af9055e1f1c4a586891a4623d4583822b03fa2c241ee877700162c04111854d1736007428689c3135a029c05d80a9113e2f34394401d83fa2c242a98e83160e15ac72384d50cbe34ac43687950d3638c42e086c70dca10cc5408ae316d21bb474c8ea51d76074c7618a3506720f747bb8d7716021ddc16b8a2903020b846bf8337045611e452c878907a6059c0e48c8b003a1ff219bc14f0cda3d243f642d78aae1b5454a894b15a60d843fa83450fc6290c3da862b13b625ea075cb011942135457c8b070ad608ac72381fd16120f747bb85530eee002c1118d770a9a3a0c0e98ec31c623c4c5cd8e991b4216b415885c10a0a2a0437284330dd2286c16b850d138626b405380a9113e17843948f4901d50b5e0e98b01160e08ac57c8ca105623a64005877703fa2c242a682af0f8e13542b58e470aa63a0c7618e311e4a0b5c0fe8b09160e03747a48e991942135457c856b0456391c2a98e8303a63b0c7188f2500161f1c220827710da34ac4be8d230626140c22086d51d32135432f85531aee3b0c7928ad306c20004521880d0d42102c37284330dd2286c30889bb146a3aec7528b6915c62a042e080a510da34344be812508950b5e22086f305ad0b866af8d6885af3d2413b42b1814a21b4686897d034210141898a3903ee112a157c50f0b9a0c0417b8ae484ef17042828a810e6107f60fe800b04ee07f41578b970c622be213bcb0d15a21b343bb82770ed90abe14a830b03a60abc05587d5160d0abe0fe800b154107f60fe858b15f109de2c58af883fb002c3bb81fd161a1b64568876c84471b6c2d641fd8eee002c2d48777001616b436c8b0103fa24647a441fd960e08ac0e982ab0eee002c2d686d90db60c2c13b81fd044509de58381d300162c9413087770b5a1b6436d81fd08822c1c1158af911ea368414a8b0106163c9457d8277141e18b41b34277960e15ac723822b1942135468680a50a0a1b94718879502c2) (ReplayFast.packedGroup 6 0x1b6402040bf95f618b454a87fb0db622b2041c4e30ab101de544818c80232c1c0088afb14ce028c04186db15ee2be403b819f0a6e18d456b80bf15f6283c3ba862d0ff62a5410388ac817f2c245ac82950152104a03bcaf9160e2bdc0088afb14ce028c50787750c5a17fc3fd8b01086205bc5ac8b09152a01dc1f084c50d6604dc1bb8b09152a18b41f084c50d662c043ba8a9b02ca02fc43c81b4817f13143ba821f0e4a11da03bcafb0eea283c31687fb01ed0046583814f010602fc0ce819f160e2bdc068823f070e042c584841300222b4403b410b95ee2c1c04180bf033e06740858815047e0e1c17b876716a201741ee8b230f722f1c27f410b81a22b5c5dd40d1960e2bdc06880eb161103465838af7010602fc0ce819f045e08fc1c38b5107ba10143dc8a38817f2bdc1898b0716022be43d180830db603445848295021602fc57c410b96b22c94055850f1562159c0a48b130fe6232c47382bc81a32c043d1844f0bf2252c36d8a9501a20c4c1158b010f46113c024812712da05fa068c0d1035e159c0708a0d02ea1ccc1208a630e0e28aa061c3d31532256c3c44083810607540d98b010342030c57b810b160e08fc1a3816a83ab2bec3ba862d141e1fec07b40c383662c040618b0701060f740d08af7045608fc0248387179a11520d9caf70216020c0618af9160e034411f81b303420d1c0b541b395ee020c061810b15f22c1c06881a1160e020c0618af704560f7411f8049070e2f3422a40d19562159c3d185f90d9a002411580490626113c399873b02fe034406784fd028e11b43fa847d16f20e643bc816e82ff03844028405154505ae189838702ed042e08580d1019e2be40a380c315ae168c438800904521e7c2ea843b11ae236c1cc893504e9051e5138a0517bd049e27e81270bde0d12085c10b15f1049e43e8b868217030c56b85a304521e7c2ea8009129624ec43883e10b462a541d482e311ae236c1bb8557126a18ac2b2897b113a242a07bcafb0eea18b450781470216299a061c0f70186033c0938afb16122bdc04180eb160d052615d8af8824f283c09341298046256a07bc08301ee2bec3ba862d15f6283c0a385f70217028c27b82ac81ef2bdc0418b0901d62c1a077ca0f172903ae024831b04022e945ae856c817f02fc58040c795aa244205fc5a315ae0642041c1491d8604a408580ef1c8e2c1c5068f49191a2bdc2a983dd0106031c06780c3104232d469b812715f6343c11f855915f2328428081af05de348c2fc817d1aee03ac7418e991b420c5c19585230fa21ba43d489011695020e57c8af7021603bc583814902520f740b581e902fa252c50680bf13f22b1c045808309e2289c51684250972060416b8d231e9201740d981a116762e6c1598da101ee32847418c8d0d1634ac4ef85050b822a045e984331aee28b42a98ec3152a391c583894b15ee3a64374817f129632d45a085cd0b8e25dc464857d101505fe3c480dd0fa2240414c8e8d0f52148c687862d0c361acc2a588dd0aba261432888cb064205fa0d9cb01089e1b3455887a30ace193c58987ad10c220120d7c4fd14ad05fe28788b482fb1b3c0538b5882d72be40ba8ad30fd62a544a58a0d14ae1894304856512f626244c68377048211dc115855d10f2075a0a4c0ef15ae2eea094cb0901de2c1c57b814915ee05ac58480ef160e2d64053830f052a08fc4a5805d02521b3c0d0889f0db22a0c568881503be22d42bd894d0ec6222c494826d0c4a182407d8a9e82932bec0588b59052a02ac054824b029105be366894e82532c042fc86cf055e020c094416b81de08da0a4cb09022e11a43678369138103be0778b0700a2053c57d41298d9a2b442fc87c081ef06bc0d9816a81df05f45808af716120a545838af9047a0c3c02e80f71612062c07740f796b20b6c50e80ab014e02a407b8b0915a203ba07bc357047a10641ef814902520b4c07b816e82932bec31a80ee81ef0fdc0a4846302f603dc23a852c82fb2c2457b8b0715f21b340be818b01dd05f65ac80ab14561dd40a78afa824f1dd45de410b95ee28340938b0108f605f454a87eb12960cec193873702fe2c040858b0682ff2bec3ba862d0d6629dc188410b82160cec11f8aa915a207aa0bec127160211ec584833b0e6d049e5068af70d9a0cec0938a950fd605fc08b81d505420a8c2f1817d0676049c0bf8117152a28344b881d903aa2bdc0858387047e2c1a0eccafb0eea29dc0ec417d82fa042c1c3823f160d05f657d87750c5a1acc53b894f0bfe2f64500813711b205943bf817d089a087c28781ef0b06205458341d997b213142a1817d11b20cc20eac12703b2049c0bf80b9070a042c0ea8b0683b32bec58381b595ee1b343ba894f036a1f5418941d7970a0bda0eacaf7061a1eec0da87d5062506d64b68af882ff2b444a986d2824f0cec3668af716120a5408b830f15a2049c56187d5160d05f62a18877123505e656b858c82ef10b4225415f95ae08a2033c0670b162be2033c1d5003a0f7419b86db0d9a1b5436b8b0100ce249c08a89c303d20e8a033cb07003a0cdc3668b0108f61b5c36d81d507ba153400587770676045c15983270fa60d9457c800900ce031c06780c3138613f4286892115a6121409e87f515f608a453b864513c21be431e864b113a1fdc54e847c80cf)) (q (ReplayFast.packedGroup 6 0x1e7c2e48241084209c430940b588da2be2059c0b3141a013458380eb161102ce584804d160e03ac0078041009a00b40f28af903f203cc0728b0701be01245848295061e02cc4d880ff080a02ec5a380b502a209e607e834e81e701345848b0701e603aa10aca2f13fd081e3ba835081e70104026802d01ca2c2414a8b0701be0c3c40c82ff047e06845848295061e01240ac80bb113e077c12f80f283f31dd411741e580822c2414a830f009a2c1c11f80e5005a1a545688a61014e104a0e5c23103c9049605e8b3481cb0104026802d01ca049456b81cb01560bcc57c8531025d072e007894b024a2b5c3788b0701ca0f74016804d0082072c0e8c22b00920c4c09e81cf080a07441274125809a2c1c0078041005a252c09281f913f22834115812e83f3003c020804d005a252c09286f1160e03941ee81cb062627e4203824d03f212345b381d083f308fc0d0838e83a308ac024831304a208fc0858bcd005e0da43b381cd08fd072e4a58a0d13f104be0d0810b0f7504960208695009a2c1c11f80e507ba00b409280a7166e04f40d0889f0f7622d440a8729070a185c12f8b1e824b01040268695047e06841c740e5801e01345848b0701ca081c07540f7820608fc3b38283050208ac2128229058a1dec0b681bb024a099c0e28bc3042903960268b07161203dc07540b3814e08fc5848295061e0684234889f0f7620540f881f90166012c15a875101c903de007894b01ee28344fc40f781ee029c583804d008200b4584823f052a1a54568841281ef2c1c0268b0901d6003c0208b09160e2d644a58499141a27e2016cb010bf2072c57c83e101ee037c2f78adb160e091c053816f03a21dd401640f796021b342b387a30e661cec3a0800f001217e4020834503522c1c53188b7002203dc148831304560bec56b8393025d091e18985f90082091c24c8b6705fe06cc287846d0fea226a123c7a300222de41d287f514c5072e58085f90d9a01345848af90f46159c39981cb048e2b5c2d18905147a03542b080490e12253c14e4247809a2c2457c81cb160e09e40758b010d9a159c3d1873301560104584829501be2ac4327844f048e143c17b8499032109e60268af900822c2414a81cb01be2c1c58086cd0ace1e8c3998ab10c9e113c18782ff0a1e03ac123c5f90d9a252c506881702a6170c38587070aae0f340f341cb809a2c2458380eb15f2003c0208b09039612644a58a0d13f1072e00781a91602159c3d180090082004407b804100222c045838295061e2d6417e82788353252c5028a2713f903de58080ab02de1de407b417d95ae068a0aecad11615051616289b8818729640618478817f10cc37640bb880a23ca026c00f15f6283c4a5804d15ae2e4c38b8909103e29fa026c00f12962bec5338a0f07361dd431687fb0082057454a804d09320dfc2d980b715f22bbc56987e312f604dc4c1837708f901360ae800f160e2bec5338a0f017634344b38041159a051465080a50f2a2bec50787750c5a1fec4a581cb009a2a544a58afb141e1dd431686cd051501360b0822b1d3215ac0cc8e311aee02fc1ee8f770aa63b0c533804d1e9201145e681c91abe35a46d08d7f150229647238bd315c619b45be878f0dd23a9475d8a35067205f43f6847b0ca902ee2d980b712962bec50780410eea18b43fd80bf07ba2a540be828b0daa2b4c1b080ba82fb05f45ac414592962bec50780410eea18b43fd80bf07ba2a541cd817517b21fac30d86b315a623742a581a9136a1c840a285070b7619442ce817d815205f20e5ca950c5a1dd458086cd15620b4c120864f15f105760078b0715f6299c0268a0f0eea18b43fd804102ba12642d9822b016e2be45778911045e1b6c56987f5029a2c2418781fb052a011410080ff057a078c123820503ae12240e5415d80822c2414a830f160e2bec3ba87d5014e02a4055816f02ba104c58041cb956611da068ca630ac5003e00784970081003e00783410081003e00782af160d003e57d800f00a22c1a007c04116122bec06882990a3a062c187829508d20ad40fc8389001e10dc58341078ff6041c0e581e681a3034424b804081a303445838051055e2bea068cb0116122c1c57c87a305ae24ec2d182791542034216bc041061e1e8c11e829514d60c04055833f01a20a42169c09f07210046033801085a30b14114426f84de38e215dca8b12f509e657c85a304f10abe0a78040806b00d458641a387c2068c2c642ad95ee24545ee4299961a0a54471428b8ff622b213ec4eb01b909ee00e87a484eb24942fa426f9abe2e7a06ac6cd0f461d82036c68b1a56020c3c480d500d909a63f484d2846f207c55d423186060d3a117c3510c5e16ca03bc8470d8a01da10fcad711d1081e56b8bba83d72bb43d441d995ee162c04e836683af0df41b1845683ab255425341b585de20d20d9c08b011a2c820d1c6d50d3d05fe0e6875282cb284c56385b282a7298c51541499a460e9a094c7c3093215c2016caf715f601241898405021601bc5a1802c824f08c408540af8eea026405080ae80b30d3c02c81e28217012420281f7048d03de3d681a30b79023e6bf87710252214a017cafb15ee0c4c024842d005d00b657d8af70626012420281530f7600b200dcd8d0a6a362a00cc0190036023a072c0b501c903460088041961a) (ReplayFast.packedGroup 6 0x3ddc57c85531d862dfc55c82fb0a1e035c3e9845708ca00e40078f131d863a64016855300820cec1ee82991d0601640cc8b070ad62be47bb8d5f00a23d24650805b1a1a391c37284330dd2286c28780a51ad21354121850910f2011471887f9041602bc0e38d771afe2e3c5718b691d4a3aec51a89bb02523c6450b8eb71d423a343368da114b100e61d683af06b2041c3b787f5015e00e2083c3af06b20ec43b781c1020a250a06dc10f075e0dac1b883590a6600e4140876e81af02946b484d5048614242b5841f033238c423d800f06763c4c3b3835f1b42243c3c58af104fe097c21983ad1c8e1ba41da8ae31436036c5b48ea51d7628d44dd81291e32285c75b8ea11d1a19b452c8bad0a7a058a02dc22b06260cec18281ed033a112a02cc04100b62bec0d080d716ce016458381ec80b31eec57d8041005a2c1c11f83dd16ce068423d833b0ece077c22b808108c2107c2498b6715f6073c19d83130456012420282ff064605ec02c8ba704be06b4217838302fe2f0a06bc04100b62bec23d833b005a0f74583841f027a08fc394872d0472054a02cc049076a0ecc06b805880b700b457c8a15160e014402d849903f1016e0168af907ba0104583841f08f60cec02d833b07ba0a640898b0700a228543ba817508f6002443c829f027a064c19781a3020e07a42cf881d09b61d9c1b282a5023226544ce89fc820f0f842428a3f14ad016e182872900b606740cf881502a61eea02dc02d15f20f740208b07083e11ec19d83050e521f54470819d033e0c2440a82f7064a016c11f815307f9016e19d8b570dde0f7414c8113160e014420f8a150eea0f840ba800903260cbc083833b07ba1ca4232845d16ae2c1c20f877507c2043c1d783b106e21dbc186872d03d2016c2428a570c42269c0aa818902d9041e5d387f9041a1cb40f4848514ae00f43108a3f146e10f408385f7131e268444b849f105227f20d1c9a3134a11da0a9c20d10d20dc41d64113942a1dd45638274820b1dd4366821702a503ce3b786a6815f1dd43d18567089a232446d88d7155e1c9c05783770ffe16bc2618a0914261fdc147875481df343c2ac40e18eee1b542a2404196021b3457c85670f461ccc3a1844f01c2208401683dd1eee1934691853b008206042b48d7507c2154c761800f1e263a645838e47029e3d2407780ab129e368419f868b19421dd41958c8d1abe343c12286e9048614246b4852514362a044e985770fa22bb43d4878f1d4a3aec51a89bb02523c6450b8eb71d423a3c56e833514ae2b6c4ad84db020a2a4417040ef96022c1c55886cd0a76159c079849916ce06cc1b0846d07560c4c07740f396022c1c3668b01156214ec2b387a3062608ac3ea8b7905f621e43fa8a63022503be115850f05fd02ce5638779142217d2020cb0115f61dd40b78af910aa159c3d186cd005a0c4c58387d5045621e417d850f089e14ec55880e110ba1fd42e18118805b003c01680b315f22c2414a840100822bec0778b01016a3c946bb8d5f1a1a259c121877514e23d2418780ff040206647188e851d863c4c6d0820712223ddc5838045045615ac3028ca1014a14246b48a811afe1e2c2198e4715c62da445c8e8d0cda29645788969039214cc20387fa81df1b341034041840211a45d28405008101c678980708167003c5838b09005a2be40598afb047e039658482950836100444f40b38eea28540598b011222246411740b588d20a5419d804c81671b34561885516b10136488853700fd00b6583802d0d2a2c2414a800f047e2d64053889f0835010617388fe805b1a54584829515f61dd40088b59160d00465688695014e02a40b784131601003e008802d001e2b5c0d18af8801f004401683dd009a010405980b5160e2be400784b1045604bc0d3400f801e010402680b3016a2c1c34a822b062604f40978a60804f1e9c260400f805a02d40078b0715f200442c58009009a0c4c2a68a95129606a41a28027016a010402680b3160e08ac0978041160e1a5402680b3062604f43ea402793f2244c1148a0b049a1e7c0138203073208742d880eb09a5037e0d0810b03bd02d60078041009a02cc01683dd00221ddc5068699160e0a5411f8af9045e1a545ac80a7082502ce008802d0eee2c04366894f160e08ac079402d96122c1c02680eb001e00b40088af90eee2834117402d809a2c1c11f804116120a5418780110eee1a545688ad70faa029c0b784131601004600780e50166004405a8041009a00b406f812f001e0104026802d01de283c58380e50166004405a83dd03a103be0598af9001e03945838011016a0f7406f8041009a00b40f280ef025e07420f2c00f01ca02cc00880b50082013401680df025e2c1c0598011001e039405a8041009a00b44a5821507ba037c0d3c049062608fc09e81a1008a042c3cb8bcd080a0bfc3b381df04fe093c13382650102078c3a8837907120da4081860f08ae069c0b640f3848e2be205aca95129628340ba87eb103a2b4c05a80910c4a25440ff8b14802302cc0268b07047e039406f8041005a1a545638acd15ae278400880f3025e1a545838ad7009a00b4020823f03420e3a0a8c2e513bd03ce06f8041152a252c0ba87eb103a2b4c05a81ef0c4a15944a8838712f626244c682f7136626d428788c9071e02ac57c84b30aba))) (q (q (ReplayFast.packedGroup 6 0xe343e6875280b32c1c115403d89321b343d181b30e322bbc24288cd0e0e2d3a013cb691d4a3aec51a8673142e3adc7508e8d133609bc72740118082004457d8b07027a08fc0d08313071e05ac45a80a7068e13fc12f81a108122c7c0fb87b280233a6401c8f25005a0f747bb804115f20f842a98ec3001e3c4c3ba8b0700a23d240088e31008a0c4c0cc822b0ad6328426a803d052a21e409e8e831a1a029402c80270daa258410b89a70b82348c6d08b6b1502391c3c58ae300b610cc5b486c50dd23a9406e8a1b14e9009e0078f13005a2be401c8f250eea2c1c0288f49002238c40228313045615ac65084d5007a21e414a8e83008204f468680a500b2066474c83dd1eee154c7618e470dca10cc3748a1b00ce1fd402d809901361b1401386cd129e2de2013cd770b82009c6bf8da11502032a033c00f1e263b0c74c802d0aa600f414a8e83160e00442b581991c8e1b9421986e914362be401c8f250eea01447a48e31008a0c4c1158ca109aa21e4020813d1a1a029402c83dd1eee00242368a63015e1b1426c88c700ce282450989e101a2368465084d5014a17046bb8e831d323c94789827715023cdc79c80cb138a35fc147885308a213aa033c6c50136135468680a50f2a181c6918b6b10a6368408284271aee287c15c40278be6328405288530ee22dac6468d230b16019c013405b801e3c4c74c85530ad6110402d8da104ed02be74c85531e26110402d8da104ed016e36687a30ace2ac43a381850231016674c83dd1eee154c761809711ba15741e783a90a1e0bec7238da102de09da01ecb070022328426a856b045606641898e31005a01447a487751d3200e41ee8f7715f201042a98ec3001e3c4c3ea82b11b42029c054816f0b82104c6bb8a811d061e2c2198d5f0dd235a450d8d7f1c8e032a008cb070eea3a640208a1500b200f40d0823f167632840088b07008200f411f8b3b15f200b4028804d194213540ba810503023a641f08097013e2d0459e872f191a0b944ef85c1015e010401e8b0700b208fc59d82f71942135457c802d02ea04140c08b41167a323417289df0b82025c04f872f0aba0144026850f1d32132402d40af890a295c56989a700b50046008862105ee0c4c24e87b3080a0d1c0fb84ff04be0962008c00f0eea010411f8b3b15f200b4028804d00223a0c26a8175020a35dc6d081811e9200e479283dd1eee0f842a98ec31e26295c2888adb04f606bc2818e47191a11046918d2b13be17042828a8117a610cc3748a1b0c2226ec51a8ebb1d4a02f40618d7f1abe35a202dcd230f12016a008c01116b100f602c8a15005a2c1c02887750072010457c8ec3001e00f414a8879053e02bc0898a150eea002404e809711ba152c2ae82a507522a342878937016a07bc31089610f7617dc2c1877f105a19642f88745163102d62ae854b11ba28540ba877507c2295c28884e10b9a17dc3878584815f02bc31085650bee139a057ce831a1a259c0898a1502ea01447a487751d323c941ee8f7700120f842a98f1314ae144427081af0a06391c08f81e70882046469188210ab21f945d08a9d059a14943bf85c1123e357c6d0849b1ad22ca42948a8100c21b9405e8433166900f602c802d022628540ba8b0700a23d243ba80391e4a2be4004804107c2003c789803d1a1a259c5838ca1014a1e5401681751d322be41f08097013e2d0459e872f191a1dc41778427015e1b544b089a71a462be402d8206815f34344b38b0700b20bdc65080a50f2a2d040168af9167a32343b8842705de025c04f872f0aba143c0ba80511d320f8452b8adb099217f4691805a807b02bc045862112c2159451f803d0bee0cbc0f387f30fca20cc420815713f902be68682f7194202942878967142a05d43ba8e9907c2295c28884e1035e140c08f81e71a461fcc5b5889b015e0d241a387b2815f17046bb882102ea0f8428881af0882391c1ee8f770aa63b0c14c8e831abe06646b486e51b42287c6bf843300c2049202dce47194200b40288f490eea00e41ee8f7700822be42a98ec3001e3c4c18981990ad61f543728da1020a00445408d771d0601b421980bd0dd23a946af8a1b0fda20d40f54059960e08aa026ca1503f100e6020847b067600b41ee8059062600e457d81a100921014204810b0f2e093c0268b670d762c1c20f823f04be1d9c1d6837108ad013602c804100722bec204810b067600b41ee83fd047e2c1a01cc05903320c4c7188e99005a0f74020800f1abe11ec19d8f7715f2154c7618f130072126424b848d16ce215429b80b51e922c1c0f68da1009a35dc741841f008a08ac2b5846101b632845d384d50416090c0e386b715021e2c21986e91436391c5718b691d4a3aec51a89bb0f863c6450b8eb71d423a343368a591afe35a40528d0d0342012435d825f0f2d00e601683dd00822c1c02d813d001e010401683dd00b22c1c02d829f1abe328426a824300a23d241158045083e0cec14c8e830eea06647188e9908f63ddc2a98ec31e26343405285091ad200e40548da102de1d9c5408d770fa6115c3c58d7f08ca10cc3748a1b01b62e9c10581c714b203347528ebb146a26ec0948f19142e3adc750866d1d1900e66868041005a0f7402c8b0700b60a7c43c8ca100a23d241158045083e0cec14c8e8306263a646af810f08f6) (ReplayFast.packedGroup 6 0x8040ac89af01de227c07181f481df2734071c4071729037e38f80d1076e3c92065cf190195036e196871c81af0cb479840d193761c72065c9bb1e6103267538ebc818f3a9437b40c38cbe1a6a05ecf770cfd02d67bb8684815f3ddc44040998fb22bda043c6f503c1021624288cc81070c4458440778b2a169a03ac8d70ced004e009881a80e30f9c586406782ba2c0a02dc2071605016607f8b0880af031c58140558f022c0a026c0910d0d010610f8b02807f145457b403b92322c3201cc423160500b60088162804f1a545304015817a2c1a008c5590ee100060008b0d15f205740008b0d07ba2b4436c895d160e00444248aa515f21f5c1648b09061e08ac02484050402032412c82790ea500460008b0d15a21b6457c820715f500060088da1005a2be40208497160e3d245b380391e4a0f747bb85531d86003c7898e99009a38c41898199045615ac65084d5004e0164013802d15f201040088499092e2c1c0268ca109aa15ac1158199062638c474c8da11e92124c5b3848d00723c941ee8f770aa63b0c0078f1308d203ac57d8d0d10aa14dc10380a50b821b54540878b1c8e2b8c5be86e9143600040098015014e020413580850d76086421a82bf0a1e1c6c46f831907523d044398f2f095a26ec6918a3516d63aec752878f00aa19b2000c00f093203ac57d82071aee343405285371b423d241ee8f77007619b4000816714b235fc6af8d68800303ac68680a515f6081c10084691b420f74000834900ea0f142038ab3007e257c23e82150b0209f201fc6d51a1a029457d8da1095a348c5b5831c800303ac68680a515f6081c6d080570002257c0ef8017007e101c0fd8215031a09f202bc6d5014a368456984ad03d2348c44f81df16d607c401e403b801e3c4c74c85530ad606647188da109aa03ac68680a50b822a043c58e4715c62df43748a1b0daa35dc24c8afb0a6e1dd410084690f1e3a940388ebb1d1e28d456e89bb1e5e1c8c18c8f411e6e3ce41e38219088227241e589c701c6021c36282bf11be00ec16080570ede06e40de8ab30872042423e8ad3095a07a426c8d2303be148c1078c8d08ee1534449859880b33a0c02c823f009204bc08580df0f2e1d9c0408af11c8e086437284330dd2286c38d83191e823cbc4dd8a351d763a945b48ae31502357c12186b70a1235dc42a80ee80b3328426a856b033238c46d084971e9212641ee8f770aa63b0c57d8d0d10aa02942e08e4715022b8c3728b7d16d21ba47528a1b1d7628d44dd86731e5e285c3918eb706323a847a08e8d0432110433680210d8a03745b582ef1a460fac646405580ee037201ec18d01b9009e0168af90082004424c8497160e013465084d50ad608ac0cc8313001e01147188e991b423d245b380391e4a0f747bb83e10aa63b0c7898097168223742ae83cf0392015400980150d76143c05783a9191a21cc172803d010635dc2e08a810f1601640758e830866391c3748ae31436009a02cc1991c621e2c2b58da107ba3ddc2a98d0d0ee235fc52c8e390f9619743748a1b0e360c647a08f2f137628d475d8ea50cda1e3a02ac041001e00b457c8011160e0134022809703920f3c650822b033238c474c80391e4a0f747bb8f1300b60104007802d15f2004424b8b07009a011404b81c9079e328426a856b045606647188e991b423d242498b67091a00e479283dd1eee154c7618f1301d601546868855014a35dc2e08a810f1601646bf8a591c721f2c32e86e914361c6c18c8f411e5e26ec51a8ebb1d4a19b43c7405b9d06016c11f80de80b713546d084971e92154c7618afb1a1a21540528d770b8201645408d7f0f16296421981d280b302946af8d68809b3a640088da1005a2be40208499092e2c1c7a48b6700723c941ee8f7707c2154c761800f1e2605d40268afb1a1e03bc0c08967007a170454085051c8e2f4c02c8e99013a025c0f9809f1682019c05a405981323a0c21986e914360164053819f0102030c3e880dd19422dac6918a2f095a2c544ee4059801e3c4c761802d0aa62be4008849709320134687896701de36841f08175007a14142e08a8117a6026474184330dd2286c02c8d77005a2be402080110932125c5838afb047e003c0d081df113e391c0c080ef1a1e36847a4849316ce0f747bb85531d860c4c0fb805b09fe2c7c6af8ca102ce097c6b482ff1afe02ac52c83df0fa205243db40c39e26086425b88f881332be4008802d07c205d40208b0700b22d9c06180a7033e020404c40c3801e010457c8011092e12640268b67160e0164249848d00ab11a41878afb0342012402d80bb010e0a0414182bf058e015402b817b01e623b2057c09f012e027405740b5802a1cbc57c8011092e12640268d0f12ce03bc6d0802d07c205d401e85050b822a040208b0715f62f4c72380591aee003c0d08f4916ce00e41ee8f770aa63b0c78983130ad61aec6af8ca10a1e35a46bf8a590fa22df43748a1b01323a0c3db8aed036a3234057c58b003a16e204cc00f092e12640268afb080a01241898015007a2d9c2348085040202ec1aa82bf04fe0a141a78aef045e12843a880fd0da21b544188851087226043a98a630dd6073407b406783e62be40088497093201340208b0715f6003c0d0849300b72bec11f81df113e012420281f7163e0a04141834f01fa)) (q (ReplayFast.packedGroup 6 0x1ddc54a81c1118209620abcb09152a09a209ec51b0d562cec09e40f181e22bda071c0d701c503c607884ba82070d3c00784390719003e580834f0206003c0dd40c799161a2c07785c115021ec4282878b1d0a35dc42587db0486031c10f81551436025c51a83cf005e2c6c1ec8156818f3a1474c8b69018e286c3ed821f02aa3a8410c8a35059609e20e8caf70616083a014c46904fe00a414d8bb503a109fe01b8765164d083e1158a30803f007c107427d867610aa13dc48f15f9042e517894b0215083614980c7043e286c742871b0aa60832079c155146a031c7508a1b030603ca13cca19045f08bc13c412995f2179409442799e2600ba10ecf25043909de7898238831b06343ed41bd9612154c7418699037a08ba13aca35005d03d607a8a4284e3212c4018a350422169450c80df1d4202f43ed82eb003202bc1e781fe84df1f6c401826b9d4228d4135402f8196037c05e802f05b909ae50c82119e2608420e3c93d15e215d40e3425995ee0a5c45742118196037c05e82eb005f02bc0ff802f076e3c9441c40f381a2032c079418f8ba609620a9c4f517020a9a073cb0902020ddc57b87870a9a1ef4503865b06f6187c33186690bd617a425f80e702322a4c546818f0422054a12cc5d10751093619d8364848f19e4057868d01ae07fa03ac3770d5e01d2122c8c5052a22fc59f421795c6212c14980c7041e286c742871b0aa6085a080caf70f0e0402107c7db04860554107421f85261f6c1218155043d08de5818ad715f6069c11b895514fd08de5818ad715f6069c11b86f08463283411842079e7a081a121ce9903d909061158af70cb6098418a8300841f286c107423f94360872107c71b041d08e65718b6910060bd438d80bd05d602bc0ff85a5146a23c47618ea115ae1f6c6d1896e846b2da410e422783e22da44018a3506721a5c3ed8ea114322ba438f80bd044e0baa10fca1b146a087a118c81913f108be574871f017a0b74113c0af095207fa106c803017a28d410682dc843f169406880f3816a07fc079421d8e36085e401820f817a28d4175820d8b4a038e0ff80ae803f0b540768e3b0519004e00f810301c50036006801280af1a2c02b80fe84171a0c26a82f0805f3d0c01742079e8614aa05acf41016907fe7a0802e83f33c6439541f19c761f2a05ecf490179031e5be80c683db13b406341eb8866031a0f2cb7d0dd1077e5be86ec8023004421341d390a6109a056c0ad1d1d0586366816082ef0c4c0bb402d8cc200b20d9c91b0365058e0b18b0283a32d945864085940602120bfcab102fd02e623480b8839b1e6c1a541c58b2a25fa0cbc19715ed07065848a950d6900866af8d0f0ab235a457d802115fd06f671887de82cf059c24883590416089a0dcc7e30d51066e57b89270739065669a8d37032a066a0dac31f15ed04961158307024906ce5298618835f08d459641a795f61e1c514419789ba1ef2077c0ef01fd041e0838b0c805b2bf4691802c83272bb46af81519a462bf457b8af911ea0542016c181099900866458af7005a00841ba415d9aee322c2ac8af719422bac008815c832300446bf418d81ba212a0c4caeb01b906160c08afa83072864437815682ff1b3439e863b051105f657e8c8b0d16348c02b811f15ee2be447a8ca1089235fc6d08a5882f7139457b416f96122bdc2a689270eee034c1bb8587097e08243b981970fe61f94243851b10c6127a0afcb090732057a0b6c55115d905ae57685510a4500b61ba857f0aa2343c01641638eee164c4c5800b0b51058655886430f42157a0afc51b0c29008665a8cb30042180c4e7415d9afe00120adcadb13160ee20abc67b08b1055649880c882a72ab458c41519916328408f88348293223c29f413d97360462061c2430185041665a8cb30a2e182c0824047850a011a097c4850af504a62ae8416824b0c8c17d40bb92820452023c0470175047e645888915ed044e1fd82b281af3c6c06b410b941e27fa084c2330555041e56884c6820b183424340ff8d161e4a07bc2cd02c1039679b860506b6297a071c8ed0462060a06acb0d11062b3c4ae840c81031f8c4c3406f8c5a283c120402d805a296202bc0f70ab100be7a48520801f071411840018002003c02b802f001e2c1c028814f15f5015e58683bf12b900be007800115f225b42d18ad70626015c07284050092049c07183dd081206840e7812f00de1e5c583817d050608fc09e828103be1d9c04087fd020600bc02b800f00022be44b680e5080a0c4c02480e3081201bc56b8b07027a049c11f8767025e06840ef80810ffa040c10280090b4621c40828b9502b603fc5098a090f3e29741cc8990805f00bc06a81cd02be06fc1628035037607145e1410580022be456b805a81cb003c0008af907c224ec2d1887115f6002407286d5147a242c0b28b931412056c486893b0b4621c43cf80f907320414422847d118e2b4a082c51b16b62c6207fc3e10b4621c449d86d5121628f4559883b0232231c569848508fa227404340e580022be457d8ad700b5015e0008af90b462b5c0c88b00801f015c0078afb0002038c583823f01c9038e58686d9059d015e00080e300ae2be207bc8b3170503ce05782dc81df0294459815081c72c240008af901c600ec2188b0081c7000457c8b09161a0a5400780b115ae) (ReplayFast.packedGroup 6 0x2be465088f501de1704540878b01be3c4c74c84ab143603a406f8f131d86322c345801b1b422c0c584800309be38c42058ca115ee2be447a80ef0b822a043c585531d062c1c00c83151d3212ac50d822b0ad62c041ee81c71c8e2b8c5b48803146a084450c8ea10fb62eb4425401980322c2406f8f1319161a2c00d8da11606000c26f8e310816328457b8af911ea03bc2e08a810f16164c0f48b07045615ac58083dd0aa615347418ec30eee00fc069855b15f6343c220840503022bac06e80cd017e286c0108767118a357c0fb8d231d3203b4267852715e21f6c08240219d8600d474c847b0439006658480a310f2037c7898c8b0d16006c6d08b030006137c718840b19422bdc57c88f501de1704540878b0012164c58083dd0aa63a0c7618afd1a42030c51784b108a2231408f80a101361fcc56385eb0bd20acc2438e9908f60fec2558f2513de286c4428021019a391c00c40a381be3c4c645868b003636845818b090006137c718840b19422bdc57c88f501de1704540878b160e15ac6bb8b0107ba154c7418ec31d3212ac50d80e901be3c4c7618c8b0d16006c6d08b031612000c26f8e310816328457b8af911ea03bc2e08a810f16154c7418b0701460c5474c84ab143608ac2b58b0107ba071c7238ae316d2200c51a821114323a843ed8bad109503a657d8d0d15d606447238061019a212c13740a381d2037c7898c8b0d16006c6d08b031612000c26f8e310816328457b8af911ea03bc2e08a810f16164c0f48b070ad62c041ee85530a9a3a0c761803f02e22bec68780a303022bac06e80cd017e286c0898af71612161c2f5854d0ee61ddc2ad80d3001212c43d388c5158e04f40af86ab04b1044e691806d0a4e1f6c54b8a350422286474c8ea081d3037c7898c8b0d16006c6d08b031612000c26f8e310816328457b8af911ea03bc2e08a810f1600242c983dd0aa63a0c7618afd1a42030c51784b108a2140c050809b013e21ac4d58ac70bd6046474c8a9d14aa12ac20786b11436343c18b80cd1c8e006206fcb0315f20024584800315ee164c0f48b0704562c041ee8da11296069c0748879176e037c073831512560c0474c850f031a1e9c46284c90252146401a847b118503a60018af7034e2c2454a894b15f22c0c2c981e9160e2c041ee8da1148a030c06b83151d32063422888c5097e00d423d886481cf2c2454a8b0300122bdc2c9854d0eee161c0b880d30ab6055c26984bf016e155c4bc81a90b662b1c5b1888e81bf252c57c8af715fa030c51788c50fe626dc08940d79606002457b8593161215342c38171096a1fc405b88db0b6606a4563888e81872be457b859315fa28bc3d38503177e1302040c1b91611015e57d895f152a03a4507862d0101006e6af80c280072c1c2b58b0316120f742a98af71d063684761877719161a2c57c8ca111ea162c1f080ef0b821414540801b172e0f7c57e8d23023e061436e8057022a38c406680bf1c8e212c3ed8a97146a0ce406f8da119161a2c6508af715f223d407785c115023a0c581858b00362e5c1ef8afd1a46047c0c28b0907c21ddc02b81151c6203342a98b070ad60d840f08e4710961f6c54b85050dba02fc7618a35067235dc2a68a95148a1f8c35488df1d3212a4741856b1c62391c42587db16062c241ee85531d862bdc75081bd14323c9406d80bd1abe0b740a880af03fe035c346867915ba2bb4397800302cd037e789802f14323a64750406d9aee064a02bc6d506a1006e6d08c8b0d16328457b8af911ea03bc2e08a810a0a2c0c584858b00122c1c2b583dd0aa63a0c761877701be015c789801b0aca1b541a88791158e348c0b7811f1c621e2c0c280cd017e286c723884b0fb62a5c51a821114323a64750401b9d323684645868b19422bdc57c88f501de1704540850516062c241f081151c621e2c1b080571e26037c583856b1aee2c041ee85531d063b0c2558a1b1c8e2b8c5b48803146a084450c8ea10fb6212c0368c8b19422bdc57c88f501de2c0c2c58da1145e039c6bb801b0a9e2962073c1891916328457b8af911ea03bc6bb8b0102ba343c11580e7062a071c52c8d5f0781062657d8d0d0afe0622036cd23023e01b20c9cafb1a1e0604291418581de35dc580806d80da061406e405795ee2c0c584821b16122a5406f8b0716062be41f0848515ee162c004854d1b421ddc1b081e103761f8c18a892b0d5223740c98af715f2162c584854d09621e9c2b7805683273a640c68afb141e18b419e897a831b348c08f856b1d06322c3458ca115ee2be447a80ef0b822a0434c8e311c8e2b8c5b484a904562c045818b0907ba154c0c081c701ba100c082cc8b0d16328457b8af911ea03bc2e08a810a0a38c43c580bf1aee3b0c4018a3506723a8450c80db017a0bac05781ff01ae1a3433c819315b9037e583856b1b42322c3458ca115ee2be447a80ef0b822a042828b0316120f84242858b07ba154c2a68e831d861ddc57e8d2109621e9c2a2811f0ade1b545698361022a3a64718878b0956015c7898a1b1c8e2b8c5b48803146a084450c8ea10fb6212c06e857f1a1e057457d405796122a541a287e313c21aa404183db06ed006602b8803146a3c4c6458af70422169450c80df1d4202f417580af03fe3ce41e78105163600643c4818c83772bdc2c58b090a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c0e8816907de17ac2e785c9114224ac09f403f90963c4c14980c6806f2bdc57c88f51916003c6868d771942064457d8b011b422bac030868b0ab217045408e310f622c0c00f8b97160e15ac723884b0006006c249848d00263c4c28286dd04960a543bb89d5167e3c9476183cf1d320832009c22b15ee1ddc57d89d50496080414a830b034e18b45078a6715760364562838106de075c0fd879708ea0a1400981e303e6015c02c400f8006006c234801f16060a5457b800f02c600d4014400f9606000c00f8b07001e2bdc57c801b04560c2c20282010eee069412b874d158a11a4100848d09262e5c14a830b15ee1ddc11489d5058a173c2e4810300b205c44508893075100a65818b9715ee291c0ee400f95ee2c0c00f8b970036003c0b181d503b9003e581801f172e2be400d8b07000612342498af7061608ac3a68ac50402101412b82870eee06942f385ed0bd217ac2f2896b07be0024580829504522754162800f0aae252c57b8a9502e2201445488a1125618ac4bd8a05126a03e4014400f80b201cc007875102e611d40df813b039500a63a486b8803f006c6bb8b0100060a541858da115ee2c0c3bb8c8b0d162c1c4a381b515f2328428788f5001203bc2e085051502007c789820108d2012c01b8003052a2c1c4a3850f16062bdc00d801f16020c2c57c802905320cec00e8a411e4a08ac023846904023c4c6d08c8b0d16328447a80ef0b822a0428280091d3206d42b58ec30eee28bc7238bd31a46047c0c287d100da076404c817b00f609240ef823e806f2c04001830b052a2be4014829912c611a458181b515ee1ddc01b8035007e27f201bcb0300362bdc00f8b0100062c1c18582950faa2be4014829906760074792834712c606842028f131b42322c3458ca111ea03bc2e08a810a0a002474c89470a1e06d4115856b1aee3b0c3bb8e31035e071c3a681a5006e1e2c3b38ac50bca17ac2f38e47173601fc0b88441042e24ac449817d01ea1aac09c404b95f634341258aeb03220a64030833b0dba0074520804b082a05ec3df85b913620af43f988e7041202241f28843107a24bc42c404b80062c0c0da8afb04960a6419d8f2508d23a6457c8295045615ac7618e31013608041858f371e7203941ad89c713921e74025409b9c8e085a036c0031d862bdc58187771c62069410b85e515e500d657b877703360312014c06715ed007e0018b0715f208ac5818b01003e028c0018b0715ee2be418582950036251c58187d5003e143c58081a105320cec00e80ad00060a5458389470a1e2c0c57b801b1d8606d418587d51d3200d45808af9003e0a6419d801d14823c940d084690402391c6d08c8b0d16328447a80ef0b822a045178d23023e06143e88a270a0a2f4c4a580090ad61ddc56389d910f6079401481d9131605ec2ab809b1d0a26c4113808900da0f94433862d10860aea014c299068e1014100822b052a0c2c57b81af034a18a401487670bca17ac2f381db111e0a1c54a880507322e6c5b040ad960606d400f822b15ee294411486d50dae056c03f40a395f6299c1858af7040225cc14c40a1868a11b204dc94b152a0f84587811480f7322c3458af711ea03bc2e08a810fa22da41498e850d2e01ec036407f880a08041858af70eee1d340d28029158a17240b888a111260e8201acb0300062c1c0da801b16020a541858af70eee00d456381a100fe00fc4b2407f836a2be400f8299068e0cec20282011296002418582950faa251c1158af70eee06bc3a681a50c52147c0148767158a17942f585e703b60a1c1338a95100a2e6c0b88abf10ca228408d811d01f6084c0a38466807f20cc417817113a216d201acda119161a2c0018b0719422bdc57c88f501de170454085051d86006c58181b51d322f4c723801f129615ac58083df0bb6348c08f818500da1f4434b829303da00d47188add015a05547508299146a060c19d83331e4a08ba01ac94b0af100861498e3115ba02b4079401f95ee2b44585401b9b42322c34580ff0b822a042828d21003634342928afd15f615fc06e86dd160628bc6bb8b0100060a547618af70eee2be46508b070cd623d445f858b0f4e151446283eb1662054c2b5884f128e07c4130844103ce007c4a580b9173627a200fcf1308d209145cd8a331e4a221c06088990dfa3a146c68d5f16d2007a00dcb0704562c0c57e8a2f1602000c14a8af70eee2be400488bf0b160f7c3d38545118a2e5c56389470a1e09841008469048a10145cd82b3146613ec3f980c107f606ac38289bd0291000e57b8003072a2be200cc6cd15ee1ddc4f3400395ee2c0c001859300322e5c645868b0036368458484df1c62102c583856b07ba154c7418ec315f2328447a83df01de2bf469185c1023e2a040c2878b019a02fc0108f131436391c42587db152e28d40178a191d323a82010cec31b422c1c1158003160600645cb8b670926123457b87770b2616a457c8ca107be322c6918afd11ea047c0c28e831612154c345801b09be38c420580ef0b822a043c580cd017e27542b583dd034e008418a8035058a2c0423d810f0676051403f800f070a18a201acf251c8e212c3ed8a97146a0ccc74c81bc80432c2406b8bb701cd0066645868b003636845818b090006137c718840b160e15ac6bb8b0107ba154c7418ec315ee) (ReplayFast.packedGroup 6 0x193200bcb03033238c40008d2115fa368400b80270626021c583856b04562be465087a70d06003c01788bd15a21f541808b0d014e02a474c83250646154c72386e500be2c0c0cc8b070ad6005c0138313010e08ac01788bd06021f540558e470dca154c2878e990152029c5688b0d000232843418afd15f21e9c7618e311a4236843ba8b310112194c7928d7701ee2a0457181e500d2011420981c7113e0f3c7418d5f007e0f044a5827680d3154c74c8ca115fa2c0c57c87a716622b4458688bd011e27bc44f803e80bf2bec687804916d6104c09381c7113e10140e78e8300be1ca422f872d147206542558bcd06e2357c79281d31e263cdc5378a81047100be58180011a42009c1898b0704563284007868315fa2be43d3856b010e3b0c00b81991c62368411484b10156323417f8e990a1e0f742a98e470dca008457d8d0f01d62dac0088e83150212ac5718b69100628d419c80991e2600bc50c8ea10fb6212c002817f0fde01a204cc5531606066457c800115fa1e9c114859f1c8e1b9474c84ab1c6236846908ca1001e1a0c2588c8d1a1e2dac0088a8115c62da44018ec3146a0ce457d83dd082212a425683610fea2174002884b0fb6357c750802d14322b7406d8679017a1a34071805880432c0c0cc856b00022bf43d382290b36167c2428e470dca00241ee82151d3212c464686831c6234846d0857f009e2cc401b80390216284c223836106ee21146bb80f71e26063c54e8a81008a0db42fd8ae3079e199468680310a46212c010408f9a42003c3418afd145e2c0c6d08afb1a1a15fc3ba84f916d6074c3298a810062104c7418042811311ec581877500022bf457c87a704460aca043c027002e2c0c0008afd010e0224581800115fa005c013808704660c4c24b830105f2143c05380a915f20d5c1ef89f1160e00fc57d804907f2094412d81270261022658686d912b22be201fc6ef15fa2c0c57c87a7145e013c598846f0cde2d5c1cb884501820d8401f84fa810f08cc1898b0301560be445e8497161a21d42d5407f9606000457e804115f1011e5b4884b008d016617588bd05b9001658180011a42343c6508b6b0d062bec57e8da10009009e581800115fa010457c401796122c1c0758016800b35dc0024017810e2c1c1158af916120c6c581800115fa2bec31a8b0d009e005c581800115fa01fc0438b0704562be457d8a2f0c6a2c2418d810b09f222f4013800d0152104a00bc15900b2005c04488bd0faa02a42094089945e12b44af8baa810f2c0c0008afd00822be203fcb0900762c0c0008afd160e2c2403f8af90f4e08b418d808701d62bea043cb030eea20ac11d88bd05f101fe581800115fa010457c407b89ae2bf203bc69700e715ac3ed406d95622bf4477856706520d843a3899880873c4c36e84ab008501a60b087f3113501861b0807c80af2bf43d388ea80ab186416181b2802f11a44cb8017113d012e57e86a30cad011e3ed8ea114323a8478981eb0192286c13a402d9aee00b45808d2115fa05b424140319aee2c046908afb1a1a00c45b580608087286c789801504e1008e07f8d2115fa1e24021401f9a422bf4016816a800b007c002401183a60044011881112b5010e0c888ab0cf900b66908b6b0cea2d04016401f803e204433e403f8aba132201bcafd145e054a01acf131042110411a40318d06348457e8afb1a1a15fc5b5867c8053154c54b401f994202940478af8803b2c2457b84bf168a006200dc471023100661bb81b2801f082c166400395fe2bdc581800315ae003c2cb80188027025c53d400f8006035457b8b030eee2b5c580859700262bec4ea80b1001e2c1c115801f0db21b5436b8a3d0b6605942038a090036080423482950616297c0e88b3f12d60ab407882b700b21bec0fa81e311f623f42b98b8b040a2bf4516801d038a2b4c3fa8af915ee179c4478489153a234a00fc00315ee2c0c56b880080372c0c0018ad7147a16cc504816515ee165c3bb8b090a9a2454438839f13ae24e4499815f02820152009c00301aa2bdc581877715ae165c4ea800f080a006c36a86d7147a16cc583822b003e08042348295061600d402387650e9a004c56280fd071a0ab415b88370716227c4d88a2f00d200c457e82d10779007e00d8b0300061b5436b8af7161205e457c401b80062bdc5818ad71001004e2028af70eee004c021824e801f2c0c001800f15ee2c0c0018597046e2be45808b0315ee000c3208afd01aa101456b894b0462062c2cb877713aa26bc00d86d50dae28f42c685b3161225e4100829506162cfc043824f003a01da00dcad715ee1ddc1a84013916201ca007caf715ae114c57c400395ee000c586806715f1000e57b8003072a2be2001cb0315ee000c2c58af88007000c234801f00360a540078b0315ee058c01a8028801f2bdc57c88f51916003c6868d771942064457d8b011b422bac030868b0ab21704540801f1c8e1f445818b97160e15ac1ef8d230006092c14a877713aa2cfc792848d0926006c7618e31002600fc5818003003e2e5c0078afb15ee2be43bb8229006e065c26e88a11126116c2e785c9075100de57c800f15f6040457b854d1606000c00f8b9709161b5c36a8b07045608a4100830b0eee2aec24283610fea111c02584070f1a00dc14286bf04a9012e57b854d0456)) (q (ReplayFast.packedGroup 6 0xc013814f0045002e56b801b117a008c57b8b250052143c1308afd0016004a00ecaf70eee151c57c80e11612027c04b809d15ee2be42f2801d08a20d82014caf7063e2c94287812880372c0c00d8029005e2bf2014c023004e053c001401b800627ac4f880291612009c45e8023045a2bdc1a087c515fa2c0c3bb801b00560a7c15081cd00622d52015cafd0852000c1a088bd15ee1bbc31b875b16ae0e5c41f401b96062bdc4ba802916120ddc001822d117a009c01183410f8a2bdc57e803705462adc01582030e2a2be457b88c5003500de001822d117a00a4584802700460d043e28afd15ee2c0c3bb86531602079c4f886ef006e151457c403796ae0e5c06040318c72000c5178757157e04dc09981230eb60aa2017caf715f2162c5dc40299606000c57b8ad115f20e5401d8b00804f22f40178027005e000c57b88bd004600a456b8b028053042459280ab0a1e0984094801315fa002c581402780522bec5818af91612000c57b80510b162bf41f88026805f000c4fa89f113c600bc00189e315ee2bec3c38023044217dc39f8ac500c500be5848af915ee2bec3c3802f15fa00dc4f98791110a2c0c0f386d500c22b4a017c00300a22c0a014cad71605009e5818af7161215343c380230a8a152437e809f012e02745848003045a1e9c00e82a30481008e5868af700ce2be2009caf7013a004a010cb0300022bf40208af8802f1a5c00b40199c8e005200bc2930ad500460f2856a801f2c0c00b80111606000457e800f0c9a2be2008cb0d0db22234083400f804e0124581800115fa28bc583856b002e0664718807f1d860c4c1158b6705460a5457c8ca116123a0c3d3800f1606005c03f829516122c1c57c800115fa1e9c14f82a105462d9c1158313004e012451783f90dfe0944101802f015602a43dd83df0ece07bc4f889f5132611b403d81110685003e0088405008a1e5c0e3825314720a1c101800f160e08ac2028a3904060c4c0248797050e0044581800115fa2be43d38e83161228bc208894b152a00642548b0300022bf4208855307ba32843418af90f4e3a64583822b06263b0c2b581991c6234846d080ab0b16298c17d8c8d0fea143c7238b790dce1b9407b84ab15022b8c5b48803146a0ce40108a9512962bf45178153009601ba010cd0f000a212c3ed8ea11432036c6af80bd005a016456e82468033008457e8af90f4e2c242288bbf114e0062010c0a113c20084041897b0c560062007c00f160e0a1c5818af907c2000457e87a704560c4c51780ab0b16167c17d8c8d090a143c72380291d863c4c2a98e9916060664583856b0dca12ac50d822b06260bec2878ac707ba0004650868315f2002457e87a7145e38c46908da10fea264c5bc86e713c235dc07b8a8115c62da44018a350422286475087db1096001452c815300ae008c54e86a50bf500a653184ef157a159403c400f80420f3c00786d512c2159402685ad06ee1c4c3888618801f3c4c2a98b0307ba348400786831d322bf46d080291e26154c58183dd1d322bf46908da10eea194c6bb80f715021e2c2558a1b1c8e2b8c5b48803146a084450c8ea10fb6212c52c8d5f078100a66878b6b1c8e1b942558a1b006200e4408817f01ba074c4258a810fb60334014826a80731fd478985531d320ddc01c847d01ee2a045718b69100628d410880d1143202f475080590fb602bc42581ff01ba169435683ff093d00c62a983dd15fa1e9c74c8a2f1a4211b4036807b177e03dc1bb8a8103462b8c7928035008607cc01e402195f22bf428088a70f910066176880480232c242a98b0307ba00046908ca1001e1a0c57c83e115fa1e9c7418e99160e08ac1898ec30ad606647188da109620f7c64680ab0b3e0bec242850f042a008404c84071a1e391c00c8b6b0dca12b400887f515022de45718005008d00be11582fb04ce0994096835716a900665848afd145e2c0c36a863f0aca01341dd85df0c8e1c4438980cf0031009e58180011a4234344b38afd15f615fc5c182cd009e28bc5838017033238c46d0802715ae2b4476182a3052a2be46508e9916123a0c3d3815307c2012c5b5855306ee074c540878b095600e46bb8031019a200c51a8339007e2c0c0008afd15f22c2457d8a2f02a61e9c025803906ee3a0c6508b0715ae08ac7618ad113e20fc4022802f16122c0c3ba862d152a01bc2a58054805f0f3c0e48f130aa63a647188b03033236840008d211a1a259c57e8afb0afe2e0c1668b6b03a62a043c584ab143635dc01880cd100628d4068802f15da357c2bb403f808a0f3c0e4803f16122bec533894b09f22a5403780b70a9602040f0403f9e2603440178aed1abe15da013cafb160e005c581800115fa009c03f8ec3062608ac5b3829515f2328458483df004202ac52640398f4e1b343218ba1175d00be74c8e310a4e0d747508a19019602d402c80af040e07e43468add0cf1009e00b802705460d04583822d16062bec3ba800115fa070c01c804f145e0c4c5b38295005e2c0c0008afd00822be2017caf90f4e054c02d83df095a012c29b80ab04e61fd44af83770fa6125409288450dce0ea40c78ab300a610d434981b708ae0d9403e87dd09e611944f2861900d60d34380849c804f005c14a8b08803f343c58180011b42357c00f4017802e2c0c0008afd15f2) (ReplayFast.packedGroup 5 0x200c5a08a35007e007c02140179a1e2bec02a85531d3200847618da1160e2c04001819f1abe00b400b8697100628d401f802900963a0c14a803b16b1010e0238028805700ac1a38436800f003c19d847b0086001c13e404380a20c9c48d818f0e2216b2020caff001e01540ba8af9145e2774256403d80022bfa011cb03007a003c57f401d80aa00742658b02803b00740108afe803b2c0c3d08049160e190c517805500060c4c1158af9008a22f42b3805900ae2be42b38ab100060c4c3d08a2f00aa010c0208b7900461fd400e81e1010a280c0908b4e80af0c0403282f900ae1fd43f981e1010a280c5a7869d0156043420b404595f20114045808d095a2bfa02ccaf90ace1e842cf850309920e94020806480af143c44d4045960e000c57c831316061e840248a2f00aa12144fb805703c2052c02c80ab05d2012402b81e115f22c0c517848513ee052c0a6821503621e845178055030e226c5d08ab1001224dc23e88db008a201a02cc22b16f22d9c5bb82fe80af2c0c0248485042a101c097800f145e27dc0018af90c86025437080851492208c1a888250362199c3c1846b028609ea024caf900ae015443b809301222c0c371859b1742012202bc00115fd00ee054803a80ab2c0c57f800115fa015c45e805500b22be41ef859b025d016657f800100ae22f457e808b011a12b457c405795fe2c1c02b8b09052a000c187800100422bf43ea80a7015200ec57c864c80af2bfc581805500022bf401e4055801e2bfa016c00b000200b2029c925016500460088b0680a309345884005800a002a025c073160d005e00b8b06808f01dc583404385460f0a020c041053e2c0c1ea80428083010414a8b0307aa010a020c0470082004c57c8b0917422c0c3dd81ef015605d40258afd0092190c517886b1405012e0008afe80931e8c57e84450c8628bc13186470fde078409a83ec808f003c57f404580022bfa021cb0315f21e8c055801a80830a8c1e1400f801e002a00dc01b161900d60038034807f001c108403d96de2c3201dc007082500e6003803a806f0f44586403186e62c32017c0070d9d00ae003811680533a642a986ca800f001c0008afe800f2be4581800715fa2b441ef8afe80430084005402795b61f3c375402395b2293a00ecaf90f5e190c34e8a8680030004005401b96062b4416c400180022c0a009caff00172c1c581800b15ee004c2588af88027000c011849715fa004c57e800300462bdc0058af90c622c0424b831f06821bcc14c86d90449004e58483410bc1002e5818af712ea000c00d802707f208b4005801315fa2c2457b8af9003a1e4437e85488027))) (q (q (ReplayFast.packedGroup 4 0x2adc5818907094a04440028025070d005601c801180222bf40008afe80232be457f864c801b2bf43d3807b08d9001e57e8b030f4e0d0424b823d00260a54150829f156e0e1c58483530f7607a401983e1084a01741dd8114800b06743af400380062bf40008afe8007015457c8aff001e2c0c0ba83e1003222f40048003160e08aa001caff1606015457c83e1001e05d42a98e99007a348400e8ca10d0603dc6d08a8109aa141401180211d8628bc001800708da02ec56d81e9191a25940028f130dba391c3e88011002a286c741800d002e00ba00acaff1606003c517805515f20f840038adb12ca3c4c01180211d86328426a801d007a1a0c6d085051a4203dc54080bb191a001436e85531d3212ac50d8d0f15f600544018a35007e00a40238d5f0059006657f8b0300aa2be41f0800f145e2c540204009809e009a003caf915fe2c0c02a85531d3200f4690801d19421a0c07b8da115021354282802300423b0c20886d51e261e447238bd3191a00143e880111436005c57f8b0308223c4c01180211d863a6457c803d1c8e328426a801d0d0636842828d2101ee2a045e986d50f22323400287d100aa154c0088a1b12c201342b2800f00a60024517863f04f601d43d383bb0a0207bc57d8b071aee2c0400180071e4a00ac7418019006a) (ReplayFast.packedGroup 3 0x41a007c003006d003600185c48013000c018400780062242002c1fd0007000c58380110072001457d8af900122bf45818b0915fe003c1f0804f02ea009a002c00507c600340fb80070026001455b823d092e0bdc0068b490c2e097c0d6400d800a2adc24b8007002604ac0bb400980022bfa003c02115fd00161a08b0715f208f400a8b090022125c581801304ba2bf4517800715fe003c01083e1000a05d400482f705f22bec1f983e904da005c0f7819d0ebe044400640178f7613fa003c0130625001657e8b03000a07bc027800715f5001658183e102ea2bf43d3801108da009c2818afb15fa0d0451780391612)) (q (ReplayFast.packedGroup 1 0x1c1a8800d00061c4c0044003800601c2005c00b001e004200ac00500022bf457c87a70156004a000c00115fd002e0058afe8027000c00d40118006) (ReplayFast.packedGroup 0 0xb0716062bfc0028015001622f457c800115fa1e9c009859f0b36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000804000000004000000000000000020084020000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000804000000004000000000000000020084020000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000804000000004000000000000000020084020000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 77, 86, 91, 101, 170, 206, 215, 231, 235] 0x88000804000000004000000000000000020084020000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631461883)) (.fork (leaf 0xbe1642b847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0x1c61ac32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x16625449883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb956b236)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3184b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1a432845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15222414809)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11e88c)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1da344668c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc78881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c29817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1be36c678cb)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12622c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xba1540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10218428821) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4e01c)) (.fork (leaf 0x11518f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x202384688a1)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xb5563234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ae1642b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744c895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbc5712e0)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642a849) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b45582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc3d802fe)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842f851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1141df)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ae15c29817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61b43584b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431845) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x15a2744680d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0xf21642b849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1131ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d439865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758730c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6588f)) (.fork (leaf 0xce19431823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11b806)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63857)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19631c61883)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439853) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba56d236)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x1b21842c855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444809) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xca58d240)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b23544c859)) (.fork (leaf 0xf61bc3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22844c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc357f23c)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da374688cd)) (.fork (leaf 0x1021842f85d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e478881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35462855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf61cc35863)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xde19c23827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a472869)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xce595242)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18622c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434851) (leaf 0x139842))) (.fork (.fork (leaf 0x10c14b) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x106a0b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ae1642b817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x102a03) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4784f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15626c45883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1a233c668cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x121812)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842e859) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa33462845)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12681c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac2582b) (leaf 0x134838))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a452889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc157b2f4)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da344668cb)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc738e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x122894)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xf21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61d439853) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb8569236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x124898)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631461883)) (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3446784f)) (.fork (leaf 0xe619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x73066)) (.fork (leaf 0x16626c49883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb9d6c236)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b234464889)) (.fork (leaf 0xc21642a849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba354668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xda1a432825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x19222424809)) (.fork (leaf 0x1722844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a23346288d)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023f478881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e634c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0xde1b43582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b63346588b)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2744888d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4d897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21642b849) (leaf 0x12781e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6589b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4f01e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c436851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10114b) (leaf 0xb5d64234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c678af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd55a3246)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xee1642b817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744c895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a472865)) (.fork (leaf 0xf61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c678c7)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xb215c2a849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61ac3184b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842f821) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x85)) (.fork (leaf 0x19e27c4780f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c629451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x123816)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc2f83f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744680d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232463889)) (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c578a7)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124818)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c631c61883)) (.fork (leaf 0xb215c23817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c4784f)) (.fork (leaf 0xe61ac33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x79072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbbd702de)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21642a849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61bc3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c234467891)) (.fork (leaf 0xd219422825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14e29451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219431825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69853)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b21842c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14624c41803) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x105145) (leaf 0x1da394568a5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c63867)) (.fork (leaf 0xea1cc32835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758723e)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xce19431843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb6d66234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e43a839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4346)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe15c29847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b899)) (.fork (leaf 0xde1b435863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e3346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c668cb)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x13a2544681d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121892)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e31c61847)) (.fork (leaf 0xb215c2a819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd618c2582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xda19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca33462845)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f87d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464859)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1322240c809)) (.fork (leaf 0x1722644a889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e80c)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6d05a)) (.fork (leaf 0x13625449883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb8d6a236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca29451825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd7da8248)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x227410543198caa228c4384317890e178c2cd4315920e242c10543138e22260c379431194ee1dac59d8764861b1a4c3478a7101ea0c2e08d811d04050c262cd830787760ee40fe428185022b6413e4305912a29ea181c7110bc62a0a180c3b7076a07f217ccf291e7109a61348d8085ef09a46bf42f584d235f2179c2691af50bc61348d78847f08fc64b42ef847e3252174c23f19250b9e11f8c9085cb08fc6474185830a3222169c185190d0b460c28c84859f061464142cd830a3202121c24318d50b2e1218c688593090c63342c784863192162c24318c50b0e0058c5a85830a4460242bf8522300a15ec29118010aee1488bfe8573069c5f1427184e22f4a15bc27117a109ce1398bc4852b09cc5e14249976a0a541248ba6856b0a545d142b394d61a52158ca6d06a10abe5348330855b29cc053845b02190aae45f8a7e855329dc3b58b250ed10a9e3878768854b29ec2ad834b071d0a863b787010e890a760888a728527364c6ca8275906e0d3453d42699aea00046bb404194e60434020811284cb021c03f424b97b62f74348424398be0854630418598fa31fc0c1c1830e2606145414183830629da120cc6d15a231ba11fcc8b0446323211cc6b714f104166258c49183a2b2460f40fb986603ec61a400b801631146198c350356002c1278291188a04145fa8c05182a002c14881a7188a04146238c2b185a307460f8c1118060a745f941ab958e3022082cc3518662fac55d8bec80170a840828291180e093c5fc827517d209c45ec81ab047e0904121824b0472002c79b8f3516d1002e0058b76847308e45c2424b84ca2e3a121c24b173909061218bac847f08fc5de41ab84d22f2a082c291049e069c13882731832306c6048c0517ea2fdc5f58bed17ca2f4c5e28105049209045d28ba717422e540d58b92820b2ed45d78bb1020a0a4a150c291049e069c6178c31183a307c14c8c15180a2fdc14ecbe317b62acc5ee4299983e30745618c08852b0a545c8820d17250a561208b9485271b54539429197f608645fe424f834e09d45f341a785220a4c127824904822edc5dc8bb1174a2e9c5d08b95034e2e4a149c273178d0a461388bd484eb09d41398269179109d61388bd684e72efc0018bc084e32f341098bce84d308fc1278bba847f090c11f8baa8487092c1218b9a849709941258b8c84cb09941348f351e662d9a134c00b16e9099611c8b82849f08fc1248ba8847f090c11f8b988487092c1218b8a8497092c1278f331e622d92127c00b16e5092e11c8b80849308fc1208b96847f090c11f8b888487090c1248f311e5e2d8a124c00b16e1090e11c8b7e848308fc5c3824104863cb47958b5e8487002c5b6424184722dea11fc23f04823cbc7968b608483002c5b7423f96fa08e65368b78801729a45b5400980122c74005423780122c6c005423580122c64005422b80122c5c005422980122c34005400780122bdc0054005800a2a8c0034223800a2a840034219800a2a7c0034003800a2a74003400180022a6c001421580022a64001421380022a5c001420d80022a54001420b94de29ac547420394da29a454641ff94d629bc54541fd94d229b454441f58016299c00441f38016299400441ed8016298c00441eb8016298400441e994aa002a0f2ca5100150766527800a83af27f400541d592de002a0e9c96d001507464238006839f210c00341cd907a001a0e4c7fd0005071e38e8006838b1c5c00341c38dda000a0e0c6e7000506fe3508006837319f400341b78cf6001a0d7c677000d06b633980068357192c00141a78c92000a0cfc0070c8e00120ccc0070c8a00120cbc0070c8600120cac0070c8200120c9c0070c7e00120c8c0070c7a00120c7c0030c7600020c6c0030c7200020c5c0030c6e00020c4c0030c6a00020c3c0030c6600020a9c0030c6200020a8c0090c5a002a0a7c6150011053630880088297183c00441498bfa00220a3c5fb001105162fc8008827b15dc00441378aea002209ac573001104ce2b88008826315bc004412f88e20022085c46f0011041e23680088207119c00440ff88ca002207bc367000903a61b2800481cf0d8c00240e386c20012070c35f0009037e1ae800481bb0d6c00240db86b2001206cc3570009035e1aa800481a70c6400040d1862a0002067c31300010336188800081970c3400440c986160022062c309001102f6183800881770c1400440b98606002205bc199000902d60cb80048167065400240b183260012057c191000902b60c780048157063400240998316001204bc189000902560c38004811f053400040838296000203ec149000101e605e800480ef02ec002407581720012039c0b7000901c605a800480df02cc002406d81620012035c0af000901a6056800480cf02ac002406580f20012031c0770009018603a800480bf01cc002404f80e20012024c06f0009011e0368004808701ac002404180d2001201ac067000900ce01a8000806300cc000402f80620002016c02f000100ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9cc6128c0b057602a412582b7052a179c15a8b9f154e2e8230dc2bd1866181c5388c1f1846186413941ab983a308c0d582728c33031c60441dd83ba29d230bc6b514fd18561b5836d03f9184653982fb00a20432307cccf0eee33421b0c3611501182e23f81fc8227044c53942a794ee1dbc153439394f60e3c1c9833f00c6080a2f3c5e717650af615e8c3c88cb119477e460988ca3bea303c2bd187d092e1258bde815302a45f74603814e0bec13b45ff9036253447545fd8ec629da2fdc25d15a609822fcc81b11e517de71c890d1c7517c643a887313c6196c53a803f14e117a63c282270416001410145b99ab60a446ac456f9a5a342468845679bce22946f4455f923a2a4a075ca7101da2afc07544dd8ace29ec4fa855f15050fb61a584e2872b01643358a7285ff0c6c2dc820a83f707ec53b42c39212241454942bf814e17b413b42b9850a09fa14cc65110d90a4653c829105fe1fc453b42918fe629ca127c3ed150d090e0b6849c848329d40b682db03b908fe37d86ff14ea0b6c01d81dc834f0e5453d418589ba2a0a0b7c56d0add05b60b6816f14e9045e46088bd03fd03ee539829d1572045a07cc42d08522a4206acde7075637a2005c2410bd208fc0c2827118f6090c15f82b90016069c127829118b6312462e8c09053203e46048c4b18922f6c5ee80d50d9a29c207ccbe317ee03ec6048c4b18922fac5f680f90da629ca07dcc0517e6300c60b8c2b01f6310215cc2b918220b0c0828c26857f0b0c08282bf1856310c0058c5c8bd306cc6524241997232dc2f48ca7048232a22f4c27118ee0b4c17782cb8366328a138c2cb0bd20af46218271057e30b22f4cc59057a30f46198c3518ae312c5658c48857b09c46148c27053209ce1248c0c84e3092415c8c1284930af42f485f104e209cc2f382488be3092c5f045e981522fc22f3c5e90bce29cc5d7866b176117a653d85e90bce29cc5d88669175d17a653b8bb100ba2eba2f3cbaf00b22ec22eecd67000e35a22e9cda1000a368a2e6ca7f1b5e0dbc6d845c98b9229cc73584611cd1172673483ef1cd515d62ba8a811d9e279476645759d9a126c767446588ca3be42ba8ef688cb119454345c79e3208dc78d42c19e42002479142bf8572305c16080a9049e2fd215cc2bf0b8e092c15c45c781522fca125cbdb049629c40498bdc836732640d98c9914f21cbc64d41b394ea326c0d98a84852736541498a83069e364a054cbeb01522fb22e2cde11bea37dc6f38de91bb62c0c6e845c18432080a2dfc34506d60c822deca87117e14ca2dcc81510e9140e75885031d6513d675884f51d6506e653b8765038a06e410545b591d22d5447841c594ee12640e287648b43027c101459f9c7238ec491457b950e28545aa8a1a8aef01e4039825a8aeb16e42b9c549150115c62d08a8681b7106c06d84208607060c1818711150615be1a584d88ad31d0453a456394f6116c2abc053071d153e4618a7e8a9328c42de8a868a7f08b411781fc8a6728b44ba8a1c8a5728b4540452995220bac142827c8a3b0a1c0b282608a2b170c145825c89af05fc13b405b845e01fa02cc05b00b229da269ca810a8e11f425c44cf89d613b410144cd892a124c0fe44c9915e22d410544c7903624f445f8a2d11d50dbe542885906de29ea25ac8ef168e23c2259c5b508f6169a258c997150112be13b827d013212b6144820289533ac44e58eb2894b0c5420e84a1923e2494105449f926e29fa24ec25b155e097a24dc54915090d8e0b3836289331d8453b4497950a14ec5808534891f2a042768167097d11de541834309d611c62718ad709b90f8e1d783e288df254c4ad8a9280b7016c3368a7a88db0d0c21d841c876717941d9446b812e080a1acc8d506b111a642881fe88cf3bfc2f98f0088cb3bdc77c8a3488bb0e4c53d445999aa33aa224cd1d051a347a223c7230661111640788f0822b04545394039807229c453c86b514fd110e54284870867156c207441988f60d7a20bc6b514fd10562848a9088271cac208c6fb0de5103e2998a84881b3b841158ee2881338e42188e3a880b3ac475989d113a6082a201c11714e50fee1d7859e822329cc55b811087ef382c71042299cea08a473b43f19e060fc21fac81b15010fce35a8a78873f0e7c78643f1873e3c2a1f7c96508ba29ea1a6c7230e220d321e4c47507910fb62d28aed0b350f8e2da859e87af16ec11885a0879b11ec54043cb8f1a1bca1e4ca870bc60d7a1e3c6b514fd0f1639287eb0ee21da21e0c7710eea2a4a1dec22b07790efe75884ef1d650ef62a084e70aa215e21dac899164a225a1d9c2310b4d0e9e4368b4d10d50e7e78382351e110e762ad8a82872f1e643cb81fe871b22844ef886e870729fc426835a86fb1aa453f43798ec22cf43b14375913e2284549436784ea2a0a1b2ca750e7e2cf439e4363897a2be425f435f950e08c41af4361903628b44cb435f8b6e168a1aec4df15fe13821adca7f1196255449b435991a607fa1abc39714f505be0b7870915010d562cf8a8686a31ad453840b1950212e426080b109d6080a1a6c2150f261be4379433d8302136219dca870f260ce65198a16866329dc3888760865f10bc215820286571c8c18941f783ee29da191ca2b13ce296a18fc00913de291c52f431d9302260c0ff431b9146) (ReplayFast.packedGroup 6 0xb9467541b38366331a342ccad198d1a0e0d98cc08d0332b466045dd8ba61a5471f45d385e21a4c71542f185e21a2c70b42f1858e1a2470242c7856a17746f742b58526174c6ec429385260ad416382f11b150a4e1498dc2856b19fc15a86851aa119fe33e86831a7519f630686811a4918362f3867f1a1d179e2f3867d19f5179e17285e719d914a657685b30b5a14a2172c2cd05ca335a166c1b3059a330a132c21300260c0413241b3858a06cc65745f587de259a2f4c77d043e17a21e5c73112f2085438886fd0795104e10a897f0f2e104a2e3c7e7046e25244f38a3b14b515d64fc873888cb296449443378bea0cda19ac60d0669092612486a08497092461c824b0b8e3142162c249058a15d461d440d881a119234cc69908c91a76206869c8dcb1a6434e46e39d5e3afa370cead1d7d1b7e7578ebc8daf3ab475e46d59d163a72369ce8b1d351b4672c82f48d9b38dc72546c59c6a392a361ce371c911afe71a8e488d7b382c71146bb9bc637e235ccde51bf11ade6f28dfa8d670b9c6e642699a8a09a2357cd4704d11ab668c8d2e8d57346c69846a599e63412005c00b19c51a8e0058ce08d4330e416242498d42092460746a198163092160cf1105810bbe78782c085a73c4478a42cb9e1e3c520d5c1ab19950a560d58cc8801706ac0058ccc84e30a5465841ab8d420b2c17782d3035609c463c46a1852a32d234fc29519650b0678982c0873f3c141cf44659dea119234ecef308c9182677886088d373bbc304440d9d96103234ccec908191236763848c8b933b1424642f79d860bda17ace6705e90bce73282f28453398c11485c91cdd08a61148e7a8d2b389c349ce130d173804344cdeb0bbb37542e9c2931b7d0b9e6c882e685a3363c16842cf9b1a0b3a2e6cd89058d0a4e17885cd0ba6361c1498d968ba7174c6d245cd8b9a36ca134cd5704d10aee6aa82ba856f354c15b45b99a9e0ad2178c68505e217746a685b91ab917762ee8d6a8d0b34dc341cd210d03342c33fccf70cfb33a42f3ccd305cb32fc166c1b319550b16627824a8367171c0d982e5059a31c462682c4836706cc64e45c7986e15d66058c2081532e8405442f9973e02a2160c2f90582171c78f42c185823c9a17cc2f90aea171c78e457585823c92206c40d1dbe15d476a440d881a3ba2246c48d1dba15d4769448d881a3b9a17bc2f71db615d476842f7881a3b9217ac2f50b9239ca17ac2291cfd0bce17985c91ce10bce1148e7c85d30ba42e48e6c85d308a473c42e785ce0ba41498d9e85d3174c6d642e78b9a36ea168c2d105ce0a4c6ce42e78ba636aa168c5cd1b710b3e16782d10526366a168c5d31b510b3e2e68db6858f0b1c16782931b310b3e2e98da6858f17346da426984d20b1c2dc8d64858f17746b942bb85ee0aec2dc8d62857717746b842b785ea0adc2dc8d60856f17746b742b585e60ad42dc8d5e856b17746b64295852a0ba40d58c7505a10a560d98ca08497092c17382cf058e31ca125c1b3193d02a615d80a904960adc14a82b50bcd12062468a83090225ec540467b9dae137476c446192fe1bf43c9862c87df0fbc2308a7286132a1c2f083088cf32a1c2f2830882ab08540da817b02a9157e71c8e3b0b3e157a33bc00110aa20b4404407f8426021403f46758d8229e21f6ca830bc20fb22dfc0010b7d19ce10a847902be0552338c2130182028403f466f8d8229e21f1c3e3150d104610a84108cdb084c052807e80b7084c02d4363950213b41b145338a662a1a335c213010e0ec403f4447888e29da150c2a114e919965438a2f12fa285a189c21506250cae10a832a862f0c5c543466188422bfc211465f884a2ae420f41e194fe2ccc49b41df94ea077c56681e08223044408a434d93060d321dac3b514f50f161e28a76817f086405f465d8eca29da2d1c5a3150d166e2cd8a868b4b169454344d989b22a0a32cc76714ed194e3b48a768c9f1d1c53a464d80022022325c999150119264de8a828c8f27145414645937e2a0a321c9bb150519064e18a828c7f223c53d4613846e184a078c0f114e10c7e4ad831e86430004190463d913229ea31dc89114f518e64498a7a8c6f24dc53f44b989722a0231ac21502a918ce109807e81eb03d453840ed81da29c2077c0ef14e103ce0798a70806f083401b41f983f229da1b4c00506d113062608a80896f12dc54044bd897a2a0225dc4bb150112fe25f8a8089b7136c54144e389c62a0a270c4e11505137e26f8a828337088c0cd4579845615e2318c1df14e901ee001807a83b7076c53a462f83c229d20f1c1e314e914ee29d8a848a6b14d454245398a722a1229bc537150918b610a86f2861f001c1874391872229ea29ec53d150918ae4ce8a808c531d1453a46278e7e29d2312c99f1501188e11b8a5a87330e6453d438f871e29ea310ca1b150d00260048a5e8c3f2854543461d8fa229e230dc9951501186650e8a868b3b28645434549942e2a1a087c10f14e504360868a7289ef167454344f180121872164c4f109ee2a42139ca8113c61524258403f807e197453a41ab859206ac6298c551896312408286190356314c0828c491896315436c8c351872308c139823918111866538812314e630cc61c8c2304e6181e60482bd8d8a29fa0d5c607057a30d461981ab057a30cc30d86070c32))) (q (ReplayFast.packedGroup 6 0xa4436082bf14e51e56111820a8f0f1c643a246838d6a29e217cc68305f21fea341ca8105f23aac37188710f0d0b9632d8cbb14e21fd460f868314ee116442082e48cf70be43d9867b1bee38246f8879484e3196c65e8a7714ea32a41048271198a336245ac2f90f0d1a6617c86988da31ecc36842e98cf61ecc17442f785f20bda114c7b304511a7e32d869e8b731ec42dc42938cb61ec405482931bb90b3e3d882ce8cfb196c054867d1a7d0b463d882d08d671ec435942958cb60a52459c65b04e106ce054865b036506ae32d81aa856b196c3d880a905691b9e054865b0f621b9a2f3c65b0152179a306c65b015218322e9c0a90f62196c2e942c78152196c3d882c71c0522c6054865b0d0519fe32d80a90cfd22b6054865b0cfa34e2455c65b01520b92166c65b01520b32162c65b01520b12082c65b01520412352c00b0d490bc632d87b101520bc2372c2f90dc9103617c840c8d3b0be434e448d85f212322e4c2f90b911b5633d86d48da719ec36942f38f660bca17ac7b31cb60bd2454c67b1d0d229e33d8e88913f2a0454887810a8212fa44dca71023a00f407a489982fe18d244bc349083522565408203099e0ca425d489383ba013c0f1488583fe221440788ea91231124695436780a607f21a7c34f06cd223e0798aa501e11ee641687b8910f23b45a188ee910b231446381fe8ad329d43278b370ad120364a0880c90fb0a441188280887b10d421e8a908db3312c36c8c4890f317b40c0827890e33ae475d84a91d423a923f2c7e50c4d21be054865b059a1164172860f197914de29a8b130a6d21ae048809311d521a653880ef155e03ca431c08b051209823fbc5cb0fed21866e98df710bf376c6de8dc490bb19ec3d98e8f1502374c6e38ddb1bee382470e8e311c8a39541798e891d2e21647498e87045239447208e2d1c32381c42dcdf31b7a1a8242cc2f91d561fe4371869d0b92213e1cf869b07e22112424c84b109e07fa421c9cb09fe2a0a351c7dd012229c2005c65b0d46212465d88471086002a424c2950015211e1048ca68cf72a1474084811d05196e636816d18dd0be633d8a84815302a43fa8a710cb60be2422cf170581210e13881aa9083183c654483f95060d2c41ec55b09b120ee53a803b0a8e20e60b581dc8d1b1a3449288e8879f0f3c1e180ec82df05bc541483793b62764105482988961134548472184021c8207fc10701fe1082412c94703c1071653d8305038a0c6a411c3430856197a405c80b10461932091cc4b02463122410ca7109da13ac267830b00721bfa02ac05100aa29cc4ae8a7a903f2a043828819902212c240bc053102b00ec01b480d8d1e23aa24dc9e50935202653a89e30e0e0d9224dc49b1501201e1a3832086f30de453b4805899e0d72401c0b504051e567038e1f1c621e5209fc13f10e918e626e86388f6b228c3da48018742080a380c5e30b4d0a8653a876f0e020a84590864e8fff150454847fd8ede082a3fdceab0dc61e1c3fcceb91d760efc74f8ea48fef02443e44217999e085c668424b950605dc276835c8493183c65e8680820b0924082824a8feb0be401f80a88fe737146ed4789999e1e2466847f19d62276c759404981e201240764209999e082466847e79c72110471d47e38bda0d2c20d8b0b084d1f66541818515fa13823e8ce931d491f3e04584ce8667207453483328537022c14d85fa8f9b09d421247c982d609623e1c5b70b4d1efe08a80db06151ef608e8a72894338e42508e3a8f7705ac25f41bf91e606fc47547b9901e19323dbc09b017d1ed632a89e90ee91ece72e894d1cbd1ec66c1881d1b091e0627487808deb1bd431647958d9a1c543688e550da60bcc3ca413f964221ca09ccc4b189204e409f82028f5f18b40ff47ad9c6239123d5c0810c651e8e2ad853c8633278c18c47958dae3a243c38e970f273aa475c47878dca17241cf869b05960fc4177478189ce2a423bbccfd1a211dd64378b4310e11dc625881c70c491db640d81b790da06dc43a476b862a082c40a88f08ed32a142a384968b9f206c51e88ea8ae7173c2b947678bda060430147658d1a1d223b1c8ad11522a4a2ffca3d0bfd1d8613d8ad504f91d7e1a7890108351d7654385e5049d05060a1814115211d6e399873103fd1d6639a85348eaf06a40fe4755901a2084326472d8e5a1cac0ff475382ba05f60be86348ea30a2404f827a8e9f1a1c51e87488e9b1cac208474990361c4a3a3c97712f207fa3a2c8110c991d0e40786768e5325dc394474185be2a4239fc04f00c203ca39ec5e50be6187a39cc9c71392082a397c8110ced1a463488a708e53204c33b460b88fa182a393c34906411c860b381e287af0f5c543471f848e09140fe471d84020814101447188e22a0a02dc08500b51c6e53a82db02ba077238cc97d12fe07fa38bc97d1056193238ace451c8e10247168e0f1c311c4e49e88ea8e1329e439287d70c39175e3648a7886472a0c27485d709c508de4a182370fce0c8a37fca7101ea2ac407746f7950617b40bf84d88de73a4475346f19d223a8a174ce851cc20ba2377ce3d1c9d0bc61788e2e8ddb385471746eb9c2a38a2374cded1c051b9e1498dd68d4337046eb45cd9b8237722dcc5b90b991a566918d388d27348c69f45e78bce3432345ccf91a191a2667c8d1285cb) (q (ReplayFast.packedGroup 6 0x214449e805f093d01260268114806b013c53c8a7f0d921b1c02486010c0a15fc2c685870b26164454180350a3605fc10a81ff09c218d42518a810e32041a01aca8314f21b2410a86c703fe00d438c817f020d00d65418a790d821ad453886cb0176024c01a879102fe29e435a86cb0d8200d45408a8314e613840a284cf09ce04ec041815f14ea02f453c86c114e6032c38440bd94ee056439f8211017904ee53c86c114e618d40da81a914ee29d4065870881772a045418a790d92085436381ff0d821ad453886cb117e058c25f84b9028a139c40e889909da023c26c87131466127405d813a826b29e4099842b0c3a04c63928a74820f204c45f84d9107e0d3c53d810390aa193205ec107152100d65408a8314e629c40b184bf04b203dc0a284cf09da139c16b830b1522040c0838869006a044205dc90d086e101c2008a9101760af2027c0490c0218142bf858d0b0e164c2c885270a2229e453f86c9042a1b1c0ff86c114e622fc428893d101e127c02f8a830ab6154453d895b12a6013c21f843712462a4400380bd0f0e21ec09a8874817b2a040b180bc809f013c0988a80827724f4222413593c22774549413182c602f631a84c5097d02e6001820a80bf203c42888bf063a1d0c3268a7b11fe0d3c46f404f902628b4479404994fe1804302857f0b1a161c2c988ef017a017c2938a790d92085436381ff0d6a29c44768851026a02e403e892d0f7a04c40a8804f0d961ad4062827f0fea0122027c25b0f22013c16c82ed14e9013e53c87bd1126246c384804f061d04c6098871901f2154c2a88a7b0e5e2a0a098c4bf026203e205cca790c6a04ec53c86c9042a1b1c0ff88510d821b2c35a88ed0f7a058453c86c1017229ca0b0c91b009200d43fa81108277245453a832f027602bc3c88160861f0a4418743bd906219321d5c39d14f50a7605584be84ff1ef436086cb018a02ec48d8035053904d610a81ff10a229dc2b2855d14f62a0c18e87b8817309340fc40ad945e287a02fc0bd11de1804302857f0b1a161c2c980b90a6202e409a8a7514fe02b4197836f042a29e447686b50d961b0436486c70f7a29cc0ff83f300be29fc3608a730d6a29c419787bd0d8e1b2436589e310221e1c1a7827f01e600fc436893c80bf20cc1e8881d0d8229cc3de86c70d921b2c35a873f009203cc01a805f12020ef4541831d0cee193453d834f075520ce0b184b887e708540ff8a7114fe0dbc54089e310221e1c1a7827f01e600fc436893c8757116c1c8427f94fe251c3fa849f10ea21ec53d804d07560e4213ac97d057107ee418827483f309fc55b827a82c3231c384415994ee07e455481fa815b02b409dc1590c6a026412d40ad94f21e440b88635015a04ec38486c114ee07e40fd8aa914e504d653f80b906de0fcc09a86b514f104d644f813514f21e4410a816114e200f453c8791042a01f40bf862f150623b436486c70fc207fc18e83d1097228bc38388110f0e278c4198a1e82c318d40b0815f11da1b243638a8103fe28bc38c8a1f10221e1c325834f134a136244fc915125a18d21f9ca7f08560fcc5384833934a268240cc6b514fd1f8636587bd111d10ae0ae82d585b6096215cc8510e8909d641984d8826b088411280f8817302e40478538817329e453f86c9042a1b1c0ff86c114e61b2c35a88ed0a7206d40d4808314ee29d439a80cb026a29cc5388429085a10ac53f8a110f2202e412d8287065e0c2c428827514e229cc101830b00be011c3fd427584ea29fc4288745069e24fc26c42758972227c40e83d115061934079867704ea00d40d341358e1218743f0825882670b8412c40cb852224a205ec8ef042a29fc53c86010c0a15fc2c685870b26146c28c851105aa29d409a8635085a04cc0a880b901961ad436586c114e229cc46a82b9015a02f4197804301f50ae61758a7903f603ec392861d0fc2056415c86fe826729e407c8541150229fc47686c90d8e04cc0ff42b9806a0cba065c13b0196231a09dc29103f61fb44948a7281731e4415c82850172097209ac21514f201f409a82d514ea05c41978a790f22085453f849b126e04ec2a08a81145e1c1c40c413584b609640628a7f11da1b2436381ff02662a042a080f8826729fc42887190f0e03e40998135069e138c49fc72f1231206636486c7150207fc38c8818926f29e41a88a7e926b07fc18e8831125f2144326473f8d6a1b2c39f492d82e20cba16ac54302ba03e416a828504c524a6053827692371ad436587bd01e904ee07c813b05db29e435a86cb0d8229cc07c82ed14f200d437f80c5017209142f2827d014e29cc3608a7e85db03ec14882ed1205246653f8a7b034e0e6455589178d8229ca477ca7f012223bc538491582ae0cba489c9751223292c50f47bd8d6a1b043de8a70921f05b431749038e1229da480c0fb017203e2477c6b514f101a614e8069021923b63648358857b089c02080db0405031e06382bd14e5073e43a81b7039e082a113ca7302360274089421f999e334410f82270405237e22d88d9814e106a318c1dd015a18c246bc259015e097246ac11f02422a42335c0f704050e56052866a80bb01741ca8a7a889f113c53f884d093d234608282c5024630ca380c5b70e01231e148827e84e72a0440882728ff7044443487f5928e0fbc31b47b38c3a) (ReplayFast.packedGroup 6 0x186c5ac86488f17333c3c58cd091b71124693413b908604ea30dc8dd11b6186a324c8dd11b612c2321ca830c862d6432449c994fe24f4426849e938f3ad475b84a91d1e1bc2400ceb11d66274c4d840d59bce37a406a88008f4728b44894443950a1e8c56e8442938b29fc3cb81b48c9f193c590862893871f543ef8a928ee7198c3b9865c8277023c09d49c1950620f42ad89bf8156138a4dec55b09c904e60458138907b20f454149bb85160a1454844038136100a4dcc2dd0c391f4e143817903f1069e53d83991556069a2b6c7d30fd61872264cde7099237a219eca830ada0cf2453cd4b05ba35220d5c8a7035626d466241ab835633724dacccf19a232f45738cba936737fc6fe854e93633ac405c8eb2935f1c643d749ab95021c1c40d86dd8c362d6425846db8db61b7410549a384b2031412d48a5914a0e8453d448b845a122c44c499f81220b6c12c825795d2095a4cec93d10e924de26e855b0c810cf654185e306791e8e24387a28c5706c43af44db898a099220cca810c962d14315407588322a1a037c06f00ea24dc05f416f950605bc2b6834b161e136a4cdce1d1d7238c47548e4512c611aa4cccca90d0a29d466c8cdb041232ec3404997901e045c326499592521dbe7208e430bee3894375405d94ea1dbc381862880b3017402c8a7293270d3c1c748a9917e29fa36aca870b6e168a355c6ab1a123452369ca81145e12c2223ca7713e6111a303ca731866181c08246d18da21b5217ac2f50da90b3e17a86d2856f0adc1674295852a3372453c1ab19bd1b5645386d485cf229c74c4229845238f472942d185a21ec41738dce8fd30b446e5477f85a23722114c22911510bce72b82f285c312843c1877f0abd0b7616e8a7505c21fa45384961832625823dbc0210f6d259e538811d098a03ca3c3c18d0f0d0a062f6809f050201e420f40bd917e02f2467c94b12cd205e3608a7e8f731a9c53c47218e4229d23afc0c3102d1d4e42587b88bdf17bc3af4717919e1c5a0cec19d0ea51cbe5438a2d12ea285a27dc9770e5d09960068264834301440d0427591a609d227aceb11d6613d427d40b98a1a02e24c8c47d075a0c9c2df497b8f1a1be4395862c8e5322f439442b381260aca196c81d14d20cb2342c69f0d0925ce539809b022525c6525861892df28cc2ce44898912122c0fe496d879629da4b3c68f12cd25ae5168a8692cf206c51e88f492cb121c54149639caa0bca4b0c96115011536540854d09ce13024b0c7390e0a192a4afc6fd0c5925663b9865889071c2c37a4239890612140fe40c7818e08e453849518da21b4a0d0c0c3034220524a7c4a9150525161d283a9152124fe16688ab08b2082465d4669861603c202ec05d0cd229da201ca7302262aac201493780ce01ac12e42af903a0aba496ce41125322a4728822892371b0453f491593aa3aca03ac07300f20972037c06f00ea09723fec7730ff9244602983568273008400f8019095a1eda094c021003e312c6248139025229c436c8a7290e32a047468e931d561b8c372839f108a0fc434d88710b9124061df840515050ea66f383a91bd10e966f48de7074a23be2b38a7a91a3379c5818de8875322941d48a7a8ddf1bbc17448cd893a29c435a8a7888d3214c23445a3950e13dc58485a2918f29e4596861c911f223c538425f81ce080a038c25900e2097a44fcd111a4d1f9653a86570fc920ce5388c1f11a117162e28860840b00f410281e6901b28cc406482f950228bc31247b786161eda256c28709591ffe2dd85a68e1f136406e84e08bfb29dc38789f30bfa2cfc32c47cd95021c0c25847b3919223340ff474394f21b1c0ff42c9823e0484164830a8e7f1b0453f46cb8a8a1ffa348c3af0bca12ca299ca4b0a65191e244872689f713ec548458d8d8229e220aceb11d66140c20a44fd863a2442112c4c50dfd08861108225152113be0518632898b030406181fc817313bc2858a830406274405c446b914e3a5a1f9c0a7061d07ee3ed89e10c4505f604884c6826b2a0c2ae84e0811f13f44e58a82806b29fc53c81fb0b26163453f8a79006a023c09a817c83f71ad453841b58d921b1c0ff417d94ea06a436486c7063a226454141359422283c5018a7f14f215fc2c68593026a29fc53c86c714fe0e7418e8a8302fa07ec53b4135836a19d4539813514fe1b1c53c41358d920fcc18e8a83088a04d4148817f057d111604880930e2506d60aa8a76821f043455f810e82fb06d40be439d8d9229e20fdca7f14f21f5c39286c9063a2a0c0bf87b2811f29fc53c86c90d8e1c640b18a80806b00d410a8a7f14f2161c2c888ed0d821b243638a7303fe0fcc2008a7b03f616442c38a7f006a29e410a88ed0d8229cc36486c703fe16341f9840114f6164c04788510c9907ee053830e811f07ec418807d011e226454141fb880e07ec418839c880f0d3c32f440190aa1934415882f0cbd0fce53f86c9042a1b1c0ff880e861f108457d841e85db078c449846a84ff20c43e640bb81762a02108ca830c8e2cec3224161814e10820acc04d022105465408a2d12ea02ea049c0930d2105163018a76827720dc0018202820f013410140bd8f2228cc50f40bb8c962cdc3124083924a1ce402fc003009f10ec101403594fe29e436486c7006a16442c386c114e608540ff8a7f117e)))) (q (q (ReplayFast.packedGroup 6 0x2bc60358079061d163e1f7849e864308ec2c78320957f086406a485d807e21b21b7c36f14fd200671c8e3b14fa10fc21b822082e33a3c4308a671c3a389471886cd12a23a7c541817110ba29b471c8e3b0fce2afc492880095df028c20d4aed95d209e2575caa71d652b3612d8acd04b92b9e22c8cfe85630d3c1584ae38ec22b8606d84ac95bf11643454adb865e109213dc0ab04f52b5e7208ad59c7238ec3f3879495a718241f842398bca08e2568cdc71bb51e56492879495971a2c5214ac99c5a2b1e6f88a6d1c310e866f383a11bd12b160b88a6c84bf0d5c12f841c9587333c668821f04321e12560cddb0cf52afe7128e1f15692af67528e191d261686716892c884b1094210833f0b412aee69e82b6939f116467f8d108cd710944e7866a95730d1420d4ab7895a098a55ace310d9a1c544a889630dae11ac7548ab39d722ac62e4884e8b17029c3084321847a162c0fe8345064108e611c87c28cff19fc2dc4aad846228c2555c2cf05e622d636b846b0f271e4c45a4aa78a16143410147cf90d229c401e87cf111d2a8e40d8a2d037d2a861758112906f3ac441b8eb2953f0a440658ae9014e09e254ec3b90c8d1dce3b98a769087386c716876f108639023d8c7b103f92a6e00081b4821f029c0874a998b5a097254bcdbd058d25ce4b98a80952b1a843744a8f901e0ef22eec5dd15012a360878a728ba70c2c08840098fde0022054c0a90ba638942fb86ee8c33290430c4127824e10d405f47639bce1d8c6f444bd897a2a02474c81b11d12a2e1e183e709ed2a2635a8a7890b732ec42d8a7683df07bc086485b9162216a487c48d109d1a3e347890e94fb1f9c1018a6f9c7210ec71d4a51847618d23d1c8bb0f45216e22c884105d105c66e98dc71bb6216a02fce391c761f9c02f84a082af05c40ab477d902620b432645fd94ee1df42fe4a2b902623aa3c2c77d0f0a082a245c15d0915271e4098716853f347414f8d1e8c6b057431a49b38432082a2eec16b0bb9169601c85a4927f1b9c37448a79c7210dc71d48438812383a3d8c3070b7d1a6e5418e9f1d4a271a32dc69b07e116be2d485af152117762b98a2d0971119e233884285d32944515893e815326cc5158a51114e0ba43d880a90cb6177472742699366119c134487188ce21c217cc46705f1216623388588cf726cc233867a90bb119c4d9885c85cb28ac52882e490df2944515886e916b119c45a46e993661ba2149ca511456229c149467d9456294433e46bd93661af21fbc9b307ed06ce51581b2856b28ac52882b48dcf28ac52886e68bcf28ac52885e68c1b28ac528860c8ba726cc5288a2b114e174a458ca2b116119fe5158a510cfd22b65158a51115922ae5158a5111550416515810488b3294422c46a594a21a92005ca51001633cc68342f19366294451588a705e10e7e233839e87e3119c1f84a6d9366381a535ca5119e129a65288cee94cf26cc7044a658ae616dc2a4490f9296173a064c6f902da243c06481dc8b4b011401b44f7950e169457884f694c7057c31a497382d616dc25c412585d604944b94a6182e218d2163ca51136628ac15a86e914a60b1a427c4670d3a213a41bc08f043220da52fc17f01952976543824f04760c1a349c693056d296e4ae89c894b30d2420f4a5781ee02dc101425f80ee018c12f4a559036286a0b9c17302af055c31a496f950e22fc4b74a539ba223446e942a39a2e15ba14fc2a3053e080a528cce50466339a448cd091a2a2242457cde7115e37a225ec4c115a612f2030c061040527f672089fc949f11ac754485790aa215c0ff4a49950e11ec522ca870bca0f8a3abc1b10ead290e34a85b8904f209c1824a3f865e0ebc1fc4a3b99ea112467e889e946b05ac51a4a3788f616dc3dd4a3585b6218a166ca2b14e630d409182cc94631794301483382c60552162ca2b058a20ca515cc09018d289e67f8d1111b528963bf8dde925f232449747bb9502151c3dd43d78bca0ebc2dd8355162a0f5a510c78d0f1e07fa36cc47b0da90b1616281050db230d250dc93d11e528160b6816b0961247e04e8a048f2b10ec48f879490e700fc4394a199502080c19480b093b329c408e89d891b317b446c4a17869617b446f4a15814e27e2504c2b71a4e34f2502c4410cc10eb61d681fc93ff0ebc4cd49fd92523a4a4fcc9f9083527ee1b1899a93f32c1420e49f794e221a407a894710d5266e197882308420274101467382be12e215dc17f0ce50ade45382b684d3229c3558d1704d234ac3598d410d760aec1fb877f0d7e377c4a88df50dae38244cd88b48b73229c2dc49f5914e0aea357c8a70d5d27be4538268856b229c15a46e7914e1b9a163c8a7058d12de54085cb02d612dc58784b893d328cc47549e58ae618623cac795040518e62ad863893c3108420f83ef069e18f204bc097012a078a4efca8306960fb405584d88c2716c430949db860e0d524ecca71007a1bfa4eaca85090e14e24e8ca8508e6151c29c49cf884a01b420d45c59bc21712487c6f9121d0ce654388bf0671273654388cb0c3d256611e83bb014601fa422ca8102d213b425f48439c3238cc36689510dae1b941cf884507e21a6c2e48eb91d5211ac4b18e450e2a1dd62fb8e2485ff0c6c17f86550ee9023e0478843040512062408a8491bb29dc33189588c37) (q (ReplayFast.packedGroup 6 0x29cc54188d9014e154426a842103f20afc0a482eb152203e421b8a6687570e0c3d183aa8bff2a1453f8a750a4a099449e8097145a16442c9857f0b0e29e428f852705b6206c435825d0bfe28b453f893d103621ac2158a790e161b0453945ff94f6185c4268383018e1b042c78a73014e226c57043c794fe1e8c4e2885110621e1a132ca79078e29c204bca8514ea099454185ff0aaa11246848ca9116606ac67a8d011a2a34ac00586ad150a34cc58582d1046229d42ff82db10e6307c162868504ca2a0c2548e9f1dda29e47608e4d14fe147c29385250d8229cc61a82cd02460ba451b8a270d162aec52187e91b8e17146f086b70d7a025c3948567139206d44aa82151c4a17943858dd11bb62be455a8e8d0b6e20ec4ed4097950a17fc53c8a7f14ea099454186c90d8e1d1c74f8eed1d82147c28885270a4a29ec2b280970d8229cc3858215115e06d204bce25012d155651e8a7f127a29e430084dd0a4a053c06386c114e6155453f8a790d921b1c3a386c114e6031c40d893d0c02053c2a9856514ee0f2c0da88510572163c547834f0bca029c4fc841d14ce10fc21b88d515422a422aaca7b0e5221344e4871b036a163c4aa8a77042a155417d81a1060e179405381131646108446a842d0ec9257e6de8a98915f2144547487394f21ad453f470b8ebe179c3d845ff94fe29e435a8a7084f71bb44ca40f781ee12b413d820281ef03dc19f841c84cb3bb46848a851a6629e47608e4d14fe180428f85110a4e14940a78ca9116606ac0058a750aba156c2a88a77197629ec6e88cc50c2e29c460f893d058a1a0406386c1146e29cc61a8d031122048c17286ab1616289c1688abb0fd2377c35b884d0ace27242c78df512aa1af42ff82db04c917fe0538e250bc63bb46848a7519ea0b6c2f384490462258434588970fa60f5c521883b0b4a383c6e38e8d14fa295c6ed86c31c622be44a887151c322baa21cc3af01f21082132c71b1d4228f43608a7312aa029c2b3881b018e29c42f18a751b7a37146ed8af908721b045398955014e389442686c70d92031c01d803d10e62174451887b106e2ad474689850e8a06d4510875b042a257c44b870b048e09943b2831a887317fc31888d506160d0c21c841c8e370f2c57d45ff81ea03bc37f80930bfd0e864aa89c88643028c08a4097995222cc0d58cf51a0232ec6628a7f14f21ad460f86c1059a28dc67e8d170ade002c3558d3316160b4453a8c3514e6048c17485ab15761fa42f382db103624f42548e4d0ebe0c843d8821502ba18d438d81b5012e00fc4288dbd10da37141d085b7131a22ba1d0c7291bc217147468dd30d6e1af455a8ddb074122be4358258874332ec53b8af9157e32a453a8af9153222bc1d084c91586088c306812901a92ad65348ab48b5733d467e8689162d0f9e53883e707d616ac46a888e95f71ca40da4ab19c663912114c6ed0dd6390411482f3164d2a662e68af914da159c6e986a094d708540da460d99ea18342248a428b5f046c08f811d0b5d299e49e8a1b165223c24cbcafb199d04ee758813b1d651e16667878519a1136e17388711d520efc75c86e31561004e009801509b51abe428818f132d0b4635782d093df27bc16846b38d5e1aca1cfc9ef0d650b4e1cf82d285970e7c16546bd94ce1af2534ca671c3d295e5338e1c852b0a5453541ab835629aa4facd4313e928de66d8a68847308c411c49e1861e27824b0c22d15fd0fee1fd8a868efb25dc3be43d787ae2a1a30dc61b15010fd624d854707ea0e9a4acc19712c11f8635a87e114e11ede00f87b68f0f06243c3437186de0dc2391ca371501179e060895889071c8c241435d86ba2a0a2dcc07914ad141e2f385b88a0b1414283830a82b329cc08e81588287021433841418462312c6248143028226ec54c41ef94e60bec05381ef146122b645685b895d738b457e4a4d95d63ac2004ca4d00112cce6938692824b04945394b319a12289a597c3970f4519f60b68258856f19f415b4b2d8e2211823e4c5b70f9122d674f8a8315023a3425488b48f271b5c3c9469588b21a222f3c5e708921a52595c46b1d263aa47528eb91d6a0fc62e483f08c8723e447d8642954b2764197462f83c62a94317427184e229a24ccc99914d129b66f98a6c964f3a4c1738858964b0bac3c045af82422a0423a85af0161182603c841c87e3103417b839f0c120b4c1f882c095df116c5774acf9502130456784ba927329fc49c89530c6d08861108202964729cc053810f00b229ec20d82bd069e088c18d830481a7034c20d4b1d8522194a57bc22301a9170657b8a728a1b2c742dc450b810e13ba202ceb11d661014286850b0b81043e0878a7295673aa442c86e31d263a3c2548ab2964338c449486cd0e2a3a4c4a8896308d6216258fc2e71d512c7656f86948173274c05c4b1b995229d453b8cbd04122bca58ccddb15f1050e625814318912c5e2248d269623164c2bf8258961f38e471d8b0d886e10fc5484ac194f637442b38ac08c0f181c162875f18392c2e6a089f4960f3ac40478eb28f2b11043ca48978bc207f41838896960b33645344aef87762bba581c09d0882107257fc15d11312bf64b18e4108d624a443843fb8b760fea57dc5e919a12be66f88a6c95ef0bec1564af5836a29fa579c68108b108f611d823d03f9) (ReplayFast.packedGroup 6 0x37c0d3461b898a0562309ca7308b6043a2ffce2510861c5449482f3165517a60b4849c8bbb26043a9459d8b3a2d742a445b39a4e27d21d5c77f075510967168dc70849137626e8a84859b29c460f82cc8b5b258c2fb8e448b5737d435e45a39c1e1baa2c0ca8708ea17841aa4565903625ca0b8c1711501148640d886c8a1f206c43b44fd88f61da215bc2b714f513ee53d8dd10ace2a52261c0d50432132214dc0d50536251218ac3150f060b0a22aca2d0bb910de16d8838884b376c56343f98a8e05ac2e584c285a71f6c30e42c185a60b021fac09d0229050653a8141150211ec2a3897286d31b1c27e42bf949602f44c1898103690aee03980f4856f0c6c1fa4269805a00c40884241848a0aea0aecd09056d05560df81cf11e505060a08a7e829f10ec0a74141950a05040ae81550aca148453d8a751392257453985e7034213320aac15d150a05042b28a7b14ea08c40aa824084c739041794241846205244e483ef12ba179453982fb014e043c028804b060e2b8a0efcad705e505765388a8882ab05740aa41cb87be169a0a0c14104c62a0c53b81cb14f613ec53c83cb15e9072e53a8097150a1dec131814116022a0c0e587790926125429188b514f21b0453941cb960224f440d8a670b9e1ea40e58493092a148c45a8a790d8229ca0e5c1cb035222bc2c68a728397125c3b4849b0c3505061fc85e5046229d43bd82db150a098c5418cbb14ee24f440d80971952393415f83f9046229d43bd8a8504c62a0c40d8097160229e40a08a2d088a072c2dd87790856124c29188b50d8229ca0e5c81b145a111453c85610aa624f45518a5506d216140e5845b086d072e3608a72828329d404b8a850ef60fe453c8b010ac2154c72685e51c4a112411882db04c63b045418ca9116632ec662893d10363bb41eb80751c1e10942b985b30b5a111452a81bf028214740e5848109261254291850f0bfe160445a8681146e09a41f781df013e0294266803b048221cc20c42699866393467a8cbb13921ad460f82e50b56342436d41cb94ea0b6c118881b088a14742b08553127a0f5c0df874914aa179403a8e8d1c1e3bb465488b3035633d468084491d822a0c2548e9f1976331453b8679092e126c0e5861b1b7a2c140b68cfd10c6098406a828513762c3445384550cde17947128ca9116606ac00580a71a6610742f48268884b025c542823114ea1dec53c8b010b46124c24a8523116a1b0453942bf94f6374442684fb14f2127c1f7895d14e630d405381050d020afc51689c5088a185c57a851d018e226c398831302da218c12c82030b0a036a15fcca9116632ec6628a371a66159c2f28e25089208c47608a8309523a7c77683d700ea383c7468dbd057d0dee3f48dde86d30b6c118851d12ea28b42f2881b08560964566816d02d6281414484190936272c0418739000612b419f836906f610942ca83070362125a0efca75061e036c2208203029e00f40ef45e9870e374a1fcc231150a098c54183f914f20f1c1eb43f987f229cc3608a7887f308c41318a830ef62a1426e809714ea29e40a48a7b16020f1c1fc85230cf10fe62f3875f099a1c2c3038a5114aa060c32143e795ee13220e5c2db199e33440e588630bd1098e53a8097150a24f43bd855b14f60fe436785e30ab2154458989c907de257453980a704c60ebc17789f902c20d241ef84310b4e091426283e705c6152c3094263950a156c53d877b14ea025c49e86cf0b9e1a3c58985510ab228f41fc809304c529761838897132b091c33848cf85ba226a1fac6630609098e4e4895d14e6029c1f7881b05b608c424585e707ea225c0b28287018600ec131822113ed0fe61fc8a848d9f2a142ad8a7b16261dec40d809714ea0b6c11883f90c0e111428e83f5903608c430384450ef21d2452a893d09160b6c2f189c907de257453980a70bce11b444b830b0362030c01d811501ea00b436783f487f3156c0a48a7a87cf28f440d88f5119e024c1f3888f07f210b446a498585c6184a4b0c4cd0f611ebe3ad87ae916b1d7c2f381fc915f179c3d881b10e1508862d9822087eb0fd429a40eb807603aa31ac1a90c690ae63a382b903fd21ce39c80830006109221bc5e5014e058421b8528838f126c2a386250962071c0e74007800e2a4a3bdca71103229e233cc1b1035219e2245c1a909151b6e7468ca9116606ac66282c50d0228dc6818cfd1a2e15bc00586ab13ea0b446e98a750d161a4c3f48ddf0d6e21841fb8a571c621b344a888b512c6391438a87e714de1b6c10f867e8ef316ec3bc466f94e619ba3bcc3af07651b6e6e38dbd153105862f281608c0f15cc51685a2862f091418b432194e6030419043c390260ef2177c3c307aa1082165c2cb05dd0afe65488b3035633d46808cfd1a2e15bc585877f1bbe002c35586b30d760fdc53a867b04d2376c3f38a6f1b8a087c15f45ff820a0b143038c33183a179c26643098bc2297418445b185b21bfa2aacc4b0db6312228fc7790ef62a4a1f3c5b107cd116608286808757377c1d0cdf514ad0afe55d84590b5509962dd809104b908862d688d4812f29d454285110a3e025c4b9414f888210dc1104149874229fa04bca8514f229fc300814f14ea025c2c385930b22099449e85ff0f22206c1d581490ab61554541414994f6213436085550b1e))) (q (q (ReplayFast.packedGroup 6 0x19ac2a38a83097205b4189464994f219240fe821515e9233653985e714e1192653f8a79109a1b1c06386c90292163c40b8a730b22164c0c785dd101e221454188f30126247c277836881fb29fc53c85b5102e29cc3418a7100ca16442bf85870b262c54324818f031a23340c4818d031e29fc426881714e629c40d880c3102a16940a485dd101e19bc5418b350cd61c643a284010e1a0f841ea80fd111d233641e83a303fa00d43378b348c9329fc4268a790b6a205c53984710b22192449e81490b1e058241eca7f08b91dae2c983a3085e0da22d8ca71018600ec54888d50b611c361a7882b13f119ae540854701611926032859314fe1a0c53883a30eae29e42bf85870c02181458a842f085a00d426281fd041a00ec2d2832f0d8e142e5388a790f221d6c28545b594fe22fa285c4a701961c2430e82dd0dfe18c42a188d4894f060c055833d159d11c62c885870b2629e453f8a77117e185c538893d018e1b0442681490b1e201a230ca7f127a05242c78806807b29c401e87bd10d10e8e0518012834313140d0850b03f90da601a81fc864b1874363875a852f28bc192428f8f6e0a3c14b8a90867b1e440ff87190dfa1eba192c8cb1225076e388846883af154c29c41378d6a031c53882db11ae226c101410b8fd61fbc16140df91d623cc3d0864903ae192a05cc471030a29dc0c187ae80cb19ac2c880cd00ca161c53c8a7f127a22fc3608a73017221342c780a7083502e65398b3714f5019653c8a7f0cd6033c066857f0b0e164c3008605162a117443b8a7b14e6037c53f88bf14f2000433580cf019a20742bf8593162a0f1c5408327064a042c53f88bf078e2a042a38a4b08ba29ec49e89c50d9206d41b4898314660b5416d87230c8605ac049808b0b6a080c4858003007a1dac05c870d126e26ec48c8a7700ca120c0ed410b8d6a29c206fca83107a27042ad891909c629fc22e8a7b1506033419e80cf14fe117453d855b01be1ad4538830b000206d40638137030624f445f89c5103a29dc398810b0d6a29c436381b50d9226bc23083a30485042e5408327094e233453389e9121a024c447810b0f020b6444d896d040523361d188cc92db0a3c3db480794e6029c17d8afd05791d8638887ae8d370b6c256806f02ca1272335c57f09a628b453f88bf000216442c3859314f22c5449e89c510361a6c2df8a7b0c2e26ac4268af514e229cc2c7897f018e0b6c2228a1f113619ac57d84ad014e2b343b0896c8cd716442c38b1515062a741a4852509b2138c055866a8d37005c00a8a7f117e11741e38a7b1506185440344d3950205ac26943f19d3e3a54752869b1d760fc2570cae1150d2a8645f8aa1150d2cde2f288de85ff213417f45bf892616fa033c07300ce1082436c69f14ee32f4662886c966b007c00c809d065e108205fc42f013a046c05f4b31858a1a7c6628b0516610d8624d836096570d2446c4b299d72213e2e4884e964f2a1c45f8548854329d439282a09647091c0a14b1788ba29fa443c093010e221a003c91d161a248c00348ad9a1222b2317c62f14e92c4e7128ac09603021416a4aff94e630d409188b091832a0423984cf0f7520ce30588328e9f36f427d439194f60e445808356843f23043a74217905a1d12044c0890c65083e6678cd1043e29d43078a77042e083a13cc0b7015609e257ec1750c052bee2f980a701b527365438a4b13992bde21083ef0c7d10de21b8a74907729d416d883a93db22844f6830495e333d4684844905692bae31b88550369183660f8a7114e630d4091860c959733d468484491595136e75084db150503a6541855b1382138c1cc838f008e03a40374ae38caa15a24a2c94515012b862f18354957f2a1c5168abe95af0b7c2fd4ac98bd201ba16ac16b05a92afe38c854891772a1c18e88ba9543153c45f870a9513058c24e4a5b927a11a40f0445d916e052206cc45d01b20e3a1a0c34109c922261a78889071d00de061803694a30e5c2a44a0587ee1afa4edca810df625e4258428b84621754145827c9377276c40c8a70874712b41d189ba93bf18ac0fe49db94fe1b0441c46238fbe188a4e5c7d70e0e18a24d5ca5b14fd1ce639c81548bbf177c23184f0878725dc1e1485394fe0dbc49e849e8f9b0b744294521903628b429081cf0ca21c643e64945947a25124a5c341040525263538c1e86732a1c3c88338928b2a044f189aa922b28cc2ce406f895a01bc101473d863a1cf245dca4b0af521ce74f8466906707f429f88328caf21cc37d89a713410e9e4a58657074d22d654089e30df625fc1b0420f841e080a311c9490c4522be4948ac91c81214e12b81328a672a1c45d85328c4728a4311429990a60a6216bca9113760b5c12e4337852226e2199c3e502160cdc199489f95e2080a43bc6c114fd21ce316874d02da12fa0cec23b033921b612488471609218e54185e113bd20e6539805705f6184a3c1cec10b9104d60bb813488a724547584451811603d219bc451066e114a3bdc6c90d8e0ae2037c08b00dd1d7e54185e1107d1ce65a988c1022e11a414c470b846217941aa46f585ba1f7407646db99fa227c55d42498d0a2c141248a368d9f08c42db88330cf317944ed466f927a11a42c74643950205a424e80b7097d100e539811b080517a614385e8834f1c3437a40df81ae) (ReplayFast.packedGroup 6 0x1940a48591018e164c3608a73117e00c440e809d13d2024c277875700ce02ac53d857f0b0e2c5432f80d7015e0b6c18640b383fa085401a88570b1e247a057ca790d8229cc35a8a710d8e1b243c8848f0e32100419e818303f2032c05780b30e1218ba04eca7f117e29e43608a730d6a29c436380c70d92019c0a480ab14f600c440e879100ca16442c38593162a0e8c41183e907ca0f6c3ab888f02360c2c01a836303fa1c6401d809d080203b43ad89b8814729c43188416813b29cc4118a710522032c0bc830b01f600b40228203050213544ea406794fe00c440e8067014629c445f8149015629ec53c85910b0e164c06386c101fa29e453f86c114e6019c54186c90d8e0c74018881d014629c40558a7b01fe08540c780c70f2201942bf8b150e361cc41a68761150205b42a384bf020205b40a48a73014e29e43c885910b0e164c3008605036200ec31781dd019202d409e82dd0c3a0a4413e82bd028e0272080c5e703f903f653b880707de272204ec4571521019e5418149015629ec018881d14f21e4403285910afe161c2c98a7f0c02181458a80670d0627cc538809d14e6029c1d187570202151c194884d0d92031c36380ff063a063c10a8731069a1d8459681fd02da12fc01d862f019202d409e80f908720c2c20383ef034203f2033ca7914fe019c3608a728343016431f4101806202ac53f8a7b103a29e454083cb01ff1b243638108813b29fc3608a7880cf29e453f86c90b2605240808a710746019c53b80ab006201942c885870c02181404e83d907a210bc3b580350076259c57e832e813b29fc40e8a790cbe035c1588353066a0abc363854714e229dc0d18a8314f629e40848215013a13140d081fd05ba1f5c0148721082d02765388a77034629e43c88215098a06840fe8525013a0a4430e872b107502765388a77034607dc38e820707ea027404680ff051d105e18586fe82130c740ff83590ced040653c86b514fd019e53c8a7f0d9229dc0288067082e29e2033c0650292019c0558a7b0b22161c2c98a7f14e20e8c3b581fd0842085401a83ef020204241ac808d089e223a0a4c0ab14f629fc465814887eb29c4100871d06160dfe046888e86d3232c49a432188961e02055ca7f06d2232c53c8791146602ac5258a1f130626040da40ab94f20dfc0188b151506156c1f680e310c60d2c5198a7f06d2232c055881d0b22161c300860508b60b24190809d084e24342178a1a8643116c0328a7f006a080c0e6804d0cea0c821bfc73f14e50da61b4893d14fd0da653f88bf1466161c018881d01560da42c8837f014e0c3c03288f313d211040498035132a07321bfca7f14f21b04539414f887e053a1b4ca7f0b22161c01883db061e029c33a8a72839b18544ef40ab94f229fc35a8a70814722fc4064031806224f453f403194fe00c445f40498e6a14e2018c03114f601942bf8a7914fe2c5435a86c114e229cc024862b014607f415f8a7914fe1ad453886c114e600c453d80490c56019405181fd006a086410a81b50eae1b1c06386c90f221c641b48813145e151c24d882f103e11a43c381cd01550da61b4837f0522100a1bfca791376240a1b4cb15028214e215fca810a8e0c92055c76d0415028e53c8a7f0d8229cc35a8a71018e16442c980a300fd012653c8a7f0d8229cc35a8a71018e00c453d85910afe164c58a836f0a32127c2c780ab009229e453f803114f60db43608a7300ca019a024c0490d8e1b243c88215036a0c943c388fd0389012630a80130c661eac0498a33057e1d24541866b0f7a0122192c673150107165178719143d02ae0188a7b06da29e453f86c114e60194033803114f629e453f836f0b1e1b0453986b514e2031c2c8858708360dfc01e803516461852033c09d01460da2018ca7900ca16442bf858714fe18043028b1508e21a0c033836f0a32149401888bf1466205c49e81490b1e02ac36380c70d9229cc51988bf14e21e44016897314aa1c6c38c8a83143e029c2108115012e17bc21f88d50d5e13cc253835c8157233432440978f7e29ca01eca7302360fd2018c0670a62149428c836f14fe11c43418a7114f201942c8857f0b0e164c3008605162a025c1068029006200b401e8a7f117d00f640b8a73127a05242c781c50bba2a0c01e880f0bba1b1c38c874508020d3c1f083d509b2138c3f080ab147d00f65408acf13f6153427485b1089600f20e2ca7314f2052459a8a7f0d8e1a0c538879115ea03f43ad811d12261c6c19e8a830306208c4cd84e109f2071204bca7f012e22fa0e2ca730d0629c453c80fd06161b1c28540fd8d0629e43c886ff01f60b741488324812f16442c3859314f229fc40b883d14e60e8c0fe893d006a163c59a406794fe11c43418a7114f201942c8857f0b0e164c58a884d00ce29fc45f8a7f08ba29fc49e8a7f0d0629c44268a79102e16442c385930b1e031c40340678b6a205c53980fd146624f40a489c90b1e1b2406386c7119a1d5c324803b0c5620542d2805900ce17744078a8311e606fc48f866b0e321d140e3887b0a7204fc04b406794fe29e436380c702921a0c538893d102e29cc3c88af50eb6019c363875b0d9228cc4268791067a1c6452a87650e36206c0c18a1f038e2a0c06580a70bde14e426e81c480cf244c08d8067044e0cdc07a49139502)) (q (ReplayFast.packedGroup 6 0x4c53a85910b0e2a0c05b8a7914fe24f407488510b1e2cd454740e98d9203f205bc9950afe004c53a80ab00622a0c05b8a7914fe000436480fc816f02e453f8b15006a07f4074820d016e03f425d84bf031e0634428881d0a3214443268109020103a601a8a83017229e40098a750e4a03945388031015616442bf85870b2629fc26281fd041a03f40768a0d01e629fc428826704da03a449e858f01b62a3a079c0cb0e1204cc30e40ed806a07f453884c5015616442bf858714fe2c5442880ed10a22a0c540801d127a0ca42c784bb0b722a9c13f821081db080c185803901e6209407640af806a02ac0098a7514fe0004428881104ea02bc0fe834f040624f42c7849f027e21ec4528a7b00a60e4209bca8114ea1c9400083270f5e12e43a5849b0c5104665408a71134617a444a8103064e12e428c872682072a0453881fd007200dc4b38321097d02be00e803514e202ac53f800110a213140fe80af00721fd44b34101869e158a07eca79072e0cac0da40e994e2080c1858045007203a408c40b9802629d4018857f0b0e164c12d80a7017103b63fa80ae81d31fd407940378072011428d8519006d02b63c880ac81cb29e435a8a7e817329e43c88709052209f2057c30b006a080c0fe8045022101b653c86b514fd019600c806d095d00c601880ab14f229fc03287990f2e03a40578a790d6a29fa057c0ed14f21e445388091031202e453d87970f3202ac2c8857f0b0e164c53f8b150192003c061836d00a624f42348a5b0cde203c357849f02220d3c44480af0a4e039401b40ed94b629ca074ca7900ca1e5c0da8a7e819316442c38593028607f401a807d051207e205cca790f2e281c53f81b514fe062405c80c90d5d0196055801314ea29e453f8065031203a405c80ed14fe21540c788e511c21934575887b027d03b606486ae81d329fc33a8189031a063c05585910b0e1abc1a78a7f127a11a424f8a7314f623fc46f40c994f202ac48d8a730b22161c53f81c9080210c449e88f4817329e4055891b14e629fc42a858711c6239c2c7864d014e1c32057c8d714e629ec4ca815915b618541b480e880cb004c53a85870b2629e453f86b5018e1b0436381b514e61cb4316818300ca1f5c30e8291014e09da032c62d030608545398a71006202ac0098a750afe161c2c98a790c02181458a85e703fa019412681f880cb29c40488a7311ae22d4057832900c902be538809104ba235c53980af116a29c4048825d0c5a060c5398515017222d4090811f05ae1b2c28084c1145a206c4f18a1f0cae2a0c2a8870e81730a1407a80f1004e00a4012844b02220b5c36583ef1392075c53d40af861603d401c84ac80cb0f943344031802629d453c8a7f000203f4057801314ea00042bf85870b2629e453f86010c0a2c5436486b5018e1b0436381b5072e29cc396862d0c3a060c16e87d70d4600c425580ed15060d2405c403184ba235c00083970e5a18b40c18065020218b40c18a710ec22a0c14280c9059200c2080c60314ed03f645a81b481db0e5c3b0814481931304059c51109c102be53c85930b0e0a440008a7f0d8206d43e287c714e618b40c180a704ed0196193852b00c902ae53f88be80cb207419384b113c62a02018c32101e1004e0188013150215fc2c980af0062004c3918b151502151c4b980e300ca15fc2c980ab14fe1ad453c40ab94e2190c0458203010a1d5c53f806514f2006401a80b300262a0453f8a79015629fc45f8a7906de205c49e858f0f7a09a2055c0c9007205ac2a382db03ce010c05540c98d6a29c2059c1fd010a1ad453840af85aa29e453886b514fd02ae01b867514e501ee04988d6802729fc0098a7910a2213453d806514fe1ad436081b514e229cc10a8066802700c403285910afe164c53c8a7f00f6206453882db015600c453c807b103229c403285910afe164c53f86c114e6004c0188a79103229c404882db14fe031c3608a730b2615fc46b8aa4802724f42c78161012229fc49e86c114e610ac1c18a7b039a028400940ab898e28b449e881b0126286c0f0849f037e1b243638acd08562c4416a81d314e61c64159816d0c961a5c0e881e908ca02ac4938079087604da055ca7f127a0e0c53d8b23039901ee53f88be80cf179c0e6403194f229fc0648a7900f6151c53f8a81006225f44bf81b4806300c440e807b0a8e126c0558a7b14fe21340578a81145e1b4c38280ed00f6151c5408a2f00ca00c440e849b015629ec53f8a79103229c40578791143e019c31289a90da61bf4288851915ba16442c38b150166030c2d281b504ea10041a7842f011e138a076c93d02a903263608a72816716442c38a7914fe1dac20081b4815f2a0453c8a7f141e1b4c37e88ec80f7019c2c98a7914fe1b04539807b0ece29da04ec18105f60a0a03dca7f127a29e453f86c114e61b1c0638067029202ac53d8031103a01942c88593117e28cc04e89e911e6024c27780b300ca29fc0638a790d8229cc45f8031103a02744f48093146623cc35a8a710d8e1b2403380ab14f615fc2c386010c0a2c5401d80af087e01ec247871b0e32032446a855109e613842718183069e040c19e40c981c229c407a888f05b22c342a8821d09e60ccc2bc407b88820384538803b0616053c101888f008a0ccc03d40af94f229fc35a8a710076) (ReplayFast.packedGroup 6 0x12542cb84930b1216540da81fd0eae271453f8055109a29ec0e686c114e501560c5881514fe078424f8a7307de01541b285a514ee1d6c1e5806501290e3e53a88b514f20e740da824d94fe063c0c681c10ea60e3c1a7824d14f50f460498748847f29fc49e847b1502121c54188bf073a12542cb84930b1216541b7852f0a2e078424f80c7036a0fbc1e8880703fa29dc11f809687a3029403f41f7802612ca0c3c18703ed0a5614a8ccf035622cc6548ca715ca33421e3ca7714ea069439b43bd8a422a021dbc1870ec10e8e3678a86873b22fc1e3439984621c021c8c8ab166103ce45580f2871f296c53f42b783260ada1b4c679150d0c261848a8686c3151c1b0436594962bea1a9c9ed14f5085e4bb8216815725dc055433d8d6a29e2199c70b150d0cae2268984862f0c5c54342d385a629e2004c9f100110ca645c8a8e817f28745434087876e021a04bc731012d023604680be864f0ee42df432193ce188a189c8c50bb90b661b6862a83830624357411982320702124c24913310ace4b88a868563007400c820e855f008c00f820e851f162c539428386860c2a140c9811505078e07c8b0d14cd075e25f81d703c509fe2b68a7884db0d0c0bc830a84b70e64023838e849b2cdc539423790b6039a108ca51150d081e2ce8a8683ef2a0c3888761131219020f4ceb51dd6243a0f3ca8309c62b6426f41d988e6080c267832907f1075e449880283ab1bec209874b0c5107460b6899e83931b0453f413593c629d454287570269070e11987910a3907064368998834329d4392805c82931c645434147945a2c9a043c0871329051671986cd12a21b5c37282c10cb6172475c8ea908d6258c0a1c4091c8904f637d832a826f005c00883070bca106a09ac49b0a6904ce3538a7882332c14307899882131cd453c40e7997629dc53a8ca70c1e2bca064c9bf09b102de2a8855911a902ae40883bc806b0d3c41a841e806329cc09084570225004e53c8a7f00261b0453940138afe164c53c80130f2202dc018800f002e00d406480aa816f29e453f86b514e102ae2bb8138806302dc0188a7b0ab62a0c53c80130b221e5c3cc8a110156161c53f86c9036a11a43578a8f01cd02de018859314f2004c2c881430f2e1e6450880ab14fe1b240da8a7b000207f40298615016d039e1a788de816f19bc4c986ae815f025400f806e80cb008400f8019027201bc19b8064802729e40098a75016e29dc3928a7f0d6a29c42bf8593015e040c30e82dd01ce006400f802100dd039e53c801314ea02dc53b80af14fe040c06386b514e219d401885910afe161c2c98b15006a179c53d845b014e056404a833f018a109a04ac4ad0406127404a81f8818b29ec30a845b067e038407389110f6102be53c8a7f0d6a29c42f3803114f6116c33a85910b0e164c58a8291014e043c13e804d00a60a241438203006a0cfc3d880e1084d00c653c80b714ee03140558a7f002629d43928031012e17740da40978f2e0c4a018c031016e031453c801314ea02ac2c8857f0b0e164c53f86b514e21b1c36080c7127a213422e85dd0b1e03b40da80a70df217a415e809705220164223403194f229fc36486c7018a0c7435a8a710156004c53a85910afe164c3008605162a00c4057816d127a213422e85dd0b1e06d40b08429085a22d437d86f907b612e42a082d6820729e43c88708818b2a0c0098a75016e29dc53c8a7f0d6a29c409180ab0b22161c2c9893d109a11742c781030026329c45981ab14ea29dc3078cbb198a2c146818a7914fe1ad460f86c1186a21bc67f8d170ade002c3558d3316160b442b38dbd0efe1ae40798dc50b8a1af4760845d1c4a39343068a9914d238c4366871512c60bd406289e301fa2bc437440c59c9a004c53a8a7f14f2117453b86c90d8e3b0436086b51a6632ec3078ca70c1a36f460f8c3510de03cc6e28a991c4a22cc0d58cc5160a340c67f8d170ade2c2c3bf85c514d238c438a800b0d560b442b386b90d7a1b344b182f5018a36f42b38a770c1e32ec6998af10dd1031607e8719015629e44e48a7f109a24f4364801314ea28b440d813f10f61abc0da83970826120c0628154820729e435a8a710d82031c3c887090522032c053810182f20af207ece250e2a258c7508a831d1e11ac7548a810dc60efc2ff40f396622aea076c93d150228b44f18a5515461482074c3ef12aa1082072c9510dae17fa062c1c3038200c205bc0ab0b22161c2c98a7914fe26ec05b8a7b0d6a031c360893308c229c205cca830406133c09a40b79376272453d40af94f229fc0488350806f390c494403194f229fc01886c114e500c60728a710122039453880ab0b22161c2c98a7f006229dc01b80c7015e213449e845d0b1e201a057ca79006229dc4dd8a7a806f29e43608a7e8063039453880310156004c53a85910afe164c53c8a7f0e4a02e44ca8289006e278c0578a7513c629e43928a7f0f221f5c11b8709145e02b41ce86290fde1b1c3a589af10a220444d081d9078224ec4ce81d5093d02be09982870b1a18a41b28651015e0e5c30e86c70e9626ba01bc0b715020394538859114fe164c2bf801314ea00c44ca80b914f2161c3008605162a00d408c87910fae1c241ce80c70d8e04dc0fe80c5006e1f4c44a40c5897e133c41080c5020502de0728a710156))))) (q (q (q (ReplayFast.packedGroup 6 0x161412c817d14fd01fe3148a73014e031c0728247077601fa072c0c7141618a4539802901a629d404b81a514ee20e46e88c35020a1a7c0d589991a0622446998b0b1a122c6c5138abb0fd2377c00586ab05a215340098ca9024628045ae81a7012e29dc1048cbd00262a042548e8d1a12292c24d839d1d3e3b046e88a7b1c4a36f47268567103237146fa8c1f1bb61af428384f109f629a407241a78a0a20741b08a75034614ec0a041a594ee133406740e59c621b1407240d3950228345008b5d0e9a1bec4d3841880532a140638a4b0c5229cc0148a75186a041434f81ab0016329c1248d030d5622445ae8a0d0be6282c0d281a7042a048c0538e251a122804009847b04be29cc0f782150c2a29ec53f836f149629cc0f78215014e282c5238a410be624e44e4832107de034c1f78a73014e0a3c0168a770ade1c444f983c11639034e18380d303f9097e53f86b5183e065c51389f505a21de470784e30b0a16641838e4d04be2d741a6897b072a29da12fccf50bd211241ec868b00be1a4c699862d08261fa456582431d1e15346e3828907ee171435f8a5712a238c412f80cf14ee183c65d8e8f1c9a069c02f8e4512c611ac1448a73024630d40cb868b020a092451384490d26371c1ec862d02da11ec4f988dd057a0d1400e8005149a082c36f8ec11b7a24f454c82c7037e17fc40e8e9f09d612ea12fca7b08b6014c1a28115067e097a271c5f3047112e607184b8868b29cc101830b008a044215ec3ef1391033e41c828f019e29ea11cc2310f8507be0538247077601fa0eec2d90689033e1f789c88053031c314821514e6029c54281ef005206c418380cf048e01fa067c629018e2a140f78029036208541838013047100a65428a0d03162d740c78a77076e151c23d80130be6292c50581a50ed214d429d8a7b005228340c58b5d031e0edc0b6854708f6004c5058a01069a04f416d8231096625cc271825914fe20740498712805308c40b6821514e6029c0a080cf00520eec03f402983fa29fc014802d1392077419b856e83df2a142a3847b002618a450580c71072068c53d853b046207ba0d2c72b0e6229d453b8a85034a151c009847b02ce14ec53b883914f60af42cc81ee857b29dc41c8a7b14e60bec05382bd07de27220f7c1ef0c570fbc4e446298d8229fa313ca3d11d108965388021003e0c2c112462594f6159c6e88dbd0efe377c6fa86bd1c4a37146ed8af9156906be0d7863e8c47082453b421780261a420aac77102a9018e42688d3042d011e02380630221188654385b708ea08c457045ef8b7615ae2b88013090e169a278caf914da294c350446388c615ac278434588b60d122eeca870b6e16021ceca8503460e722dfc2db0a3916e64b2875e8b6b2a1c19c8b5d12dd169618e8a86830b2a0c0bc84ed030912265418489107d167671c891d1c75139e1d784e68b23374c2c845978a9a36f43bf45918fd216422c9c01d067e109a2c8cddf10c1119623584648b1716dc19944d78bc6135a2c3c5870281162617e84f08b0f2074475458394ee32ec30785208aff224458545798d3e32ec662811914762aec69945718ae22c541aa45778aa21564548438f88f60e3a2b7c3ef12ba2a3211bc2370d1515b649e8aa28acb17942b24079813e01e413e4565875e2b6a2aac1370e3d0b9661a8a7314e2048c172419d892206722a6c6b70d72294c6ef45498bc227fa1a2c1fd060e2ae209bc45b014e0d1409b4541858a1a0229cc1170d1d14be46d8aba8a570d3c4168aef14f514866628b048a33045c4e44517820a0b1461a82658d52307a12ec09104ba09944f2451592ea273226fca2f0bda2a0c4ba84de82fb024c0be450b89ba157453b87250cb9141636e8a808a0330d41be8c1e89f306c44e844f39a2a34aa277ca7b1ba2159c58c407980d601e4210443f8f1610fa274ccf5089219fa273c5e10ffd138e3bc854889bf17cc2f2862089b317cc30f41af835e18f2217c1ff08d210ba26aca870f2e2732259c5730b6e081a258c9e30e0e1f92255c86710ca189a0adc15b14c1129e0b18898890729d43eb880885930b2427984f911a911de05386c114e50f4638383d082f705ec518447182f21382232cea90dbe2ca2230c8bf0e5d1176541855109ce079a1acc02106b101c60b18017047a16dc03843ed9506156c24383ec884f0ebc197842688971fb414882ac888f15cc2db88bf040d018605a8060887f1e244d9820e8873141446a442f8f6602aa215c31d1399107e2f083af1045092e54388c5157d02e654184730aba092c539847701720c2c025c04b01f5105e0fe860b14c510063308e9e87f32a1c45f8abe87eb2a0c239880484ef2bb413b420184661e4410043e98696116c21343d983061c445568a7687a329d43968626873b2a142ae84870a750e560c18a30871f20742b2437f94ee199c4f9833086c72a042a3836286b329c4185837f04050ba61ac8a8684030b6c3fb416794ea059c100862e85032a0c1a586f6847f0d3c1a58281038108de1628236832f21bc1748a7480cb06640cb81230aaa29ca02ac48108f616542438a81150629fc45f838f14f229fc45f847b1502121c541859509020e7412680c708f62a045168a7f117e165c2ca8055072a0f443364055847e29fc45f847b150228b4240893d138a287c2438a830b06) (q (ReplayFast.packedGroup 6 0x2e14a800a835706ac68042e58356340a162c1ab0015065e0cb8688857b065c34542b7832e33fa0fac2c50d0907b6162869e820b041434241eb83da07ac0fa8375109a04fa155c51914fd0986541827908e1097e2158a8682bb0e440ae4217842e292212cc4fd15090936418852a849713e454242498a2a2a1a0a3c147150d08f611684a683f728e40fd42398db22a1a10dc18d049507be2308a8683af11d41cc41d383220ada0b6ca870bca091c1dd857082c715c45434071801e01c208ccd33058a1a7c0d58163023205b20d2c851119202aa0b6c16d034907464a48c34836f29d43eb83d0834f1aac0d341a593de069458541ad961627ba0d3c57f13dd06966818890830f342422486ac8303041434f417b9a121124279416f830205ba0b6c00b1a061aaa0b1ca73186a048c0d941318ae616dc05f40ff9002086c10e8b0e81ef22fc53f40e794ee1cc453b87ed06fd039635a8a7e819f193c53a40c58ad206b418840bd80a60442057c2310bd101f653b89f30ee60a9c1054015802a003411e8b00803b007453986c114fd015625c81d6809f1bb43b7402994f6116c0fe861500a600f41c98114803b00a40638d090bca013c53d8a850026015453b8cbb052a002c03e8e0f14fe1b0436386b50d92145c45f8a71183e0b9418e869f15fe02f46628a3719ea340c4488a3b046211242f3868b0d5627d434982d10fd215341fb80af0b0a0ee46998acb1b8e171452b801d0d921e5c1cb880f01fd007650f8a2d15023a3c2f4801d0d8e1b2418e88bf0ea500760da8215076e07f412182891c9a29ec6de8b17139213ec54c8e2507de1bac718871510860d143668963059e24a400e8a6f08d63a4c52686ef0dbe3aac3fc86f31d6a123420682cb15a63b0417b40af80521b1c364831d117e004c0628a1f0f2e0e5c07f872901ca02ba062c0130ae628b4057c3cd0b4d02b63ab841680fb29fc54283af0bca08c40fb8a8100261de424085ef009e29ec02a8a7713e600a436380af0d6a29c43638a85075e179403e823103ee2a040098779090216ec02a8a7711da234c50983d9082602b41db40af815e018c0da40af831e1e5c0c38a1e815b074453a407d875e015453b8a85002617940148a7f00fa2a0423d823880fb1b1c364831d079623b4056405594fe2a1401480c70d821b1c35a86c9063a29c4118817b00aa22fc2f380cf03f901562f286c9002600041dc8493072e169c2b98a1f117d013e02786c114fd013e0578a71018e2a1453f86c90d8e0c7402788cb002600a405e807d009e031c05d80af14e22a1453f86c70d920c7401480bd19760a5461a81050d3e331408c8d031122002c3558d0905ca289c4fa82d10af21fa42a6845b02b2029c2f280230b26383c1fb80a708b617940118593063a29fc4658055103628b452a8b2f11f224ba02ac055014e116c2f280230b26383c19f8021063a29fc05e85e7018a17dc0098a811d1e293411c8e4d162e0ee46de85911b8a295c69986c31596254406a8a811c9a11ec74785e70bee17946de8b171532374c70c86a11c661ba472286ed12c6390423589290dbe3a4c75587f901ce116c15284eb137a05fc1b340e79d3e3a9475a848d081a0b2c5698ec105ed01f6073823108b605642f2847b0b6e08e403e809481cf2a043d18b2f0f2e11a41e140d38046164a062c36f0c2a085419481fe815f1ad453f404f950a031c0148a7f0d921b1c18e86b514e2116c05385e5015e08cc3c88a0714260e5c062845b02b229fc2f2858500fa0254011804e818b106c1a781c0815f116c0ac831d017629dc2f280d30b2a22a42c285990776287c5168a33150217a40628a35026202ba069c0130556287c2b98a2d079a0eca03ec45b0bca0a243a8803d093a014c03e8306818b2a0422d80a70bca080c07b833f00fe12ec20e816d02c6025c062831303fd02be0108403066e02ba014c02914e21ad453f40bb94e6015c2e0404f814e159449e880f047e23cc20e8b03009d01fe19f80e1083900a6542862914e600a40638a7f036a292c00986c90d8e01fc11880a7141628345008b5d148e17cc42880bb0b2a0ebc2c2893d0626203c0e0849f110a23cc53d834f134a0fbc0e985f50f4a1ea45818159083a25a432580f70f2a10ec2ba81b7040612bc24d81690522125c25f861d13c61cd41e340bb805229fc0da8a0b16ba292c126407f889234243148c35020a1a7c0d58cf51a023454695800b0d5a01fc6538249147627d41688a7501a6039c34586930fd2153453b860f197629cc52582310052048c0538e25141628042f980c714fe39340da86b5150a307c2748d331b8e171435e80bb14f62b14760845b152e29a40ac88431c6224a4362871512c60bd417381a50ef60d3c59b89f9083a161452a843b088202520d2c231149638945058a0d16ba2a0474784b3042e17a47498e0f14fa3aac0e086eb0dde1b8c4db83f081cb16dc4098a8081a718a4014883914f629fc0da80bb94162d743a9407f94fe18a4014807f150229cc5258231141628045ae81b50ef6018c408834f134a29ec59b8419017605b4072407f8462282c5068a0109660b545428547071e111453f4029950a292c0148a81018e18a453980d300fe05b437e82310bce03942f980a7042a29d40ee8a7b05b6282c53f86b502fa226c13084ad0c560d92072ca7505b6) (ReplayFast.packedGroup 6 0x6ec2c182e514f21f5c67a88911616069c67e8a770c1e32ec3ee8c1f0a82138c1b280610cea18346e38361064629c45398123186a3bac017802b11a20e8409e8e250896116c7188ec1028627cc15381110ee6047468484a10a321124722829315f238647168e4105e611ac42c8e931c9a24a20a1ce0f1d1e2a0454183bf1b7a39340b7413d950e24f41c140f99a6606c465388b314ea06ec2c182e514f21f5c67a88911616069c67e8a770c1e32ec3ee8c1f0a82138c1b280610cea18346e38361064629cc538802f0056009c008800f041a137429185130a4e3b040a18a79150e19d453987dd14e20b7477586a30dfe089437a8dbd023e251c2268a990b9a0e3c07c8a790fba29c4226867514e6047c428884d14f6156c2a98561150620a42e18515150210e207cc171027a156c2a98561150614544ba824911a609d430f87f5069e17cc07c80a7083905c6726811d15023a3c2e58a4d02e22a0422685530ac210e20b8ca7b06b62c4c2608e9e8287383c0a18a8714f2051c10d897f15e9050e747852b0ab62a0c0b8851711a20e2c1d08111023a050c28c41718cea29cc29e855b1d3e3a3c54084dd14f21f7433a8a7114e63bac08e811b149a1e4c2358a831a6622cc2c182e514f21f5c67a88911616069c67e8a770c1e32ec3ee8c1f0a82138c1b286750c1a371c1b0832314e229cc0918c351dd636f454c85cd1c320e3c719817114ee050c712844b0e2a38b43b981de8a7b116c088452b9d1e383c76088b30b060b943eb8cf511222c2c0d38cfd14ee183c65d87dd183e150427183650c1a371c1b083231dd637446ed83911b7a1d3c54c8e1b009e1bb47198e470d9a0bcc167846b05f23a4c72689288a3329dc712844b1c621dcc3668ad51c8a0b3a28bcdc71ba62b146ed8e19071e38cc36682cf1c8a391c27dc5f71c4a38b226dc67514e6048c61a8eeb1a662b1470c8e3302e305c42fb8e4508920bcc6848a97009d05c6726817082871b1c12f413d9c9a251c5438eeb14f613ec1ad8e1b06ee3894719814305e624a420486bf05ea136c09e8063036913064228a18887310e426083e48a2b2a1c09e874288c329e4363825e88bb1b0453c427d852209f221fc7d70f990d1653980c30689059e53a854702cd10f6010801f00320b743eb87dd00de29c221aca7b0ab6118218ecdc50639015e02c8056840b068c102442394e229cc0918c1f186a34cc53a860f194e342428340b5883a2c242114043816a010c10141f7875e11ec0fb83e287d32a044bb864a876f187446388ce8763151c1d8438d871a2a4a1d8c1b10a6d0a8653a87d705410eb66e385cc8737151c4b943998a9e22fc2cd41bd87620eb2094c2bd15be04a44cb410990221c5a030c1bd021229da021c061008604521c2ceb113ae3aca1bbce251085035606a88ee864716ac078837e84df07d42c18ca884cf0d2c2f6845b1429084e05383e882df173454c83911c3205120a6ccbb07310516750814508cd052e21f8ade824f0e841c880f194a6376a020ca73014e010204fca7300a60ab2044c0a507620222040c9510cf61e4c71285ad08d501ce0bc84e4808f29e4541834b08e6129c03984cf0ab60a04023808114fd011e539845b009a011c539836b1032186c53840478736031c02340818d8229e2039ca7f00e61b0453c40739506156c239828100e618541098dbd06da17b40b78cbb001630d41cc83110d560604539845b1c9a29fc760809f025229dc1a584a7107e0efc53c8d33073e1ad406386c900ee29c460f803d04ce09bc28c808115fe14541c283771a12105c68e81270ce2383c6e98de71a222c2c1838a250d7628245438eeb0b560e846e283b71bb629d457c8a3508ce0ce438c8e8e80e729cc22d8a7f00e60bf453c80778d6a031c1138a7080e72a0c53f855b069611cc191845d0a2e14ac0398077086a10f4365853d029a052c07886b514f103c606380f08a5729fc53c852b0d6a29c2295c13914e51466539811b08b6027c541855b08e60a042f6883f1322023426282670225145e539845b018e04921dbc29104de0edc0818ad68a2b2b9c42082b689fb2a1c1188238809729cc08e804a89f3029c3b38ae910f107d60fa8b05146e26d42a044679c1e3a8423344f385221fb408744eb9486083c56f44e38d2a112450444d7960a211c08244bb85ce2acc43844af8b96267a253ca830ab6079a02bc057093112762b98a54892f17841a58aee862b242428f831489270ebc2054471848a135a0dbca7513c606da1fdca870bc20fea180c301081511861a5845b0825117e4e58a7488572c2c2cb441785ca2242209ca7b0c2a155c0fe440b8bc608c42f743ff8a822b7a1f8c45f0b110f4618385dc836f19440db43cd87de25542a443c7903624f443a435587fe102c1aa40b1949a1b7c37282c10cb6172475c8ea91d3e11d405843c39a2216ca0b7c16f15050ede17e8b24876722fc54385b715410e766998a75194e183c4598521035904160828b05146e26d422c43998302331451b8583195211621cac2b715ce0e4e654860f0c46329a0d3c6a5034d06b616282e50d5622440d64029805229ca0d9c18103650e466fb8a56871f37dc534437f9bee1af21b7cdf514d10d9e3738a6c856b0ad437443658fd215321b0c7e91bc10c863bf854c863b1dfc6f04295852a3402188c2951a05))) (q (q (ReplayFast.packedGroup 6 0xcc5418a710102393445f8e0f0bc2389465388b30b060b9453b860f1976307c2a08ae70546002c3558d3316160b4453c8e8f1502009c684804714f6374407c8233072e1e4442a891b19ea18343fd8a73186a11243e984e3023a046c091836506f6371c53e80d507ee376c35f83a115f224fc4a88e311d8203f207cca810102011c6e88a7b1a12018401581bb036229d40198a8314e2393445f8e0f0bc2389465388b30b060b9453b860f1976307c2a08ae70546002c3558d3316160b4453c8e8f0cea29cc61a8423024603cc1b2837b1b8e0fdc6ed83911c621b344a885b7046211243e980f908ee0a442b789c881f3040c30e8cf5087a0d9c06a893f1d8203f2040c081008e2a02040ca7b162d01762ed85d1152100ce0dd8a7714f200bc0158061010200cc30e805d089629ea055c2c909c101760d881bb14ee2a1c53c808100c200cc30e805d036a02ac7478a811c9a29e40308081150e00cc02e81b51a6606c453a81bb194e22cc2c182e514ee224458581ad1976163461a860f067a307c5398a71024603cc1b284231b8e0d84191861d05223424775802f005608342b38ec101f211841a68e2519ea0ab42248dd1052624fc57c838f06ee2c8207cce8f15023934539802f00562a0c75083bf08e62c5c71282ad014e17b407d8ac1023a046c29384cf04c20a0c0f340ab94ea278c0ea405d810201842c68033067a29c430e802b031e0a441068a73014e15bc155403380c206c40dd8a77150e020453c820d072e1e4407c810d006600ac017823312fa234c53c858d14e60044007800d10a209d41a7805d10a225f4469814280bb01741a78a730ab6116c209405d950602ac405805d055a029c22d85630ada0bac17e86b502220d5c2a989f914e204bc2f9826b0bb21d0412e41438eaa018c084805d1506099c2b6410d841a06c40dd8a7714f22a1c07c8a7b072e215403080810b1a25f446987550f2e29cc13a80631506029c2f6805d0ada1c341f782aa80bb29d44f1805d0ffa2b8c10540f9950e29e42c6820d072e234c017802b004e214435a87fb01f204340d88a7514f22a1c0dd8a770b1a29cc10683970f222a0435a8a71004e00ac01788d310a21fec07c845b02361ef45268d331976329c61a84590c1e22cc2c18ae719ea138c2248d0915be290c6e38123183e0a4c74782e511222c2c0d6836506c20c8c77580330022003c00689811d820c4c19481c1158a38941a78a97071e210c1528e3108263a7c36687150a4e2aaa086c047150103e66998a79150e1e440dd8cbb0362329c53b858d186a116453a860f1166160c5738cf509c611246848adf1486371c53986b514e2048c60f829305ca224458583611ba20d9c1c781ad06ca0c8c53d8567127e386c1068ec11d1e2a041cb8eeb0f7a046c5268e4d028a0c4a06cc2cf08c9020653c87c1041a02045438147043625fc3a14081804e00bc16e81b114ea29e43ee8a870cea29cc07c80330022003c106800d010229ec06c86a30dea22fc1e783d5021a10d42b1823f08b62a0c3a180a713061364210410d94f219d4539843502862a0a040c20d004e00bc0d88a7514f22a1c0dd80610cea29cc053817101b237447078081117e03e4653802b1d82043409ec3ef139104365408a790cea1f74538813d021a097c0c5818d0e85043653c8a8714ee19d453987dd14e2044408e88bf040e288c4f98d330fae33d4459858319fa183c65d8c1f0a82138c1728891161618346e383611bb60e447478a81034e0d941918123186a1f543ef8eeb1c4a029c718810d0d9a0a4418f87730ec62b5457c8e451a1238641678449127e08a209eca8308e604f20b8c8bf0fba29c416e86a3079e1bd449e884d07aa1fd422783830cc203a4363873d1505020653c81b114ea1f5c2248e8f150234cc65388b30376160c1728cf511222c2c0d38cfd14ee183c65d87dd183e150427183650cea18346e38361064629c45398123186a00bc013884d0a363b046de85670b9a13c41c78d09056a386c71986cd02e21a8c2e5843f09463ac40538567127a2a1c45f87dd05ba3bac35183cf0dea39341c183d50fea100404041719a6629e40d88a750fae33d40dd8ca71166160c67e8a770c1e32ec3ee8c1f0a82138c33a860d1b8e36f42e682e511222c2c1b084f1071e069c1b283231c1e03647608e8f1dd6146c6de874f09e2386c02786ed1c66391c36682cf05e611ac17c8e931c9a24a20b7ca710236114209eca83150229cc088811d0236133c25e81e701ae0c2c0bc85ed09c103660d881bb0cea29cc017802b0022003c006813d01b23b0422d8ca7197629e46998a7714ea183c3eb8cf50fba29c460f86750c1a22cc2c18cfd0a82138c17288911616371c1b081a706ca0c8c5398111086a2a0433a8a73023604745268dc71ba6376c562838f1c1e3a3c28b8eeb1d3e1e4c26d846a82871b1c12f40d99a6629e40d88a750fae33d40dd8ca71166160c67e8a770c1e32ec3ee8c1f0a82138c33a860d1b8e04f4172889116160d840d38365064603e45398a71005e00ac0198011001e003428d852d1d82116c20981430cea29cc22d811102362a1c45f8a810966371c6e98ddb158a0e3c7078e8f0a2e19d45398eeb01b20444185811d108a293474f86d7109e3ae475484db08d5050e1a58a82827b383c7478a811a6606c465388b314ea) (ReplayFast.packedGroup 6 0x38c4362434d9c62391a19ec6a50d590b1616286aa8017002c35543379dd61b92197ceeb0d390cae775865a864b3bb437243239dda1a7218dceed0cb50c564828314805300a453c41f387622a120dbc39b150101de360807682a7054c0db41eb83e607aa034c60100d102060408a86845f17ac1f84089845e0222182c5371509065e15b8196847b11e411e421b8312086a15bc1f5056d05a661a8ca7020a307c0b442f985b605ac04582f885ff1ee460f42f9846216dc55b41b383662c1217bc3f70d8509ce1398a2080a336f402842ad8d82031c20140d781ae2a020f8ca7b0c762d44182403594fe1b0401a82b514e5061e0058186806b2a0c53f80350f2200742da41a39b7a29ec6e88567075500d60e48034833b153c4d54035806a0ad45394167927a0bfa0a5cc1f15fd00d65418035128a052c54385e5150a11ec1af414b83922a0c01a8945150a29fc4dd8a7b109a0ab449e8a73014e2a1c53f8b1507460ecc061858f0c2102760a58a4280a337142774035950e2a1401a84870bc229d4156816714f6072453982fb014e02740ce8050813b2a1c1188ae104a602720b3c1671071014653f83bb118601420b3c6c114fd03c62db88c081b3114c1c2846e80d3152c195403594fe1b0401a4029805209c201acec1150600d454084a91d1a0ab441c8a7b1a6632a44598c35020a105c5858a73014e0bec54385e5035a393453f8e9f14ea08247768dbd0642189411880fd0c060b3422c8cbd07961ac40f8856f055500d67608a8514ea068c1568167150e20e46e88a7b1a6632a44598c35020a105c5858a73014e0bec2f281ad1a12393453f81231d3e2a0c1048eed1c4a36f44268567064228942d580c70d6a012c60f82cd14fa03f435f8dc509de03c44b182f5097624a44218e410e9e38b42838e19197a383c38d89f3075e0cbc7478407006a036402c806881b338942d5836f01e238c44b186c501b10bce38f8216855b0ab453f42b585f613e2156c6b514e10a9e441813e852f0a5c53d40f19c4a1c54718836f01e20e3a146c59f0b3a0a32152c37513c105ce2488172853b29fc36482aa80a327241f7856f00a2225a14bc31b104e082a146c51f05c1097e6e88a7b06f6097a01aca7b006a2bda141c567127d09ae68f828d1a39008e011802101a9067e0c88193099106660cc819f0991098600c801b01a9097e2b383a084bb1d3c37541fb928607ea124c3af065e0c3a11fc45b122d08e66ed817084531a5407c41f989e238620eaccc509ad06ee3c88a8681fb342407e41af8f220a5a034c405149a06bc1f7806882e32be41c7416981f20adc688413386f605c2070cdc501c103f657380fc824f2b9c34a410999fa0f0a070c361024d035e242832481632b4c76082f6810308c41eb407d81ae038405a40618b162a1a019c84b021100be53a81fd0eae20ea014c1330fda307c3848ca903e9003e0308cf5036229d465381bb14ee32ec0ea860f1a66009c53c86c1001d009e68484490a19003e53c86b500662a0411882171c1e06ec53b81b114ea329c4598583197607540978dc7006608c40408a79003a29c4540803300c216dc2f48a73014e11ec1d985e51c9a34cc0d88a75037629dc65388b30b060b944488b0b1976002c35582d103aa04bc1b28361064624f47478a79005e00ac0138011001e003477682390a36149c0148ec1109a159c58b87fb0b1e0e84712811b0f7a0c2c7188a7d0d9a39144a8896308d602c407080d7083901860d88a75037629dc65388b30b0632ec0ea812f08ba018435a8a7880c3108c6e381b114ea06ec53b8ca71166160c65d81d5025e34cc172889116160d84015802f036229d40dd8a77194e22cc2c1806119760754097845d01023b040198a79044a3bb41148e0f06a234cc17288911616002c35582d106ca0fdc726823f109a24f42f28a73150211ec74785b709fa08c41d9851b093e01f41438169053a07e211fca731d1e2a0453d8dd308b605640b8803d149a08fa03ecd3314ea29dc65388b30b060b944488b0b1976002c35582d103aa04bc1b28e0f07ee171c53c8351127a0834760845d14e61f5c1f784f3007a044438480d5068a1ef44988a2107420014526880f047e01f4533895312b606fc490879b0782033a11fc011001e0034562843510e508a601985e501020894540847b04620f8a112c01d14f1077e2db8ac883ab11642c68c3482e3217c1c8414588921b6a097c60f15ce04ba0a1c9eb0ca504be6998d0901fb344407cc449141102060d88ca7116629d40dd858305ca29dc3078cbb01f2307c2a08ae70546002c3558d3316160b4453880811dda2a0454183bf1d1e0044007800d1c9a3b0407e8a73186a108c09180f306ca371c1b08323086a159c58b8e2512be3a841b784671c6210243618e4512a2258c23240fd8d8229e2027c04f125103e630b8a78810329e430b8a83150200cc017802b004e018453880810bc203e40fb82330cea29cc20f812f036206ec53b8cbb00662a040408a8301f219d42118d33194e22cc53a858305ca183c60f854115ce0a8c585800b0d560b4461a8a7114e6048c0798365001e003400884350ace10247128e8f09da0fb46de8dd11b8a28946ed832315f21afc1c78e311c8a0b3c3a78ec11c9a03f2097c30b0dfe0cdc07d410d91020de207cc20d005606ec01781b114ea)) (q (ReplayFast.packedGroup 6 0x132c26d82ca83cb18dc47981e508dd0be607082f8817b29cc22d83b915060fb42dc82c902fe0c1c26280bc85f31fcc3d68ac712c638b417c440d95063a841df84ba830b38e453e83fd03090be649682f884c71b5c131840c8adf04ac1fa42f985ea2c7c17382f889771b5c206ca4f05f30c9417c438b89820e2a058c4bb0161087610e854a871713242068eb5016302c4160410795361c7a03cca7308b6029c148827d0196184c03c8099020d0e1e23b838b070e106a17cc4c905970c6c160428d8c2e29e20fac5151c4a383c1518b0b064228940fa83f712a21b5c19282cb06361324527896307ea1eb414680f2841f29e401a8cbb14e6048c61a8d3301e60ac417c820e8adb29e41d6861708450fd63f98e2507e9040653980a70522040406545498e3e15aa187ca87014e17942a4830e8ad3031c35a888e8a930f7c0b141e194f21e4411281e0873738b41cd84a906b5143e53c803514ee014c061844a8a1736f428144a788da0d1214bc3a7183d0016539820b052e001402c85d281df1fd407743f58ad2064c096408f811e2a0c3ec84a702f2252a018c0a700610df647d8e24867725fc19d40c594ee082c3fe80c481f334242a480f8869b09bc0a68c1f06fa30d2096ce251c1e1eb41a6812d15a9036e06d889e85c30c6c26484d709523a843e8426d8caa143a0f3ca83099e11cc1fa826d03cd0aa65418a770fce017c25082e10036198c154850b03060fd202bc05714e515a670780e10fe6067e70787ad069a067c250456588b2144a02aca810a8e05ac02a87ba8ac72c5c6e9412984de32ec53b88b10251157e53f8955109a24f445b863688f330d40a68cbb14ee2bfc094c4791082273a032ccbb08b208dc03281288aaf278c51e893d10361ce2219ca83150a113421945538c7203222a7c93d0d0e23d22a6c153085d015e01e8057044d152e71284090b4115260a68cbb14ee29d4653860f08b2273a27dc8bf116a11a40764357956213ec1ab41e1950e22fc48a40b983c218dc05c83ef044d056e305875702b5109670784248a4f32ec53b8ca90a4e29d214fc439115e02760118199053e0272296c4c10dc20cbc29682c08a7b2c7c370833705820cac29bc4c909ae11943e8452d86561234295ceb508ca0dba25ec051073738b41ab896307350e46712837909960b0418d83911d6a1f4425e8e9f0dde15242d1439b85ea24b41738b1f0735149e49680371c7238ec3f386eb124a265c54b452392c6147e52784c8873314ec1cc85868a2f055c10144258f5a0d3421c842488cb1194747400b8a2e002a28dc29500151466188800a8a2f0ec4188451583aa0c42289c12701f10a7e0118261053d14363d685f68013255c00445099ba229ec56884ea8a070eb40fc42b7856e1dd41bf450180a238b227cc34f016913ce1df8e9f0fa10c06245830087371324265839a89e30a0418344ef8fe62be455e44eb8ace05c2271c567072913863e884d689b73ad424644d9824e104a114ccf50451121609d84850fa10a4e0ae88ad1b8e0a4a1d8c1ed076209ba0eac14d03020752197cebb065d0c8e75d8322881b3aec20644d79d761e0a246cebb0919134675c832e89973ae419144c99d721e0a260ce951d4912f674986f286c3371c1b043259d820c9219bcec1066d12ee760869886a316ac1a8437f86fe0d421fbc3f706a112de2d586be89670dfc35f42b786fe1b0a151c2b7054511ae57382a2871f13c41c7445389e2386a1cacaf91c3508a61ca82288413114c543412982520822226c46b15050d662268a86831300641ac41538312054a1cac1b307290dde16883768963069c1bb44a3947a28aa248ca83090e29ec24b81370ab60a0421a448990aa271a0d9c1b304dd08e66e28238841329dc65e8208890b1f9c496441599760b1a095ce2508121eb2092ca73082a0494175812b02250ffe53c8a710d6a29fa104c20907fd108651685f884b70d2c12d41f583da07d417282b705462c2c07083a1084203ca23cc2b71a2111ae2f6836d0c2a05fc244421d925a17da0cdc21d0335119e2588a7488cb0fc474644618c2220ca229c39711750d0626783410405065e67a8ca7032e1124504412d9c5a0984563412b9d623acc2818a4d0a1204ac0964451950a004c12c435b9d1e3b041ad8e4d13f90f461e88a86889f11a4194444d944618621e4c3c9150d04b60968a9080af0a4402b44059976101453b443f8996134425f443999ea1f9c537826b09d5108601181991585104e22485b287cb0f9425b428d851a3342202ca75194e183c1ff405180a23862201c5f30bca15ea1d3c81b13c60e9a0f4ceb903d10d9e74a8366845303e41148841032d0a0e6e8828314f510061af86e109523a821f8c3bf129d09be0f6826e87c72a1c469866487af0c4444841bd83fa06f452c41e986be07a21eac1050a0207d21e7ce0f03450f0e0f6850103010f065398c350246065a0bbc17709da1392115cb0f0456157a1d8c3b103e90e4675c848c806b00d44dd8a7a86b73a3c1ad8a80806b00d458b4359803e0d621adc35b0ff2172418d839105810ec6423852087370c6c160419f9c5a067c56341b3820a211c0d94391881a0e16370835f077e3a7a1bcce9306b50dde6e88a7b0ace1aea1b7c6f11d6d0b9e17386de86cf0b9c755435f88d61b7a1adc46b1d550d5e7198e4686a3) (ReplayFast.packedGroup 6 0x2661ef80e9053901e60048087014e179416c813708b607742aa84cd0eae055c124803f88ba031c0ac403194f229d43eb861d04661e443c78a4902c62a040a987070e8e09ca004ca79006a29dc0048731006221440da403194f200d453b80090e6a01e454088b7127a00c401f845101b6127a01fcb1714f5002653c8035001a026405b8a77001204d436386c901ca21442348a21042a1c4430e827f0fb6032c01882d900f22a0423d803f116e0302072c099127a22dc05b8135093e036e01882d900f22a0423d803f116e29e447b8a67103a203c535818681970b0c18a81428183299c40e8186816f29ec58b409980f22a040238b1714f501e603c803f116e206c53388f914f200d453b83cb0ef501e62f2803f116e206c533890d00622a0c243807905b2084c2ad84f080f32c5c53d404d8f3a1e9430e403f8bca013453c803f035e0202026ca81046207da01fc493150500c60068a79006a29dc53a87250fae18743c6878f08d2013405385e514f200d453b8a750e4a00343eb861d0f1e1e343c8823314920ebc54081630906119c0a980310a9a00fc0ff845b150616e4000834b042605e40bf842707a60f744b3404d927a22dc24f88f714ce203c0da403194f625542348a750fae1c940a987070f6607fc24f882b09560ed2006ca79006a29dc14887ed006201e404c80b7150234cc53c803514ee32ec3f68c35029a0f5c5858181035a01e458b85971ba600c41488613009a016474788b70bee383c0068d09024604d4072819f183e3a7c23c852f02660bdc0d2890b120e042c3c285c7055a32a452683e71b7a141c2858a950181026609b85e5014e116c28786130e3e0134065827d0132036c18382150bca09f406d88c30522073a0a7c81b14ce053c27c877a839f29e40e7880f055a080c19f841d0876299a0e7c1b514f103061ab86ed01810696018850f016e2a0423d8079116e29e4533881d101e061c10a81b4830f0c9c38f830706d2061c4b0410b916e24f453b87ef0fd62cfc08588f7062a27ac363863703b619620cfc0310a1e116c0538079052211c418387e314ce20744b0816d030f26542b98886826b007453c40d38266294c1d040c1859e098a05bc00d14f200d453b83cb034a06d203cc03114f200d453b87ed00f200c40608a810a1e02da03cc1370bca029c22d850f075e1c7c0698078821f36f41c7410190be12ca060ca79001a06bc04040b793220bca03ac6050ac2177a018ca79006a29dc00680b7006201d406082910fda040474f80a7186a34240918d330226307c23c852f14f629e401a8e4d1c1e3a3c2f28e250ace32ec0c38d33029a0f5c58583771ba20dec12f835112a2393408741138d6a29e2087c10f149e258c0288356821f1b8419282c10636135c26487d11d623acc13c89d300be14044964101803a29e2060c075150208c410b4075801a29e401a8a7714f61c6a018c00d01822a0424380a70bca29e401a8a770fda0a441128075018600c454f83c90b6e21f4145860504a20a14365843e80eb089403a40c194f200d453b871b14f502de53d8b16801b0a445418281014e11c40068a170a1e0c1a03ac291014e11c41838060801b0a0405384911506121c53c803514ee1fb4148800d150203042a380750c02181405b80c30062040449e884d0766163a080c041044e044c08f81e70aee15442d48100816f003454080b715060a440538471090e0c1c03041018b5e123c03e834480eb003454080b71506178c03a40c188c6003454080b71d1e383c53c8035197629dc0c38d330fda30d40a683d716160ddc6e882811c4a0a8407c825f07ee0a34726842312a22b44206819f12c502de1488a79006a29dc5418281014e124424387ed002603dc09e810f018200ac01680c3081e14d40898545051602da006c281014e1244541848714f200d453b87ef0fd61fb414881fb1036003474681010c02181409a80c3039e24f442683b30b1d073e0878041044e044c02c811f03ce02dc26e8551046a0dd40f8834f016a236446181e2826b118c0f9800d1d1a0a4454180a708e2121c183806082030034746846303e62a0c2f18074801b118c0f98a7903f6383c01a8cbb14ee061c69987ed186a05341eb8b0b06ee0a0405384911c4a2a0c2438ea10fde1fac148800d0c0218147268101127a21340538a830b1e2a84129887c8203043c06080450186089c0898b07023e08ac50289510dae0c94160831b0992293c4b181a30f59003653c80350502124423181f3147a206c49e884d014e2a0c24385e314ee1fb4148820d001a00440618101118629543b2813d08da043c0208227005a080c09a8223039d040623181f31506121c2f1824e81830a4453c803514ee029c23885e30fda0c1c44b824701820402106c2911506029c238830883e728f440d821f127a0a4453c803514ee2a0c14080a708e2124442684870fda004c07b84c714aa2a8c049813d021e136c006820d002200b438c81350a8607cc15081ce8a8704d451e881b127a055226dc0a714b9118e2498a82854b06c405382a5045e14ec2a185b0854b13742a885590b6208d421682a48503118c140804715010a0654184630ab6121c54185e314f200d453b87ed0522218c22d80a70a1e184c1a58281060e01343f18427116e28f452a40e581ca29e2231ca7b162d0fb617e84628597)))) (q (q (ReplayFast.packedGroup 6 0x13457a882d03a6045c0638729001204f453a854708f61cd40538107010615f4183815f057e055c25f862f00fa0c2c0218115043201642fe8004810729e401f8007003a11ec030406980fa10ec56780dd0169013653c801d09f9011605385e508362c0c252830704460d1201fca79006a29dc0068735000e1c9453a8a8304821cc457a80010bce00ba018c6b514f100a60a680291869001e53d8a79006a29dc00687310e6600245408117103628f409e80070e521d6c10f854f075e10c40b040078012029c2f28a7914f600d453b800d0e621ccc08b813d15062a0440d803f14ce11b449e85cf012614e4243872514ea1cd400386010c0a031c16d85e70916225c01d80f5061a0b240bc80b30c61001e53c803514ee00343988733150229ec01f8539183e1b0408c8c35000e045c49e881b147a06fc5338ea1001207ec7468dd10e4a32a453a8123197634cc72682ab12b600c46de81f4806304ec2208138800f29e4006803514ee2a0453d803f043e1d6c0008009014e17943988733022e04f4541881b14ce11b449e8a3d037e121c0fd884d0e4a29d439a80130d8209d438c8031069e071c20e8b030eb214ec15581410aa2256c43d832d078e17c419a89dd06e6001c1b882e30c620d1201fca83090e29e4004803514ee00343988733022e04f451e881b0e4a29d405385e5075e01a459a89f905de107c0b08b2b13560d3c21883df07b60f842a7856b02821d6c38f82750ad20d1427b81790c0a02aa018c559045d003601f879f14f2003401f80310d921e3408b8a21101e0134389403f801a18743d38a79006a29dc0068709007e00c4022847b0106230c1dd83b90132203c0268712813306d410a802e810729e400e8060807f020c1198045128a29d453c803514ee2a041e58a3d0062087c00480a70bca1b2438d81b5022e0ae453d800114aa0d3c126845b007e0b6420e8b03099a1d5c0e6843b0a2d020e006861d008a251453a8a79006a29dc54083cb147a206c018821f127a002405385e50bae1c6c0da8117057229ec00084a314aa0d3c126845b039a1d5c3d0841d16061254122815701060fa203cca83092e1134221404594f200d409180091c4a00c424885671c1e32ec699845d0d6a30d460f814d023202647268045008e374435d8d0907ae11e4585852f04be0dec1a880a314f201e400680310f1a1b2408b8a21127a013425140a39d1e254420689631b7a0fd203cc009092229e401a8a77001a011454181231c4a00c403c80990e12028c1dd83b90eae090401740a38c422a0a022ca79001a00c4364893d150201143c68a21022e0134251404588ba2a0c00480b70c02181405e800d150200c449e8045118601342e740458bce29e400686c9006a29dc00480310922048c71280791506031c04c8a81016e028c08b821512621ad460f845d186a1c2465486050c02187451e881b1c9a21342b384871d42383c49e85e5008a1a3406483490666013412a8627076e10ec22087950406228c331855281930b7460f812314f200d465d8a771a6607f401d80c902360aea064c00b0a2a0a8c58583771ba23a345408e0f1c4a04ec4cb80f304be0dec1a889510dae0c94160831b0992293c4b18dbd07e9011653c80351976002c0918c350a2a0a8c6998b0b06ee3a3454085e51c4a29dc71c8161080e197c5028457076a0d241a18951113a228c0fe8ac301e6097c3d68963149e1b8419282c106361324758883709ea0b2402282eb01f503061ab8e2d12c6293c370832505820c6c264848509ad02f605e8a16814709fc51e8a7903f6031c426893d014e17942c785cf14aa272420d816101260d3c49183b7014502de53c8035024600340048e250062124403c8a83090e02dc09b84970eae10ca05bca79006a29dc0068709195209fc54081fb1d1a002424881231c4a00c403c80991c9a117435a8c1f023230d47508cbb1a66374405b88c31392256c06c8dbd03e902de5418099090e1d72051c46f0f2a198c1a9409994f2003436486c7018e00d409180091c4a00c424880791506121c49e80a70bca29dc3c8801301ee28cc081861d04fe0b4c09e82dd0132151c0518a790f220b4c13f8a3301ee1b24363884d127a206c0e281e513ba22841e340a383ae0eec1dc85850b321d5c24782410a760e641838141007601f41864099946603dc53c8791109a24f4540881b0e32071406f81e480f339346998cbb194e22cc53b8a750c1e14841eb8b0b14f21f5c30e878d0f2234241ce82a10ace3a845418e0f08ba044c2e3829d084605a44ad836106ca0e841a8807914ea0a84426855680f32a0402383bf055212f2018ca79001a179403c8031003a020203cca7903f61f6c540861d046607da018ca83001a0024018807914f601a41d780a70bca29e401a8a770132044c243884d075e029c2f28a790f22004c07b827f139204f44ad80e9165610b421483df054a152204cc0a304661e3404c856a814729e400680c7006a29dc004803100f229ec0898a83083e121c03483af010e029c2f2861d0e120b744ec80b70c0a028c0608215048a06a414e81730799030654181bd03fa0f6c55283490c8e149406440b7814e13dc18b8a8b07be0fac07581bc81472a0c0d8803b0dfe028c18582c90a2205e41ae4031875e029c2f28a7914ea00c43eb8a8309221874119878d0ad6) (q (ReplayFast.packedGroup 6 0x1164c18a8680871e5c543403f83da105c0bd826f035600c467a4037829a163461a40358ab60d2c2678072801b0034542402d9c5a09ac293400f950216dc23d807114ea06a4007402b925a17dc02c401d8fde0c7a009ca81006216dc118847b07fe0b6c2a3803f02d6081434d400f87fe29d416d8054801b0034541801d14f1003653c8013090e178c53f8003046211240158a75194e00344dd8a77197636f4459858300da307c2a0812f005a15b41ff8a730246003c3078d330c1a33d40d5889116160c7408781a706420adc00e8ea1162e374c2fb83ed186a393468482c708a60d5c4b182f5006a00f41788037125a038a01acd3314fe000c67a802b194e22cc0d58a7514f200344dd858311222c2c0d38dbd064229dc036860f197600b43068c1f0a8204bc18e856d021e0adc2248c3504620ffc53981231a120b1c22983571c9a258c17a80b10026121c007801d1d422c5c6e985f701aa0bc401b892d06ce00d201ec2890136086453a872504620e941d481990a521ff421e8243019d00de05484e71c1d00b653f86c114f1003e53c801d090e004c53f823109ce24f40158a75001a124402380eb001d00ae1ff8a7f0006122c53c80f7046200342f1848700260b6c021885306da18541f7892b0602031c360801d0d8e1b2400a80a502b229cc03c8a8100b628b405b87190b0a24340268139011d000e00183fe801f2a0407b88b513c602dc55188490779003653c80f914fe08c453b8a7b0bc6121c00984e701ee03f440b8a73139224f436386c9001a08542458a5f03fe29d44078725027e220443f887b113a06e43268a03037d0036243801301f20ffc53f8003046203ec2738e0f197633d414a8d3314f6185c60f88910962389458580f701fa205c61a8a73024629dc57f822904be0fdc6e88dbd07ea39344b182f50ace1fcc5638e2d003a3a8436380c7027a179c23b85e3112e003453f8487002608c427380fd0d921b1c07b849b001e151c540860700fd003e243801301f20ffc53f8003046203ec2738e0f197633d414a8d3314f6185c60f88910962389458580f701fa205c61a8a73024629dc57f822904be0fdc6e88dbd07ea39344b182f50ace1fcc5638e2d003a3a84363813d14ea108c03787b50e9e1bac01b8b1f006a0114377400d801e00b4134803d023a003424380130462139c015893d000608c42f1817d016e16fc253402b81e22a02006ca75084601bc27d874f077e0614006400f890e004c1ff80030462139c07b8a7b027a24f423b85e3001e004c0d88304801f29d403784fb0b0a02bc29a800f005602dc01e84a6808b38e471d8a6f07fa011207eca7f109a29ea07dca7b162d03e61188a79102e1d9c539407f8e3201fa07ac489072d03ce1cb8a8681db000c0dd4025895a29cc2f480e904060c2c0fe803d004a21a2046c289027202342208a5481d71b1c53c40e9845a2a22072ca7514ee183c65d8ca701ca34d436086b514e630d460f812302b9039653a8a770c1e329c4598583197602ac2898c3504ca1502071cb1f006b1b8401a406f8816075c076404194f6156c12d402185221fb4020401f91d625044fb40198032007c010806e81bf2a042a3816b09721eea06eccf5053d036e5398c35024606ca06cc3b1052e09c206bc12b0259032e53d85671ba236f47128a25096e0d4420483ce819324f44268636817b278c0b340b781ee108205aca8113c614144ed87030e71017608f822100ba15aa03dc3e701aa242c0df88f10ae601ea059c127010502c62f187d2814711246848cf5030206ac0bd80a28157041453b8cbb0c1e1592035c06b0c11028e082810881331b0453f407f927a01fa043c9e3114609b2041c4490b6501fe540881b02a901f667a8181035605344488cbb14ee29d4653860f08b21362034ca750a8e10da00ac5b700290166712892d006e10e412e404d950210640be867c809310ec52a4043950a004c221403f8e46038c0db40358982135c29580b0806300d453c402995023a343f884ba801b24b437586d7163e1bbc1c5400994ea329c459858314ee183c65d8d3301f203f461a82ff0a81001e7468a811ba2097c3d689630fe62b1c716892d06f2100419282e10581001626484f309ad000e542800314f21b04539400394f200343e58a79006a29dc0068725195229d439887330e6a002405385e51c4a048c65d8d33000a116c16c8555000611ec02382590a8e114452486010c0a383c01480311c9a045c1888c1f000e29e401a8a770e621ccc08b855508b61c9453a8735014e179442686c115ea1df440780c714ce056401f857d060e01a40ab830b040604441c48b02807f179459b838707020122003cdd30d8230d408c82a31616165c003857d060e057c0ab82410c5e3a7c07f814f140a3a3c06b84bf12a201fc10781330f5a258c1cd8a4f070a0c94160831b09923acc4e984c3158e36f43f9400794ea114423d8060800700140048a79006a29dc006872514ea0b642aa845b026e1cc43998735014e1794540893d022e206c51e8007043e173c533875b012600fc15c8747069e09344ac841d160612940e684cd0876000c28b403f88b62a0c2dc817f09b5001e2aa85e5010e0ebc18784cd07e6004c0e5400594f200d453b800d0e6a1c94003883b14f6213453c803514ee00fc4f9800d0e661cc400387250d82) (ReplayFast.packedGroup 6 0x36f41d38b0b04be213449e881b183e04fc57f8007076627243e2810c818329ec53f87290369004e0048cf503da06ac16281b3112211243bb85b306ee37445128171056e3a3c4a880c1148608dc15e8013194d03066e88a7b152a138c1ab896306be047c26480c106f100e60048cf503661ddc2248a091a65001e7468e4d1ba21fcc51282b712a2002471280990ade3a7c4b1835f00720374028854b000d04660c6818b15e904060e48a7281df37441bd8e4d14f636f42b3855f03490306080827a80bb0d5c08081f8807729dc65d8422800f3934707825f1ba215bc4b18e8d1c4a0fdc4a88a8100a2001c75084a906be00e43a7827a800f097c6e8856f12c63a3471283f712a22a0404c802901823ac47598191043213fc25080d5000d00e674683790992047200fca71091607f401d82db098a05bc11886010c0a00e400d817902ca0a1c28e869b012615cc2be801f00ba0b240cd4039840629cc18581fd098a00e407783448203020470740bd9d3e2a0c5408e8d095205ca05aca7b162e01e60048cf50892342419e8079016a32a445981ab02f634cc58583770102383c1ff8e9f150629e458a8e4d039229cc61a85e7020a051412f800f095202f4746817c817b018457a83b9042a00ba007ca7505b62a040078061077200ba03cc0090102383c1ff8e251a123a7c5418d3314f218043028e4d14fe33d46e88a7b031e063445e891b0e52185c5398c3515023a3c60f80a70246060401f81b303562c2c258814504be0fdc4a885670cde031c03c80090b6e0ffc11885e9010238946e887ad084a1f9c5378aff068a058c65d407992c6293c370811f099204944538dbd00f102d60408a83162a29fc53d80bd15420ecc5a98573016902f600480811c1e0ffc7128cf50892342419e8e9f150608c46998a79162a393453f8dd114f6185c60f803f16160ddc6de81a30196159c42681c9127a2bd45398c350b1e085409181b3028a1fcc2b78ac712c600343688e391c761f9c5378925017a16dc2f4834501e102f65408029017902d6540884d103602d204cce251ba2097c2b783f702d1002653c800914e61b0453f40098012000c53f40798fe62b1c716892d0da22c7c09c86e108ca138408f40098012016453f4009820239341ff81230012383c6998a7914f6159c0188cbb1ba204b4750813514fe01e430b89ab15023a3c60f8c3502320d341df86bb1a120f5c0948b0b0a5e026209acb1714f504b653c80ed14fd04ae4db89ad017d040653c8a8301da29fa04cc25f02f900260048a7e804338b410e400b82e204aa004c00b006229dc3418c1f04de07b453d812d14f206ec0048d330ace32ec1ff8dd11a120f5c0d68b0b0d76026454080ed02aa1b0454184810bda29cc61a8a85024639341b181290abe06bc2978e2507de031c1bd81a708ee27e40c481b1068632a40108202813304b403cca790376057402c813515e9002e53d8a79025a01e40dd8477001605840db400b87fe393453d812d14f201e42b38dd11a6600c465d8683183e002c6de839f0d7609bc1eb8b0b019638945128099186a29cc0918d09025214bc3f981710256258c368810101d906de02c813d05dd00860108708834f3a3c28481b706a2069a0dbc509025506c669980311976141c15882af03b1069e4a8814392c60402096c00314fd0026004800314fd002653c80090d8229fa004ca7b0012157a080ce8f15022a0c75083bf02e5002653f80311976329c4598a7714ea183c290851905ca29e40cf846b1a662c2c1bb8dd1037600241bd8e250812040438487250d061b2436384231c9a14243d681a712c61b4409689e30e0e117c0ae81490e961eba096ca811d1e0efc0a18a4f1d4204b20a1c35f028506be02c89c8834f2a0c09641a5847205f20a2cd090289067e2a081d108b101e64a6807883331ddc0c3ca091a65061611881de828313040a0812108ca0dbc246417d9ba236f4065856f02d325440b441738dae05ca0b4c6d702d105ce28f811e82db05c43f989bb1ba105a6291811e82cf0de40a1c4c9023d04b600181e1150d00260188008823304641ff40ed81da000c2da4121828604b4197411d82860474268411f8286047c19b405d82420172006c6d1001a0e6a062c0c514e90196032840482c711ec00683a28193032453f41618006137c543415f8b6e111c543407585fa01d2095c50d0255057600183e282af011426a415580060ce2076c0ed07fd02ce67a80b282a722440d3842a8157329c0554151997629dc45882288287050c160414f997a29dc0188cf50529050e195800d0635007600e8a8681eb03d45434029801a00a20a0c00d0595030600680c0827700342064007801a001a09cc00d05f104d619d8a86825f00341c8412d801a0c8a08fc00d0649047600684ca823700341ad4113801a0f42040c00d010101860068060806700cc5434111801a0d52085c00d07f5042600684fc820f0804543406380c62a1a081c00d02d903fe00685dc81fb05f454340fb83862a1a04bc097150d03e6006833281ef00342c040f1801a0da2075c313150d038e22a8a86819f2a8c54340b7801a2912054c9c5150d029600686d481370544543408f84ea2a1a03fc00d049d01e61c18a8680e725f4543407193022a1a037ca29150d016e3cc8a8680b322fc543405592ea2a1a026c97f150d))) (q (q (ReplayFast.packedGroup 6 0x374409980b912a2003c6998e25056a01441ab896300523a84254800706be00b40b34029801e00347468e4d14fe2a1400180811a1233d4224833d0d6a307c01f83ff0d82036c3bb85b300260ddc7078a73024630d401c8dd1026602e44a8805106ae258c52784011c4a38b4020800d1d1a393453f8a85000602046848cf508920cf435a8c1f007e0ffc36080db0eee16cc00983771c1e29cc0918c350072374409980b912a201441ab8963046202c4014805e808324b43e884d70241007e5418007195202f416689630ace1092009cd0914fe000c67a8449067a1ad460f803f07fe1b0406d87770b660b445398123186a031c54280811c1e08c40068e8d1c4a003c72680bb08b632ec11b8159166634cc1b28a4306c2034c05c89511b7a140c716835712c602f40588a7d125a0de4200801f14ea329c30782c70dd604bc37784a90025007e245801e806b26ec0a6401f87fe04dc033400d94fe00343608a7280370d9c26440139d420502006c01b002629fc5428d33000633d461a818103560ffc53d883911222c2c0a9823108f602dc7078137092217942db80af08b6374c2f381231c4a393406386b502b2307c53e8151140a04cc0868963001a29ec22d83ff086a0d2c2ad80e902fe01ac1a0400d9d3e0034285803b1b7a037200dca7f000633d40098c35030206ac1ff85e702462a14699847b001e0fc42db8e251c9a36f42b3884d046202dc30b810901f2029c7078c1f11860ee440d893d027a032449c80c70d92006c09f81eb1122256c44189e306322c2c6e884b1000e02d40658ea108c2054409c8a6f0b3e128400f89c30341006e53a800f14fe000c0178757042a08ec034811701ce2172009c6c114fd003e53f800315020ffc0098a75002a2a1423d800e80330d5c06c401394f2020c6de80571c1e00d453f8003150216dc1ff8e8f19ea3934542809d183e07b40d58d33014a389405780190212040c06a8013047e006c53f8a85137629dc39280470b6e11ec5508231039227244f9888d018e049419882150522027c078401b9122374c0a98b0b0fe60c740708ac706fe15bc71689510036258c08d8e9f14fa0104298823d0c29006e7478e4d12a2383c0708a81008e29fc00183ff0b6e02bc01a801901aa38943f9856f158e258c0068a4f1c7238ec00d8385124a064c08f89010991004e54081090462004c05a40a594fe34cc0018cf5013a307c0f681ab010636f402b8e0f1d1e39342fb8b1714f6374c4dd87f314ee32ec137860f014a22440a9812708260384085895101ee0d5c4b18005009e2a046998dbd006a29fc00185b707fe33d4057801901aa009c54a40f780ae383c01a83ff150229fc0018ac7004609840c240a587fe2bfc088409d8d6a29fa041c083039229e2041cc3514f229fc0018cf5010626ec0a68d330289020e1188013022a2a0a02bc3af150216dc542847b01f1014e6de83ad08a626ec3a7403584622a04542847b014a00d41ff8a8505b629d400980b4806b014c6de8a7f000633d41ff82db194e22cc0d58a8114f22a1423d8a751a663a3c72689bb022229dc65d8153186a183c22c803500fa0c743f98d09004e027415b805d12a2258c02b8a7f00060ffc54085b7015e047453c8a85022229cc16d89bb14ee181416f80d501fe175401e4057952a0e540028e4d04f602dc7074053950229fc1ff8a79150a11ec16d8a750b6e374c02b855b01ee06744618a731392031c4dd8125111a222c53b82150e560c0c24c811300a6112a02bcdd315063a7c58b83ff14fe000c16d8ca714f21ad460f8cf5116606ac3608a73024630d41518a750782020c6de8d33032e0c74162839f06ca031c7478a811c9a116c4dd8a770076049439289f3075a13ac1ec805711ba0adc06b895112c6293c1c2811f09920564526412594fe24f4364884d036a0aac40782a6823b2a04542847b0149027667a8171013a0e3a08cc159095904560038a7881b3258c00240ab997a036201ac0ab14e9006e71c8e3b0fce017c492801b13620d7c08f84c9149e3a7c23985ed006900167478a8106f20e14002811e822321dc53c401984620062086ce2514fa1eb2085c0e105ed04060b582db04ae0b5207fc3a507520a6c55782d681cf0b6c4c6898f10d61f2206ec7f3158e008c34d40c18046098434d40b987ee1dd417b4013802629e40034013801233d453f8a7b150211d408580ff118603244ae8c35030206ac1ff8a73024629e435a8c1f1122157c71283ef127a031c707884d1d1e39345428d3309622c2c0608a731c4a2a0423a810b1c1e03fc53f88c30bc216dc7478e4d0172157455480130196068c4a887ad028502e605c83fe8183054412f83f712a203041ab89630275030661a83ff14e6048c6998c1f00120544028401394e61784540847507fe38e4537811107fa04540bb830a800f040454280071502185c60f81091a6602d40e48c351b7a29ec2b383ff024606cc54083bf0012393467a8dd11a1205143f98012800f29ec2af81c900122a1400380b502123a3474f8cf50892342419e80811c1e34cc53d84a902020ffc0918e4d1ba230d40c08dbd074e06ac2b3839f183e05ec35d803916160262003c0c11a12046453f8a7b0e521cb44bc810100120f642088a850102383c69984a907fe33d424382b514ee32ec073803713e60a5444884b1028a) (ReplayFast.packedGroup 6 0x1a40198729001a389453d80d7014e116c4b1815905ea2b5400c8e0f0b960bbc04489f9067e009200cc50b009e1bac17386ef0036047a008c3ff001632ec0048cf50a360a5465388b314ee29d430785211122067c05982d101ca0d943608a73024630d435a8c1f1c9a3a3c699803b1a120d842248293021e0adc4a8803300320ffc7478e4d001629dc53a860f001233d465d8295194e22cc2908891033e02cc07286c10d6a00c401d83610a360b441b28d331a1230d45398123183e1124149810f056e254436386c9007a00441ab8963000a152c041844f01390066707850b009e0062019c3ff0012002c53b8a750892342469986c114e6048c61a86b5183e183c6538cf519762a5a018c3ff1d1e002c65d800919ea0a5465388b314ee29d430785211122067c05980e5150a2a0c1df8ea11976146c14a889105a20d9402380ee80433424224804714f60a0c2714009950a00240768046801f1b24019804280171cfc1ff800b107229ec2af400b87fe012c684803119ea112419e8dbd1c4a39340058e0f00461b045398c3510720bec15a80a7030229ec6e88a831d3e06ac2b38617027a02b40bd8c1f0d921b1c03b805d0d66036c01e806b0d761ddc2018a811d1e16cc13b8a4d0196068c0ba8951021a29f44b18a4f002a13bc04b400b87fe002c53d86c11071002e1ff803119ea008404885cb0202329c45981ab02f6393471284491a1236f42b380b707aa1ddc2d986c114e630d441c8123056a37440658e9f144a206460f82bd002a1fcc005896305ea00a46998a43001d008654080b50d8229cc15a8a8300c600843648043011d02de1ff8d09006233d4224833d1b7a0f0c0d5817b0d66159c35d8dd10d8220e205ac3ff14f61b0441c404b87fe1b0453982fb018e012a045c3ff011628d4080823302bd02c61ff853f0b7e02140ad81fc814b1bac37780a4815f19d453f4003800604aa056c00301d50076001801c808b000c02240ab800614f2054c00301e90296001852c813f000c27d8a86813b000c104409b80060d6204bc00303d100ce0018032812b000c08340638006018a049c00301f9023e00181468107000c0ab40818006086a03fc00307f101f600181ee80f7000c07d40798006084203ac003017d01ce00182b280e3000c04b406f80062732035c003157d01a6001853280cf000c10340618006038a02fc003019d017600180a880b7000c04d40598006023a02bc0030291015600185bc80a7000c2bd404d80060ba2021c00301e501060018072807f000c038403d8006169201cc00300dd00d6001805a8047000c02c40218006015200fc0030099005e001896a800f010c001c00714f62c5c001400794f2001c4dd8a76801f2a5401083951c1e09ea001ca79000e29dc54289bb000601e415a81c914e5000e53c8003000e26ec53b400394fe003c53d801f150612a474f8d33000e053c0018cf50156054c4488b0b028a37446de8a2514f6159c53c80171d1a001c53b8e4d02da05f200fca7b14fe2a1424385e100fe230c4d5800714ee0ad4539401787fe29fc542847b002e29cc0038a77003e24f41d981630b1e030c147401f800e29fc53b8a791376213453d401794fe1b0453c401599ea342422481988027052c5384007800e29e2008cdbd00a610542294007800e0204542400794fe000c67a800710ee30d40c081ab162e29ec01a889114e6374c0098dbd1c9a383c0088963002e34cc5858a2507420d5c56381450fe500460088e0f14fe000c67a800710ee30d40c081ab058a36f458b8a7b11221acc5398dd30026005c69986bb16160eac05c40119c9a1b4400380111d3e0ffc43b8a7300262a1458b8a7b05b202f40148015000e2c5c53d8a7f002634cc0018e0f10ee30d401a8a731ba636f467a8017158e05143f94015800e17dc726892d07fe29fc0018015150a11ec2db800f103624f445b8e2d00c208c408083b90126111405684b5130e262c0c1837d11f21912008ca7f000e21dc5428b1714f60ffc53988b70026121c24585e7014e08fc008401794fe000c118800f103624f445b83ff05b6008c13080c100f612b42b9808b0f6e243452a4011802210d2009c01710ee004a00bc87714e5004e00980811509004e61a8449002629d43078ca7020a29fc0018cf5000e2c5c53d89bb1976116409381868027001c58b8a7b14ea003c4f18a7f127a206c14c88b700720ffc54285e7047e029c00984870ab60d2c0088435042a10bc37b401394fe000c00385f7186a29d458b8a7b137601f46de8e0f19ea329c45981ab058a224435983210216004c65d84591ba6183c00f80271a65004653f8231001e004400b83b901e21f8c24e40398d8e29fa00fcdbd0fe63a7c5428e4d00ba140c4b182f50072001c58b8a7b003e0ffa01cc03900510086229802080732a540274029963e1b8429b811e803f098401183a9074a29fc54280030462179403a80a70a52030401e80948027158c099400d832606440ca80c48017374453d8dbd0ace1fcc005400794f200347468a7f150a0ffc712800319ea3934684844901020cf470786b50d82307c5398c35007e036c09187770b66004c53d8dd100720ddc0998d330172254400f800d1d1a393453f8a85000602046848cf508920cf435a8c1f007e0ffc36080db0eee16cc00983771c1e29cc0918c350072)) (q (ReplayFast.packedGroup 5 0x29dc00e89f3150a0034004800500fa019c532806f00a600e408085f3010a11dc0da821500e21c4449e813d109a24e400883c50e760e32008c02f09a60334068841a800b001c57a4003808a00fc57a400180062a0c53d8a85001a151c01180050022000423e805d00ce01bc02980610be6033406888df0cea29ca008c3ff001632ec0048cf50a360a540bd84491a121b0461a81d50eee16cc1688597001a05ac2578e0f1ba6000c54180191a66051409980b914ee183c0458a8514f6004405880d51d3e39340368013004e142c1ab896305ea00a413d8dbd152900661ff800b1976002467a851b052a00140bd84491a121b0461a81d50eee16cc168859714e6048c00680031506022c5428a7b002202c406a853f02d612bc7078e9f1ba60b6c2a38e4d1952005409980b90032085423f81a90c6a36f417686b50d8e06d42348d330fe629bc60f8329158e0194712856f005a290c4b18b1f152a0bd4052401987fe002401180050d8200340b584af14e6000c5418a8514f6004449e853f05b607f42628085160202842fd857302be04c403985f308b6046419f841d087623cc407805c80230ffc16c80af14e500160018a83008a00fc0da400394f62a140238a7b000a0ffc004800d150a122c011836d06d6185436486c70a7e00f458085730006070403c400587fe0024006808b02d612bc7078449001632ec67a829502f6342453d8a850ab6374c726824b006e34cc585814502a604cc05c86b50d821b243638c1f14e630d401e8123002208dc06a8a430a160d5c4b182f51c9a008c6de8a9504f6001400b800300b201e2008ca850ab611cc00685470012008c058817909da0d1c27285f300aa04c4422400d87fe002467a800b19760a5465388b314ee29d430785211122146c54286b50d8203940cf8e4d183e29cc61a80b302460b441b28d09089213a4699829306c2043c15b800d1d4200644b182f50022383c285802904f6011c141401187fe002c53b8a750c1e002467a8cbb052a329c45985211122067c05980e50d8229cc09186b5183e30d468484e906c2146c16883651a661124149810f056e2a1400680191c9a258c17a8ea100520ffc00686c70d92008c008806b1a66002c53b8a750c1e002467a86c1186a329c539812319761ad460f8a851c9a006c054804714f5006e6848449052600842a540199a121124149802106ad00361ff800b14ee29d4307800919ea32ec14a8ca711661484448819f016603943608a730246004435a8c1f186a342427483610a360b441b286c70d92008c0358d3308920a4c08782b700ae005c03c800100ea17cc3e087c504660fc472680c70e4a) (ReplayFast.packedGroup 4 0x14fe29e40008a810006023c00f80810369000e364800314ea00d4000809f001229ec0008a810086016401a8057000e013400284690d8229cc1338017127a01d447e863680130004540804300b20d3c408803500ae001c026800508d2000c53a800f0eaa11dc2f6800913f204f2004ca8113c6005c49e8771010e017c1054005800e06d40008a811506000c53a881100b200045408055134a016a001c6c107fe0b6c003803500022a045398469012601ec0118017127a206431b805d018e0fbc0208059113601d41a785f311fa029c04689f9083a0124101400187fe002c65d8a85001233d414a800d1c9a000430b8c1f076222440018ea10abe1b042b38e250026001404a8d09002a383c699804709622c2c6e8825f00a202e42128e2d12c60bd401580aa800b2a1400680010d8e1b2430b800b19761b04009855f0006002467a8295183e0ec4448851b00fe3a3c6de86b3000a0e4c059832115060efc7508015008e03ba002ccbb19ea146c14a8c1f076222443598e8f186a29cc72680a3064200442e58e0f000900461ff8cbb19ea146c14a8c1f0762224435983211d1e031c54184730a8e393424780df0f760c2c3e783e51c1e001654183bf1d42005402380988007000405683ff0046000c04d80010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400002020000040000008000000000000000480100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400002020000040000008000000000000000480100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400002020000040000008000000000000000480100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 90, 155, 182, 205, 213, 234, 250] 0x4000400002020000040000008000000000000000480100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x15229c14827)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x131832)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd2d9e33a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14968b288)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xba56d2d8)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12363f272)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe95cb252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x2bd)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1e23b4688cd)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11462126a)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xdcdb224a)) (leaf 0x1171ab)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x16ced229c)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc5d84306)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x130e5a27a)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12d82a)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 2 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(start h 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 20 1 5 (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 53 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 6 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ca38c32863)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1338b6)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd7da834e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x157ea8290)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbf57723a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x129e4c496)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf15db256)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ee1e43b837) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb4561234)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11c63126e)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15587a)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xccd92242)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1408d0)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xfc5f13e0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 11 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 47 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 34 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 8 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc216428849)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x108e0a264)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd55a3246)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x15069928c)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbc5712e0)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13b846)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xed5d3254)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb155b2b4)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x11862926c)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x152874)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xc958b240)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x134e6227c)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf95eb3d4)) (leaf 0x1822fc588a1)) (.fork (leaf 0x104a07) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 45 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 7 2 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 20 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1b23244c889)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10fe18268)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xd9dac356)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14c868)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc257d23c)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12d653278)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf45e1258)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x11b886)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11f63746c)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xe65c5250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x18c7112ae)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd0599244)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14267d284)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xffdf825e)) (leaf 0x1ca35462885)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 5 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 62 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xfe1dc1f837)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x106605262)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd45a1246)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x14ce9228a)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xbb56f238)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x125643274)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xeb5cf252)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21d432855) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x119802)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1368bc)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12681c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x150870)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc7d8830e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13e8cc)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf85e925a)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 44 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 3 2 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x15229444885)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d613266)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd8daa352)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x15eeb6294)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc157b2f4)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12c651278)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf25dd3b8)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xf21d434859) (leaf 0x78070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xb5d642c6)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xca12422805) (leaf 0x11e635468)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe45c124e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1568fc)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xced96242)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13ee764ea)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12f8ae)) (leaf 0x1ca32462885)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x3a06c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(filled h 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 1 5 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 31 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xfa1b42e84d)) (leaf 0x15226444887)) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x10a60d418)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xd65a5246)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x153ea028e)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11d80a)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x104151) (leaf 0x128e4a492)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb355f2bc)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11a62d26e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xe0dba24c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1538f6)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcb58f240)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13766727e)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xfb5ef3dc)) (leaf 0x1822c450841)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(up h 68 [67, 76, 84] (by decide))⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 46 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 34 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x2023c4608b1)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x111e1c268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xdbdb024a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14d8ea)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xc3d802fe)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13d84a)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xf55e3258)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1f43d86b) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb85692d0)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12163b272)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xe7dc8250)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x2b5)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xd1d9c336)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x145e84286)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1025fd260)) (leaf 0x1ae32463847)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 2 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(start h 2 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xfa1b41e82d)) (leaf 0x14624c42883)) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x105603262)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x123896)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14585a)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x11c888)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a8c4)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xea5cd252)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x63e)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023f4788ed)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdd5b324a)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14f8ee)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc6d8630a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13165b4b4)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf75e725a)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1f61f43d83b) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(finish h)⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 36 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1d638c35863)) (leaf 0x19222442809)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10ce12266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd85a9350)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x14a864)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc057923a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13c848)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf1ddc256)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xf21dc3a869) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xb4d622c2)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xca15424845) (leaf 0x11de34270)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe35bf24e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1857032aa)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xcdd94242)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13b66f280)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xfcdf23e2)) (leaf 0x19a32462885)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 68 [66, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 11 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 1 3 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x19a32c2684b)) (leaf 0x14e23c43883)) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x109e0c264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd5da4246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x14785e)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbd5732e4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x128649276)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xee5d5254)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xb255d2b8)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x13783e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe05b924c)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17aeee2a4)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xca58d240)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13f84e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xfadee25c)) (leaf 0x1822fc50841)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd212414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 67 [65, 71, 83] (by decide))⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 0 5 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 57 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ba3344e88d)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x110e1a268)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12589a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x165ec4298)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc357f2fc)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12de54278)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xb7d68236)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11fe3846e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe75c7250)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x18ff182b0)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd159b244)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x143856)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x130830)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x16e25c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 15 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 63 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xfa1ec1e83b)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x107607262)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x14685c)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xbbd702de)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xc214427849) (leaf 0x126645274)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12a8a4)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21d42a835) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb0559232)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11762726c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdedb624c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x151872)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x120810)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x133e604be)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf8dea25a)) (leaf 0x1101bf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 0 1 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x19a31446885)) (leaf 0x13623c4688b)) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x10e615266)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd95ab354)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x14b8e6)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x11e88c)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12ce52278)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12c8a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xb6d662ca)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x11ee3646a)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1288a0)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15787e)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x122814)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x142854)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xfedf625e)) (leaf 0x1ca33462885)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 11 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 1 7 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 31 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ae34c2b853)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x124898)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1488e0)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbe57523a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12964b494)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf05d9256)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ee1e43b867) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11a884)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11b62f26e)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12781e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1548f8)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x121812)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13866927e)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfbdf03de)) (leaf 0x20230450841)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 34 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a2334648c5)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11361f26a)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdc5b124a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14e86c)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc4581300)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12fe5827a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf5de4258)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb956b2d4)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12263d272)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x129822)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x2b9)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xd259d338)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x144858)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1035ff260)) (leaf 0x1d2364648c5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 2 5 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(start h 4 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x7a0ec1682b)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1318b2)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x123816)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x149e8c288)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11c808)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a844)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe9dcc252)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x2bf)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fa3b46e8cd)) (leaf 0x1622844888f)) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x114e2226a)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xdcdb2362)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14f86e)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc6585308)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x130e5a4b2)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(start h 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 72 [71, 80, 88] (by decide))⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 6 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ce38c33863)) (leaf 0x15222442809)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10c611266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd85a9248)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x15b6af55c)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbfd7823a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12a64d498)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xf15db3b4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x106a0b) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb45612c0)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1388c0)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1558fa)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcd593242)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13ae6e280)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xfcdf225c)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 48 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 4 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 18 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 1 2 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xf21a42c849)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x820f41d835) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xd55a3344)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x150e9a28c)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xbcd722e2)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13b8c6)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xeddd4254)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xb1d5c2b6)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x1821041e821) (leaf 0x118e2a26c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xdfdb836e)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1528f4)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc9d8c240)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc216424819) (leaf 0x134e624c2)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x12e8ac)) (leaf 0x1822fc58841)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 10 5 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1d232454889)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x110619268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x12581a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14c8e8)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc2d7e23c)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12d6534a4)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf45e13c0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb7567236)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x105145) (leaf 0x11fe38270)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xe6dc6250)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x158880)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x142e7e284)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1005f925e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x820fc1e83b)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x106e06262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd45a1340)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14d69328a)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbbd70238)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x125e44274)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21d432835) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x119882)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x116e2626c)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x12689c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x173ee02a0)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xc8589310)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x133e6027c)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf85e93d0)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xf61ac2d83b) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 3 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 55 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 20 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x19231444885)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x10de14266)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd95ab248)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14b866)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11e80c)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12c6514a0)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12c828)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xb65652c8)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11ee36270)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x128820)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x188f0a2ac)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xcf597242)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13f6774ec)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xfe5f525e)) (leaf 0x19231442845)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 1 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 61 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1aa34c2a853)) (leaf 0x15226444885)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10ae0e264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xd65a5348)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1546a1540)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x11d88a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x106151) (leaf 0x12964b276)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21dc33837) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11a804)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11ae2e26e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe0dba372)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x17e6f52a6)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xcbd90240)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x137e6827e)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfbdf025c)) (leaf 0x20230458841)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 46 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 58 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe3dc5f8b7)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13583a)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdbdb035e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1696cb29a)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xc458123c)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13d8ca)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf55e33c4)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1f43d85b) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb8d6a2d2)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x121e3c272)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xe7dc838e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x2b7)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xd259d244)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x146685286)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x102dfe260)) (leaf 0x1ce32463847)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 52 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 2 4 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(start h 3 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x16a2cc1a833)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x105e04262)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd3da0246)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1458da)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbad6e238)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x124e42274)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xeadce252)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ea1f43c875) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2023fc788ef)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x115623444)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdd5b3364)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1706d929e)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xc758730c)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13e84c)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 54 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xf21d434865)) (leaf 0x15226448889)) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x10ce12422)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd8daa248)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x14a8e4)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc0d7a2f2)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf1ddc3b6)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xf21dc34859) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xb55632c4)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11e635270)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe3dc024e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15687c)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xce595242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13be704de)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12f82e)) (leaf 0x19a32462845)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 68 [72, 76, 84] (by decide))⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 1 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc21742884d)) (leaf 0x14e25c47887)) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xd5da4346)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1478de)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbdd742e6)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x128e4a276)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xeedd63aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe1e43b837) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb2d5e2ba)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1378be)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xe05b9370)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x153876)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xcad8e240)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13f8ce)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xfb5ef25c)) (leaf 0x202304588a1)) (.fork (leaf 0xfa1d43685d) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 67 [71, 75, 83] (by decide))⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 10 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 0 6 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1e23a4588a9)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11161b268)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdb5af24a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x14d86a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc3d8023c)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12de544a6)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xf4de23c2)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb8569236)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x139842)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe75c738c)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x2b3)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd1d9c244)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1438d6)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x101dfc260)) (leaf 0x1ae32463887)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 35 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(start h 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x19231c24847)) (leaf 0x3104a08c11021441004)) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x132834)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd4da2342)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1468dc)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbc571238)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xc214426849) (leaf 0x126e46274)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ea1e43a835) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb0d5a2b2)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x10613f) (leaf 0x117e2826c)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xdf5b724c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1776e72a2)) (leaf 0x10f1fb)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x120890)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1346614c0)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xf8dea3d2)) (leaf 0x118a2f)) (.fork (leaf 0x10317b) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(low h 66 [65, 68, 70, 74, 98, 2] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 3 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 0 2 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 20 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x16a2944a885)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x134838)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1626bd296)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc1d7c23c)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12ce524a2)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x11b806)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11f637270)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe5dc4250)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1578fe)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x122894)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1428d4)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xff5f725e)) (leaf 0x19a31442845)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 50 7 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 5 1 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1b634c2d853)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x133836)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd7da8248)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1576a7290)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbed7623a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x129e4c276)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xf0dda256)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21dc2b837) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb3d60234)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11be3026e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x12789e)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x181efc2a8)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x121892)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x140850)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfc5f125c)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1fa1f43685d) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 47 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 1 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 59 7 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4688c9)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x113e2026a)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdc5b1360)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xd219431825) (leaf 0x14e8ec)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc4d82302)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1306594b0)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf5de43c6)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb9d6c2d6)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x122e3e272)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1298a2)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x2bb)) (leaf 0x1fe3ec7787f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xd2d9e244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1448d8)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x103e00260)) (leaf 0x1d236464889)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 12 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 2 6 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(start h 5 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23dc48b8b8f128234be49987fb12692e3e5c7892a9a53252c4a488ed0fe223ba695cd271a5623f2693cd271a3a239a693cd27172a235a693cd231a4e231a696cd1f1a59348e68f8d231169347e68f8cf51141347e68f8d251a36222c4468883110a21d4430885b0f8e2172696cd2d1a46349c6958d1d172a251c5c7892b128a24d449988b5118e235c47388fd122e23dc47c88ed11de239446a88c5116622ac45680f509561e625c7cd2b1a3e33d46918d27172a34746168b8f1a4223ec4458915114224b445a8911118e23dc46b88e69a5734ac68e88e89a5734ac5ca88d89a57349c69588c89a4f348c69388b89a47348c67a88a29a47347c69188909a3f349468f88769a4b21bc67988709a43348448e4d2d9a5a34745ca8d2b1a4e33d4691892f126224746168915171e23ec47488d9119222e4451888f1a43220c3e98884971f247447687ef11dd30b648e89030fe62412696cd2d1a4e34ac68e8b9519ea347c48c891b1206241461688a31172232446c88e911f623f447688e711ae231c45a88a1171e21dc44580c511052e3e4378b8f10e130b66918d1f111e22444428877185a21c2696cd2d1a3a2e546958d2719ea348c68f8d1b11fe240447688e911b2232445b88b91156228c4478891110621e4008885b10c1349e67a8d27114933d644c8cf5113534b668e8d2d11d5347646e8cff11bd34b65ca8d2d11b52e564668cf7119d34b66958d2d119534ae6958d27117622f445588a511322e5444d4d2d9a5a34ac45f4d2d9a5a34744544d2d9a5a348444b4d2d9a5a34944404d2d9a5a34a44364d2d97062e0442c4d2b9a3a349c4534d1d9a42347444a4d219a4a348443f4d259a5234944354d2997022dfc42b4d279a3a348c4494d1d9a42347443e4d219a4a34844344d2596fe2df442a4d239a3a347c43d4d1d9a4234744334d2196fa2dec4294d1f9a3a346c4324d1d96f62de44284d1b96f22ddc4274d19969e1eac5a64d0f9a1e2a0268bcd0f14fd34566878a7c9a27343c53d4d1194f2343e3d08a769a1b0024412800a9a170024411800a9a130024410800a9a0f001440f80069a0b001440e80069a07001440d80069a0300243ff800a99ff00143f5800699fb00043f2800299f700043f1800299f300043f0800299ef00043ef800299eb00043eb800299e700043e7800299e31eb43d187be99df1eac3d087bc99db1e8c3d687ba99d71e843d587b899d31b6c0054ce78db2002a672c6d70015338e36a800a99c31b4c0054cdf8da2002a66ec6cf0015336e366800a99b31b2c0054cd78d92002a66ac6b90015334e35b800a99a31ad40054ccf8d66002a666c6b10015332e357800a99931ab40054cc78d56002a662c6a90015330e352800a99831a8c0054cbf8d42002a65ec69f001532ee34e800a99731a6c0054cb78d32002a65ac697001532ce0058695001132c60058693001132be0058691001132b6005868f001132ae005868d001132a6005868b0011329e3378006994b19b40034ca38cd6001a650c669000d327e3338006993b19940034c9b8cc6001a64cc661000d325e32f8006992b19640034c938cae001a648c655000d323e3298006991b19440034c8b8c9e001a644c64d000d321e3258006990b19240034c838c8e001a640c643000d31fe320800698fb18fc0034c7b8c7a001a63cc63b000d31de31c800698eb001c31b800498e7001c31a800498e3001c319800498df001c318800498db001c317800498d7001c316800498d315540014c678aa6000a632c4e50015318e271800a98c313840054c5f89be002a62ec4dd0015316e26d800a98b313640054c5789ae002a62ac4d50015314e269800a98a3131c0014c4f898a000a626c455000d312e2298006989311440034c47889e001a622c44d000d310e2258006988311240034c3f888e001a61ec445000d30ee2218002987311040014c378862000a61ac42f000530ce21680029863105c0014c2f882a000a616c413000530ae1b4800898530d9c0044c2786ca0022612c3630011308e1b0800898430d7c0044c1f869a002260ec34b0011306e1a4800898330d1c0044c17868a002260ac3410011304e19f800898230cf40044c0f86760022606c0090672002a605c009066e002a604c2e70009301e1728004980b0b8c0024c0385c20012600c2df00092ffe16e800497fb0b6c0024bfb857600125fcc2b900092fde15b800497eb0ad40024bf3856600125f8c2b100092fbe156800497db0aac0024beb855200125f4c2a700092f9e152800497cb0014151800697c70014150800697c3001414f800697bf001414e800697bb0a240004bdb850e00025ecc1b900012f5e0db800097ab06d40004bd3827e00225e8c13d00112f3e09d8008979b04e40044bcb826e00225e4c13500112f1e0998008978b046c0004bc3823200025e0c11700012efe08a8000977b044c0004bbb822200025dcc08500092ede0418004976b02040024bb380fe00125d8c07d00092ebe03d8004975b01e40024bab80ee00125d4c07300012e9e0388000974b00040378002974700040368002974300040358002973f00040348002973b00040338002973700040328002973301240004b97808e00025cac04500012e4e0218000972301040004b8f804a00025c6c02300012e2e01080009713007c0004b87803a) (q (ReplayFast.packedGroup 6 0x3b1636e87789d870a0c3d34ec187421eba75fc10d0f312ede3cb8bad176e00cc6a94ebd8f3a3ad42b681cb0f3d3aee31387a69d7303543e180d89d6f0a4c1964eb583e61e72759c5bf0b761e743cf81cb03e53ac61d8882707593abe6a8879e9d5b1b1c755c3ad0f5d3aa63ce8baf175607ca753c20d0f3d37be6f787b09d4b052c0d34ea38ab615743cd814b034d3a8620d85289d3f156c2ef4e9d845a0bf41f14e9b870e1eba74cc26105013a5e3d98243072e366274ac1a703622f246128cee9d27040c3cc4e91812e021c6754e8f89e215a42c74e8d8f3a15842e2859a9d17090c11b82450f661e7c39e87889d131ecc39e85bb0f221e22743c799098220d42614e8584560952741c215047a097a740c6fd0dee33c273fc385070e160a73ec1f10f3939ee24884990f6d39e610a823d04b9371e2838dc69cef1ec4113838507cd39d669d809b0b1939ce3cb84391ce317942034e6f847a096a736c7010df633c271cc7b105d60eec71c8e6b900a0f9a734c14f09f61e6a733c1491cbd3996124823d1c66398e2b0879e9cc305fc3cd4e5f8296053c3cb8e5d88da160a6e4c79d1b92166a72dc46d09ee163272cc1ef0f3939563cb87cd1ca9395e1f587b09cab005c3cb4e519ca22be2729ce5115f5393e7278b2e9ca32bd46828af69c9f2cac6858b2c9c9b1ec41e1821907cd392e7188ced0aca16326fec5371bf939263d882eb07ce30141984e47861a0bac1984e4584861e74121823d04921e7c2b085989c2f385c5844e439c2e2c2a720cb15063e2c5a71fc5b70b7616f43ce87b3072e07ba71ec55d1a8938ee17a82ae9c731ec417583bb07d538de68483429c6b1ea431286ed0aba1c52719c5af0f3d38c622f847319d938be0fb879c9c5b1a0c34087b1060e1e9a715cd0307060aba714c2770f49389e1d181ce9c4b1274077879e9c470f8c3d84e218942128c6764e1f85a61e9270ec2cb058233aa70dc3e70f6135563cf879d0ae2355270cc19706e206a270bcb051a0e2c1a70ac4eb0a61384e3d4855d0d7e1c526cec53b1b393846121825e9c1f04ac12a4c219842309c0d74e0d984630a40d74e0b8376086c0ee4e0986ba1b1c3cd4e078e2e1c546658cd719e138163cb809b02a6004a701c14f03b2160a700c6730cf233b26ffc7870f6537f629a8cf09bf715842c54df99a7611a42328df7820637d602d87969be715842c54df180a6012c3da4beb8f622fac6f7c38307c537b65d58ddf17d60caa6f0cd090dd2378264fc7b30f06327c3c44deb983a33ba6f4c4390c25379e34287869bcb0a543d486e70e29378e01984230f2d37862f686a69bbf0cb41958bf917fa33aa6eec79b06b600ec0be4ddb8866130a6ecc7170f51375e19888170659375637e87a8987b30f46764dd38f3a166c2ca85651ba3323c6764dcf8f3a158c288859a9b9b34ec0a781d70b05372e676856508ea16626e4cd971b8f14346784dc588fe16626e1c257101609526e0c40f0f2d36fe21485289b7b0cac6ddc2fd05f21e6421f87a69b7313fc2768cf09b6f00bc6dac09b01a536ce1c2838f1b631de43d84daf89ea139c6784dad82b2069a6d5c3bf0e961eca6d4c1af1b4f063c0cb8cee9b4b1ecc3d887390f221e2466b87789b4734ec04a85869b4301843d34d9f88021eca6cec53d032633c46858cee9b370b2415f8cea9b330ffc3d94d978f3a141c2b1859a9b2b0d741d64d9389ee364623485829b1f2dd45c24cfd99fa2b726c6ccfd15b5362e67e8ad899f733ec4f94d8999f627c26c3ccfb13dd361667d89ec9b0733ec4f54d2d9a5a265a694cd29130d360669489849aff34a44c14d7d9a52260267cccf912cd35ee67c89649af333e44b14d7799f22582695cd2b12ad35d669589549a4f349c49f4d739a4e24f2691cd23121d35c6691890c9a7b34f44794d6f9a7a23c268ecd1d11c535b668e88e0972b2e544694d6b972a234268fcd1f118534de69b88b09ad334dc4574cf599ea227a6b3ccf51139349669288749acb34944394d1b9a36218a6b1cd1b10c135865bb884c9abf1eb43a64d5d8f5a1cb26adc7ad0ae935663d583cc9aaf1e841384d558f5607326a9c01b0f2d35462b08d4d1a9f0e5c3ce4d4d8ac215b46a5c1f50f39352627985829a8f090c11e879d0f3e15842c44d4583061e6a6a1c41d0f2d35061958bf1065d34fe39e8774971f1bbc3788149034d33f656a8cfd15ad33ee4f38cfb13d134ae69389431a562e3a69cc0bf01821e7467584811a0633b2693cd231a4e34e2695cd271a56245a691cd3d1a4623d2693cd231a4e23e269ec8ed11de34ee04c879908e2027c3cb4d399226249c4948c2d1219348e6918d1d11c9348e6918b9511a9348e68f8d231189347e69b8d1f116534de45588ad1a63018c3cc843b00be1e5a696cd291a5a2622694c97d1a0225fa696cd2d1a56349c4bc896b1a6a34a44958915122e240c47b80c311d934a667c8d2d1a3e348c5ca8d271a3a25e469a897b12ce34cc4aa89411a5222cc4628d3111aa239447c4d3592da25ac3fb891c9a6725b44b589490ffa252a698cd1f1a462e5468e896d12d625044a18933126a249c4898d291166231446a88e511ea23b447780f1094a1e62694c935126625b44b588ab115a03cc25387989a5b33e4696896899f3257467c895e9a5b34b46938d2b12b2256c4a4894b1a52) (ReplayFast.packedGroup 6 0x1e6c2958c530a513fde1d587ae9feb0a541478fd70e293fce2ae85289fe31c543d44c438b16310c2c14efd8f3234c421e8efc9fdf34c47f48ed90cea3f7a7f6c6751e613fae21384190f6d3f7633e8fdc9fd334c403084bc9fcf33c42b1879c9fcb333c6784fe384861eca7f0c0a119d53f7e6258cec9fbb1bb43bd4fdb823a03645e1825e9fb3316c6784fd78dda1e9a7eac12b06553f4e39285829fa3126c7194fcf9d02358c7e6c5630b193f2e6718cf09f93158c2c34fc78e2a1b0c7404fc58f660ef43cf4f9d8aca3e727e1c3f10f6633e47a74fc1988638ca623cc45188e38ca7dfc08f19d535d62b0858c9d830fc43d98ec119f21e1a69bc08b1a6d2ece5d98cea9a57125424d8cec9ac713e42748e809a37157412e4d3588161e5a67cc2450b921e7267ac7af06b60eaa69bc145038e0772699c0eb19d5348669089229a5b34b4694cd291a66348c69e8d1d172a347c69b8cf51a4a22244418cf912ea25ac6b880c9120534ce6998d2719f225d469a89229a6733e44bb8d7b12ea34cc4a84d219a4230b46b889249a433484692888919ea34dc68f8b951a3a34f461689089a4b349468d8d61109621246b1885b0f82217267cccf91a5635cc49a89331aea25243fd894a9f7b3ef43cf8a57047e29527decfbd0f66295c2e38a549f7b295c1248a549f772bb46818aee9f733ee43cc8b0f05fe2c327dccb0f1c5a2c327dbcb251a122c9a7dacb330f5238245984fb3966e343459c4faf9f5e1e7c7d987b116c636ac5b04fb396c22d8c7d78fb18e8a1e7a7d7cb631d962d82793cb511e4e1ec43948b529f1b2d5c5ac8f8d1f5b3b043d94f8d9f1a1eba5f3c2fd05fe3c8261bcc37185e1eda7bac0611ee93e5674d8f949a831e6408381030fd20cac1978d4117ce301c6754fab82da05943da4fa99506179c5424fa7816602dc3da4fa589e614a27d1c15303513e86044809d1e293e7e3ce8bf917ee07b27cec45b0b113e6e2cc879c9f331e7c250856b1c653e5e6758bf7076d3e563b683e29e571e7c2db8f2a9f2700bc75c8bf91d993e463d384390bca18627c7c56703961e727c6cb5707322d627c5c799043e3d040834e5f96de2dc27b7cf6f1cbe08a43cc4e6581ca03ac6cd4e5f9ede08ac6718cdd0f523aec791871f1a1a339c7b78e5f026238243d88db11e4212a43d7872904ae0ecc405879f1cca1ecc2e38f4e9ccb0e5c732879c9cbf20dc70485d11cbe1ec46d887af05aa1ca41d54e5f84421e7c3cd8e090f5e3e1416a8f4f1ee60eac1cb83991d360e043ce8e6719de15840c081611e193e1e2b0879c9e5715847194f2796a23a6c5a94f7b8f6219f47904f6f9ede1e646718cdd0f523aec791871f106e1e6c7048ce919ce34343d7812f05aa3dec7938f8504aa17447b98f4f072e0e641d58db31e560cc41f783f71f0e1e743cd8e9b07060e0472f8f1519de060478581611f1315847864f2b902e38b478f8f2b1e413e1e3d887291b613e163d782d50759325e64b8cec9ee70e4c7b94f838f5e0e6c1d74f818e520f646d84f7f841e1e7a7becbb919d53d4e04a8f529ef7156c12a4f7982be056c3da4f659eca1eba7b7ccdd0f523aec6718f6f1e453dde0d88e93029239a469d858c9eeb0de40d54f73873a3d1a7b8c5890b1634ec4178df69edf049c2ec82549edb05840b78cee9d770a4c75d4f6b9e4620dc38f4f6986ea33ba7b3c149035d3d961c283aa9ec7189438f4f6183621f740d74f5f9332143c4cd4f5d8a161eda78bcf17035d3d060308f409eb71ea47048f489eb31f240834f578f4e185c41e86149eab0bb417b8cea9ea700ec0694f51880e1e5a7a7c7b31d823d1a704ce090f5d3d3667a8d369e971ebc16a83b09e931c743d44f2f8f32016c7974f478f121eca7a2c2d106553d0e54185ef15093d063d38d3100b6186479fc5e50f2d3b7e76f87a89e773cec17582f51e2a33ac79ec2bd06593cee197832b058e3c52799cf331e453ca67948f1e9e73070c1044f37811e029c78a4f358f323a4c08380a71e1d3cce14a87a91dbe1e92798c47508f233b2797c0a31d253cb63c587b29e5734c40d581b106f2052c3cb8f298f4e20b430e4f278a7a06643cf4f258f661e1441d878a9e471c643d44f218eea1ec278fc6170f4d3c763c287b29dfb3a4c05187969e033c0477e4f1b871e0e1478cc7770f613c5e3e581aa9e2b0c3418a8cea9e27166c3ce4e5d89ee397277cc12b1df2387476680bd01a93c4609182fd02113c3e07180e919d53c363ce85b70b353c2e3cf820b1772083a784c16902ba33ba783c3e50f613b3675c80d30fce3b32782c1bb03961632781c60d0c1e1eda780c24b0b7a1e7a64ec7a7192e327430e4eff899a0bf47494efd8b821e7277dc06102053be6057808901b53bde12182569deb17cc2fb8e7a9de7196c32e8cec9de31e5437787709ddf0ba418683329c4b03b47128cea9ddb058c0b387b49dd711842b585849dd31e6408287ed020d3b9e3cb841110561022760cec10e6e1e72772c79d039607d2771c6e119e13b8614087a69dbf1c7441f87189dbb0b543d74edb9792063c6a6879e9db3130c3cc4ed7899a1e6476ac05b05fa040a769c7af017a02bc6758383059e0ec2768ce630f393b3e0448ecd813a33aa765cecb07921eca765c73f0e961ec41e2879e9d8b3b143d84ec987060eaa763c7b10e72))) (q (ReplayFast.packedGroup 6 0x1f548654d699a6241b25cac08d014a33aa6b6cf151a3b366c1984cdba172336c8364d6f950e2a52689ca87153141368268d129a234134688504f9422413a828ca1120a1360e6c18a049a3f26bc4e24d7d931e26726bbcd771af93dc67b88798a03b1b0480e4f11899a3c42778cef10f6134966928d1e9a4734946914fbb9a4a3eea7a6cd251e9935ae6928d6aa08b34948224d719a4a35c269ec5cf0e5d41563848518a0a71d443a75047874609ca693c3d1079d348e6918d269f77348c49c50459a4641126b8cd711f753d367a689369ad735ac49b4d1f9a3e24da822cf4d12753eee6b5893a9f5f3ebc5b54f8d968e3e327d9cfb3168140ce8198fba99fb2b1467e5035958a40d2817caa3156940e65518ab69a1f343c5474e519ca22a3a81fd03f20713ee681f8fb89f7b283450d4d21941a287267dc9d119f53ede4e88fb69a5b34b44df4d7b9a5a26f26b9cd731af5349e6938d209e9b3d3448f4d1f9a3e247a6b5cd1f1ad541265b68b709acb21746b24d1990ba34627ddcfbb163540de7dd8b189a3f347c4844d239a3e348a7a6cd1f1e993ebe5af8fae9f1b2d2c7c64fb396423eca819cae7206533f65698cfca06b2b4467e4d8d959e36326c5cacd1b1540b65658d8a9a1f29d46874e5194e6343a68bca711a2d394e5378d169a2b29b468a4e1794d63452689ca691a25390e5338d129a2329946885039948e40e27dcca45207140ee521903aa07b290481e504b947e412a826ca3d209940fe516903ea08328ac82050439452410a827ca27209d40c6512904ea0a3288c8284cfb93c633ea7dbc9e519f536264f08d889c9f277c6c44d8793ba361a7dac9db1b0d36164ec8d849e4f275c6c24d8393aa360a6c0c9731b0135fe4b88d7e9afb25bc6be4d7b92a635ea690c9511af535e64a78d789aef25346bb4d239a4634826b8cd711a4135ae4908d6b120d3d366b5890a9a4b34947a64d8f96e6363a6b2c8491ac934664258d649f1b3e3468c8f269f673ecc7da8e4f16463eda819d03320613eee7dd8fb8a06740cc7214fbb9f76385a819d03316053eee7dd8b00a06740cc7294fbb9f763942819caeb20653eee5748fbaa07340e4816503ba07640d281ed03d206d412e8259048a09b41347de4cfb99f640ba6c4cd892089361e6c390469b0b36148294d839b06415268fcd1f1a7935ae6b58d6e9a3f347c68e4d6b9ad635b268fcd1f172935ae6b588c11ad2221c6b34d659aca358442f4fb19d963ec2877c429085643b669d80d2a1d73a6c3d84fef80c23fba70ac03b1c294076281901c9daf134476b4eff89a23bfa788cf110f31381e70387a8a05340a43cd4efd887e3bf2806c4652019408637790209ffb10a47fe4e9d9d3a1ec2759cf011d6538ee6818e3a9b2b36543d74c379a7e1ec2633cc67186d43a61d587ae9d633ac43d74e559caa354a873cd0d06d54396108879ea1c7082c3cf50e1840e1e7a86fc1ed0f3943762d9879ea1b71c7c3d450d98b5a1e7a86bc3ab0f5d43563c187b2a1a71e043d950d189821e62867c0190f2d433600a8796a19706043cd50c982fa1e6a863c5950f3943162d8879ea18716743ce50c18b361e7285fc5970f3942f625f8798a1771dc43d850b98c361e9a85bccff08ad34e60588d38a16b342c35d50b38c0a1e92858c3fd0f6542be104879ea15b18643d350ab8c161e92854cd090d4d429e3b987b099ef33dc03a50a58a5e1e6a851c3b50f5d42861d787aea13f0ecc3d7509d87d21ec284dc52b0f354266298879aa12f14a43cd50958a5a1e6a849c4bd0f3142462088796a11f10343cb508d820e1e62845c1090f3142260858798a10f0a143d350859a060aba841c0130f2d420638d87a8a0ff18243d2507d8c061e9283dc6070f4941e630087a49fb3338c7ec50778f520a4c14787150d821e926cec19d1b3941d60df85710f3941ce3cf8c5b18ba16c2838c22302a6069a609c1ab034e065c0c78c1319dd41be058808b01b141b630987a6a0d7026c834c03101a536ae7658dab0f3d419e05780bd19d541966818644a0c708dc121879f20c31cf43d9505f8e061c143db505d8d8a1c5282dc7af20b30e5c8014fd9999e3f627d6c79b1b8e14ba812d0251f593f7e25e8ed918ee326c7ef50578ac23af2692cd25111141564fa89f6a0a727d44fc5051945e28c2827ca2f146541365248a4aa09729245264fbd9f7a2962824cfbd14b5411e4fa89faa08b27d44fe5043945e28d2820ca2f146d40fe5178a38a07b2924527503b9492294281cca4914a540de7de8a5ca06b3ef452f4fbb9f762bc2819cfbb15e53ee67dc8b10a0633ee45894fb79f6e2ca27dacfb516693ece7d98b3aa05f27d44ff502d9f7a29827d7cfaf16c934a669489949e4f3c9c5aa4f8d9f1a2d6a696cd2d135136fe6df879aa0573d1c18f878ca0530d440b48180a04f2fec5f980d8a04b0e643d74e15806200fc70a8796a0470df41bf8ceea0431bc43768da1034d407e02d8e94a03b17a437586a6a03700ec01e8600a03301841bc81a6a02f3c3c10650158f52404e3158fd4a0230b5c7048ff6a01f1ea4377855b0e29403669d846d01a6402e0178796a01313dc279879700b636b2803c4f70f2d40163d98c83190e1e1a801c3b10f5d400628284f119e13ffe28284ff1e2e1e5a704ce090f513ff6210842b0f2e3fee04980d29ff3) (q (ReplayFast.packedGroup 6 0xd5c1c090dea08f0cc41f790a2a1bf0b5487450f78ba23d3a6acc33117ee428a693cf9919d9355e13290849ccb0cc4408832e9a3b18943d34f119e660caa7acc4cd0f320bf42688f591e21407e80f8d1d09fa3b5c3cb4fab8f263a047914d1d8f521ebc266879905fa134480f908b1d262e44604879b029e36ac76b806100ae1e5c3d384f10a0a347475d8e0d1f5639943ce8f091e4a3514704835b007a1e942f2907905ae0cc45ee8d57052e38ac14c8d271ab243dc1f983ef21bd399675d82fd18122f043cd8dab1f8a3cac73280e506622f747bc8d451aae38ac6b68ceb0f660c5c3c98e811e39355e3d387970bde09d46ab8297208e0a6a7d5cc091b560ef410280e30f6606bc6cd87931d020f4c1bd8f2321b617447048f4f21453476266879905fa134416a832a97832f0406f8d1ca1bf039479590de9ef33de47d58ceea1bf2ee45d890de9f3f1a146764eaf9d5e3f142dd879d0f3e3c2411b82031f3e0cc45f98bf521bd407e3cd814f099a1e6417e84d11b56407c6618baf0a8e174480c87a7221243ec3d251098f3217942f087970f9242340d88c09040a2e543cf8f991a0a36748848ceca1f71e6c0a78baf0a8e38342e884cd09a2407c3d787a921f61ecc3c98cc30f320bf46d582d106b60cc4792879d1eca43d423a84791ac23a6c63f90a319da40946f34d619ac23dc42c9902aa1eb1e6c0a780cf21ea35125d7c4cd09a2407c3d787a921f61ecc3c98cc30f320bf46d58baf0f4a43fc88891131dbe3fc47408e0918ae31548869105218a0f0c6cd51138f36053c3cc854d06f640640d387a700b63cfa5d7c79b05a20d6c8868baf0f3543ee1dd84cd09a2407c3d7879b029e1e6417e90fb0f4a44446b680a50f2e13f42f290190f4d44463cc808d175a1e5c8468da18bca368287dc4cd09a21ebc3cd879905fa43ea6b0c6fd1ac1443e3cf8d439b3a4312879cc0519d543e627887969d530c6c19087b4a1ef3c54198501f8f36053c266879905fa13446d5901f0a9a0dec3d787a921ee0b5c245832b1d763aa43d9879321f21744388870b034e38347a391070e6633443ce907b06b63c9287cc7b30f261e6417e832b1d760dec2a6879b029e2ebc3d281a7220e1bf435e8dd89d530dec65e87991b560ef475490f8a1ef1ea43d7901f06f615343cd814f099a1e646d590f70f661e4c87985d10e261c2c6a181a71c1a3d1c1ad91070e663c943ce50f38f521e6c80f87af21ee0dec2a6814f099a1e6417e84d1175e1e9487f81a700b6441c3cb86bd21e52ebe3d9879306f632f43cc82fd1b560b447a2835b051e0cc47b28ebb0f4e1b7c3768beb1c463a6c7b88c5719e23a046858dd9198e3d1c7968eaf1f8a16ec18b8cef0f3a1e7c0e48237031e3c3c87250f786f632f4266879909a236ac1de8ea921f1350e3d28711034e41e402d8d42a1f31e7c0a78e1121f21e746b3cd9d1acd3aa61de879f07720eec3cc82fd1f8a09243ce8f09072e35447548d9b21ee0cc287dc3bd0f3e34ec168835b21f615845d7510780b601843d387970dbe400280fcd3b099a1e6417e84d1203e441c16b87af06620cac3d48ebb221a38247f887930f660ef41f98f3707de1e7c8018e9b0706162478a8bab20ad44363cc82fd06561ea475d83311a761e6c88687930f660ef45d78e6321f544363d48ff11e4632dc6ca8cc507de435c3d98e9b1ac1442e6808ceea213128c86c4d618f321bdc740900118ae1e5c0518f70a20f407c3cd84cd0f320bf426887af220e38241ad87a90f4a43fc83c8ff1083a1e4c3cb87b3011a02946b050ffa1fe1e625d7c7af0f3a0eec1dc83971e123aac5d78d9aa20f1e6c0a780cf219143ee1988f6507de43ec2c451058f36053c7578fc51e4a1e727e2c5b70b7e3f12792cf250f35440e74087b2a203061c67750ff9d7618946d08d40975f2ebc5d58e7c9d5f0ee41e087b30b761e7a7bbc54b034d359e2b090c4a1f306bc0d984fd1be93c9678490caa03f1e6c0a785471c1a13343cc90190ba2175c17e84d11b561ea43d7901f090a0b5c198832b17ba301475d8f251a8a2ea487c90292196359c6778e09052e340486d82991a4e3ddc75787b31ab23a040c785051bea06c2757c3bd07e63aba7bbcd01180a053c2a38e0d0f320bf46d590f70f663564740818f0a0a37d47bb50f78f5e1e6417e83971e6e43dc80150fda0da42b463b8c9919d943ee74d90a2a1f31e743d784d1099a1e6417e82d706563aec24290190ba2175c3cd8dab2196359c1a887a521f215842b2879f1de60ef46d48c9d07a637fc878d025200543e67cd902521f2400a792c7af029e38347848f6d0f3a430c8638c570ac240943cf8f2506a2400c1e98da8a03f1ea426687990f36053c2a390190f4e17442eb84d1203e351401e90f09e270ef43d98e811e8d407e3d787990f36053c2a390190f4e383417e8f091eda407c87a84830f3a1e6c0a78dab21923c4c62b85610b261e7c1de87b31e8e1c3c3868e8120f2141401a87969e273c4c812909f21f3076c87bce9b1ee143d60a78e0d1e123db486390251f093c961de87b3029e3834784879d05fa36ac851833106560f4c5ee81af034e36a45c98bd500b6015c0b687b50f2e0c842828e811e49407e704835b06a21e9480f86250f2e43ce20e9078a1e3432c6b38e090f4a189483c4d61877635b26b3c79b1c7a) (ReplayFast.packedGroup 6 0x45fa8f2cded01a9468639291a0a2db0bcc8b650738cfa41cc3d351e3832e3dfa8a6ce8d22994786549880f1521477e541826f1509477640b8330a3b7378c210913501a546de8db879aa3b324d424e8932a3af270c6ce89c0a3ab0e5467551d39c123fda70cc1a91c32063c6774d5583f23552839c28f23a145fe8bf90731d16334c67851d1a2d60caa8e7c903017e24127b5cf6b0f51473601580b901a9472e55d88151571469e68591a6a3931ecc6788e810e663d1a8e3c19500a206aa8e2c6f71e9d470e54185eb150947063d48cf11d021af486d51bf8d8217a48544d3f9a7e1ec28dec02f0296420a8ddc35119dd461e01d9186a3733c746658dfea36f3eb42c68563235d442688487a8a36b03ac74851099faa442486b51b3873e3ad28d8c5f1215146be35f86c319e146b63cf86fd1d0244bc2b490c4a357332c74651a9a30a3c3c84651a78ac633c28d2cd3122d6465a8d1d1330f3d46863cd8fad1b8e20cc84c519f9a7e1ec28ceca971551466e23f8d38a3333c3c8c8519789763a4a8cace930ff6043a8c9cbfb1d55464675f87db2115463e3cd9099212e1b0c6e3518d9e1e42ba77dcefb0f4d462e16c87a4a31310846f187a5230f0b64069518585de0c0467551838e821ce48a75181847a1eca8bfd0731fc945f616a832aa2f713e42748cf0a2f302c46755145807245128bbc62522d145d63cd8de30062401c84b51739a62424a8b8d06701b145be481847f12092fa65f48f0e9c4b127c712516d85d233aa8b5ce2d0cfe1e648b4c2fb0f4d459e02d9070a2cb13f43cb4e259c4a125c6828ceca03b342480e516380a201643da4daf9b5e42928b0c7b120c636c28afcdfd1ba233c267cccf90f653b8628a8ee0a2bb00a406a8b8b1a8931663cb85e518b239ca8add15b0f612f6e04a8e92973311742378cec9ba31e7c6958ced0ae643726dac79b2286426c3cb8de31b6932866508dd098ff00ec63f90c89dc314446784e278bca41b26aacbd7179e09346aa8e27049d3b0e7618ee117322f6c3da515b8e7a3c628a8d1510f6145665a290231685455e1b88ceea2a719d433d9152a2ab11b43cb51538f3233b4695845d1db145468318f18a29f1ecc8a6c23d0f3d452e04990070b05452606c87d101b5451e24f849719d9451601587b49bef11846fb51438f364294414909a9c0b1e5c018826100ba38128a0c6dd0dce371a89fcf8d1f5d44f65418263150944ee4e18199138144e63a086e31b6144de2b184e90b1544d604d87969ebb14247ae4ee59a9a3b943cf51338f323c3c8454df99bf211943cc51318f3a3cc4676856f218544be29e853b19e13ace75e8eb304921eca896cbab17f633aa895c7991a563b62894c7991a563a1a893c4630f2d449623284691bea1e6264ec883007a221286fca011f1e280a736cb451cda2d0a891c99b02d6266276bc149029e052c2c184690f2d445675d8ff09d331e9c02e8e990f4d444e7408f4e9bcf315c62a90c49d5f32dc7f84bad98ae314c86050fba1f63d2262ccc591b8137466228dd09dff3c2473e4e599e123962848c7971a6a20b48484f599b8e426a7bbcd311eed407e3d2841d0bca41e288fc4cd0f320bf4268911f07a61ebc80f87971eb2016c6048eff175a2e546cd833117ee400a80fc7a9223e0dec3d783d3203e13343cc84691d5e379c88990e906b644543d24eaf88d21ea47578ebb223e0dec3d783d3203e13343cc82fd09a236ac77f908d175a30246cd8331222644842c68ed70bae17448918e0906b6400c81283ef1bfe303c1bc90df0f4a10743d385e51a6a41e464e8c4d1de5448e6cd90e89daf0cc486b8e091fe2400c693c79307de1eca889c4cd0f320bf4268879b0aba106c84b8e09208e1ecc3c991129f2f029c7cb4eaf8f5e407c266879905fa13441958d4100b61e5c2348de69ab30afc6ac50df98120bf46d58b95011a029486f8d6d0f663abc6ff50f59d02436a884cebb2211444e3d787a9223a1e941688f451d763fc470490e8a23f13343cc911f0f52444c3cb805b1d45444e266879905fa1ebc88f901f09a21ea42ad8df91cfe388c2ae879b0ba2175c6d591130e4e379c19890e906b6400c3d2902507de10746ff87b322221a1c342908d21ea349a6f3c4cd0f320bf426882d10f4a10748888eff211a30245d68d9aa2271e646fc85830b1e052440381a703ba444c04780a70f4a0b44732835b180a3e5a88fc7a90f5e407c266879905fa13446fc8e7f1c461e5488f87971eb2016c6f38ed7014a02346048d410ed633ac6cd8ebb06622fdc8518e091fe1447e266879905fa1ebc268901f1bf21ea473f8e230f2a447c89187a5083a44448468c091dfe2eb46cd833121fe44842c1876b1fe238248745121814e448480151239cfe0b4467a512197ee33aa88fc79b223a106c3d2909705a23824874511d8f361b146df4cc78f661b7c3748cf11d0237646638f46a2370e6c75551198dbe33c288bcb151f3e2c5a88ac41d222334c4030805b222144163d38e719ce21e5a886c149034d444e698841d08d21e646f3806122233d442f287a69bcf1e646fc8f2f0b0539c620e8e709f3f1a1c7cf4c7f86b20d4c6774d61968a1c1c5a150f5a11a08140d550fb90823762884ce091fe12ebe7a287a4a1bf33ac6cd83170661407e266901f0f3213dc3cb80931dad407e3cd901f0f5e)))) (q (q (ReplayFast.packedGroup 6 0x108473952c18ac2387295fc35b05a2435a95ec46d257710e484952b982961e5a7d4d1df1f521e9a95bc4cd08ca424a65dccbd19763d42914d2290f314ad674a8c15034d4ace8b181aca5631ca41ea8fb11b614abe3d982491b314ab616887a4a55701740d651998f3208748cc4bf581a62fd406d52a9859e0e348424e599cb21e7261ece1d187a430a6c5d25b201d40b669d809322ca160a759ceb30b114a8695087989adf2a948f08d6ea45308748994d9b8f3a3b84951526fa4de3d54195832f061a366a7e0d0b3107a41f261fcc3f1f8134ce0728d329887160c621846b19d936366c6922915c640b46c591cb15793cbe3cc822f1e5d4a9e1cb83b6a54b0a5480752a38f3a16dc79890c29a5b1ec43388d2ca54342243fc8e92a53f0c5c1888f9f19fe33aa79ac799043a3cd294ec79f0e7a43126c8c4fd1b214a6e3d782d521ad37a63d385e51bd14a663d48ff1252f45dc819526d976233aa8aed15d0f3533466668cd11e8d314e6608c5319e138768608c952185307660f8c1d1b3d4a3667d87a8a49f378c06a4bf3a1ae2fcc84f52338f32047c9194d7f9afe493a74bcbff17fa3a5a913c26f0f2d40de4e18539138139be1098e6ea4532b949149037244d4a469488a92a51f4a3c9468e1d24d94a566f184210f4a0b4c8f2d1e501a54a4e37787a8a52317ec548528f85d20c34197528d99d63874179832aa27b13f42368582a3bf477c89e8796a51702446755227963e489a944d0251f354a1e28084fd201643227fdc02f1ff54a161ee87291e314a0e10b9272a1bf280450190df0ada1e7a940c5690b153f2e8dc8fcb1e3949fe1bc8e229e0714242858f031b8d49f61149008a4f71c9c7985279952617e454852778f3a1584861527585a233d268ec3791a3a1ea2939c23704bd49c602d879709ee4442930d2611d7d49be15f926d862a0cb2935c4790f3949a66e38d4ea4cf1e4c3d9526585f20de4912526385f63a4a930c2f71e1d497e9208385217549763d9873b1e6149662db85bb24b1496e75d87a8a4b31ecc82d879ca4af16dc2dd879d24ab0e5c3d94f6986de3da2929c4630f3149468498c451db13ece67c825e9bd72f246f54e3b872238ea6bec03120ce0372819c62b065539ae3d88e6b1cad36062ad87a8a49306c492481a69a4b0c341984cfb9d760caa6bdcd7b19f53ede6bd8fb6a387470c6924f4da3863d326b5d1c31ad535c68e18d709a47348c6c04fbba3863eea914d2292065327664e8d7ca44f489c7d95037a45240da927cc9d1321493664e89929a5334a44d3524b85f63f5c64d5249984a2f3c677524799f2371c8bf879c99370bfc17e90baa2d318ac3129169065531166228c9b19d949161c790251e95396e2b08e5aa4871bbc90381a6a4830e3c3d74de39bc600f43cd523f84921ecc2df85bb0f3a08dc3cf4e9b9d361d5c6d58e1a9b8b37143ce52038f4a1794901523d834e06bc5c98bd70f6948ee6f1802f213548e62328588a46f171c2dd8256a46b1e6469590d0a467089404a908aa36b1e6484691b5232948c602e8ea4a44b48943d85153a2a61e628a2cbc3228937ae6138deaa45f13cc6d6522d88da13dc2c7522b9a6210fc0d35101831644026b9c141029a33ba832c5e120c934be3cc87b10b12160c2b08f770f3e424c1de8e2d1e0d2f1e5e38cee9a5b1d0c7905075838a41d43cf4d7b9a5235ec4d689ab1a5a2664400899a9a47470c691894b129234bc6b951cb958e472c564522995fa0b5c57f52278f522cfc9038b3c9a5334a464ec98b1cd226328e1c88523861e9464e879b0856220a8e1c885007e220a696c9a51a5935ce7dd8d72a27b44f48e187a4a2bf457c3cf51979a62465a912c3851c453b0e86587d51a89475e89d91d70f3d2fb605b80b320ce2fb476152239026427a90bc1bd242d48863d88dab060a3c1a90fc7b11b56427290eca8304d62a1280bd0170f3d2e467498b912115486e16c90d6a4331ec41828e22a42f02bc75a51678b6e177a822c7a719d6461413c90869ae335c461690449883423c6208f50a41b089490687a9240e459c3d887af070a1ec417e8e22a2cf481c112825522ce097a903c37b0de21ec28b3c2250dde1b9c90491670f361e5c20d855d240d485614782fb0655484e89781aea4231ec41c28e9ca40b1bf47a34c4ba1b2312c8624c4d989231347195091a1221014676520d844a48341bd92050f5248243d783851d3937f66fe879ea41f1ebc81382c51d5537f66fe90c4a41b089490287b1029240843d4520982924082905cee12181306e60d8d4aa40b08943d7920524161ec41c287a906f61bcc904520ba40a1bbc3d452058f5e1e6c9028095044a482c1c2837b22ce1e5c8c487a90aba402484b918b8d8a462c8e952078dba40847349206a4171ebc3cd9205012a08943d8825f0f52157437886e70dba40848b38e690f2e4624903d18f2132481c3ce52099c460c143d3520799f21b748bf4cf9849233e2902c22504a9480e2109078a403098c3d251ff9c12425a8fed0190f4d47ee1cd8d4aa3f315ac2c451f785b233d28ddc357237547d61b881970355455e1ab835122ae47c28f9cc491b8147c61ab83511b5147be0958254a3db063c0a281b0a0e3017483851eb98f232246955023a046367a6e4c5611b91446e1a7911aa3d336a43cf51e7815a33aa8bfd063046e) (q (ReplayFast.packedGroup 6 0x3adc10987af1d6e4c4c3d385810afe490469b93050fba0dc439387a91b1630d494d8bb723da46ea6c5c7af025a09542ad855d23da1e6c8dd929a9a6f490498987a71eaa1c9c75b812d0b0215fc69b8c3504aa156c3d44c358f5e04b461a8f4b05aa4a6c5db8c171c120d6c98583571b6e369c3d487a50f2a362c3cb86ef23a20cac196843725320be417982e917ee154485e8f2119d638942d58ecb1e7130d60968c349a6f490498987a71d6e15fc69b8c3a986b133412a4c3b8f5e4a6c61d8bb7a53638240969097091a2eda69bceb7025a1ebc9208255253630ec3cd855d0f5130ee0a491f09d6f04b41118eb704aa30ec3cd855d0f5130ee92093130f4e088c3d7812d1d6e0954266929b1b024c1439287271c123d2c60b82d5248a17442648c3b0f3e16042bf857d06b636dc1ab81490f4a1ea42ab8d37034e06bc6988d9d1dce437494e8c351a561ecc77a90590f3a4b047cd8c2f23d612043db924f0c4641f269bc14906ae4c1416a879f0fba0dc492481b1237607746ce8d3701424a743d9928f1e2a4772982d3050f613ade9208eb71c124a6a75bc7a91d6e490498987a70446481c7aa875f0f5e15f46338cb9025a16042bf924505aa47fc3d28cf5051e38143cd9295262147fe3d782d50f52481c7aa86ef20d604b48ff9231189d3d567aa87b0989f38cc627812d2606133c12a4c67a40e1d4c90f53038f5243147198cdd094e3b9c6318cf12606319c8609059240a1eca75bc22326261e9c9208eb70f624c161bc8f5585f2388a71ac7b11d36206490f506b825a17548b5ccf904b53ade111879f26261e9c096924104be1ebc096929b1e960b5470482550bba3fc48848eb722d60be41fb8d3f0f652ede3d782d523fe425c3d28de3249e0a3c6f680d2a26338748984fd18f3e1d0c7e8531384464c4a98bc1e52195377e7878ceb0f3e039498fc73d0b7638ca989d2410afe1604989931f1bbe1ebc09682550bae4c5c5db82d5253641ac6db8e090f4a38d43cd4bb7825a09542668799176e3d543cd855d0f513d560a987af03ba435c6c0835106ae016c9244bb785aa1eba6efd3171bbd4c761ca87b29bbf04b43d78ddf263a1e945db82d521ae36dc70484cd0f521e64376879525312ede98e87a5025a1ebc16a91ff8f36435c8ed91fea63b04b43d782d120d64c7486b9003099a38241ad87990f52425c02d86ed0f2a3afc7498ff11d760cb40a98bf7176e3d526efc12d04a94c7e0968255263e490409687af1bbe17442eb93050f4a0b4486b835b0f3615743d453058f5e0b54920857d26261c9c2bf85810e4a1ebc09693170f2e4c1473987990bca3d446988ebf1d264a6c70491a52006305c93486f50ea6069c60981ab02aa443a934d003204a1ebc5f39269204e0e7c1ca879d24ba3e6a934cbe705ee0bf43d78f0f1eaa1e7c5dc8d3f0e8207743d9814924d14c7e2c092410afe4c4c98b931f0dda1ea298fc12d0f2e4c743d2929b1c121ea431287951fe14c763d782d121ae38241ad879b2312425a982c41d084a4c1298dcfb11d4d4c661fb87b29bbf360412a53178f5e0b543d790d7200602543cc8c17025a0954704812d0142022c26693170f521bb43ca8ff10c4a3aec3d28ddf22ea035298bc09b0f2e075c3d48d81087219f4376855d0f3637741ab92cf0f4a38f406a86250bca3a546f6827f20d9455e3cf8d0122ad4c56187830b0f69327e7408c9ea59b1e6c20e841f0f4a4bee1ad90c8a62716042bf92412626388c3d882fd0f3242745ff87af025a095497d8f4b25360b54704930d259a4c443d452cd86b636dc966530d9bc6493c9868bab01a54c4e920812d0b0215fc98992fb04a94a2e054928aa6271ec43d78f4b25360b547248c0f1c12305c16a836f0f5233bc69b930d26220d6c6db87a50f2e39cc3cc809505fa444474953118f36425c987c55d04a94c366f1924f01a62fec7f0530b825a0952984d027058a400a97fc03b25fe1e92983d29f1e394c1616a80d2a5fb4bf43ce53038dfe188c6ec53018f360dd40a481dd2192351460c8bcb19dd4bfe6f1802f1e7e3d4297ec4811f354bee3d884cd0f320bf4119911f1c354be601792f79e7e406a97acd1d1fe14bce1bc87a6a5e3036c5fa926ca40f481c3d452ef81a64bb60178de3212d4bae3cc8e2d2469448604791209f2f023c7cb4d299a5226ea926cd291371348e691924ca5d3072c0dd8584978345ac18487b0998f210466351a9a3521e628bfccf922fd3f1e7e387a8a52b106c94a4c7f98fe1e6a5ddcbbb178135666ac87ae9f573eac3d44fdf9fbe1e62967c02f259d4af695e8798a56f4adc3cc502d812a40b28edc42923b545d601d9174a313106c8c451f7a3ee1eba88ad20722294aa605092a89d873b0c3cd5191a3221e627bbce691eed43ee87d87a8a5cf3e3c7bf4c0585d63c1c60283309f8f211c7e352e5908e4202971c79f047a0ef47bf52e18c4e420296fd081108e3fc296ecc1919dd44663749118a5b71ba474052d98dda42ea96bc73d1c6535be5548aab1ade2a9a96ac2d50f5d4b4e17582f520cd4b466d58e6aa55f16ec95752cf9bc600ec966ce730f4941663d782d520b14b2e37692c98c4a37a2963c39721294b163d886ed0f1e3c82960c79d0b6e4b02642d07b190a41e26e4cdc90f3942563949002a4d31e6c7fe900324d24252961c79708da) (ReplayFast.packedGroup 6 0xe5485151e195422ac45598aa523c22a6a6ccc0e91e2a33ac1ca8d98a69b337c790527fa4fe1ec290cc3792431453e3a1873b229d4d2e1bb8da69b7f1e6c362855909e636fa807c7a90f2a403a9a4c1a7268f06ac6148d72a68b3c241b881ad1852309c6cf53438e4a14148df4fbf814e3efa9a0c5e521f94cfe99f87b098571ea431286ed1fe1408e831873d1f62408c3d95087a10e30ac0d652278bd6489a99fce0d06de427299ec7b10cf61c8c85d533b95c2496c56f5339a302096299bd0a518ba163299acc61235d4cce8128eaaa34b46943d853318bea33c2997ce830f3d4cb6174830d06694cae903875b243d4ca62ae85dea64f10e49795325a04a382484f4df78f3234ec6fb4e598f3a419c72c4c3b8f32424c61d8e86a64742ec66c8f189d2b1ec478c88431b6144e689c87b0981f30640d38c0f1d294c86312903305f21e9a92eccb50bbd49a62ad8254a34b08ac98252059c12435a981c5bb1d3d4536121914c989f156c2ef512d81a644b406a50eb8e5243aa918c56b19d93b46120823b1da14a561c287ae9c0b0dbc1e08f06a3ff338c66f90c4a3d738048324e739bc600bc885879709fa39ca717c79d1c5e202473e4f2b8f3e16dc2b08f2b185f339c86e4c3b8cf234aa79cc3250646034a765cd530f8a43328f6cbc5247930d623690010b1d49b690386ed1e0d2fe66038bf924d945160d090aea29345248a280d2975f092c124879d0b921eca97dc79b006a4bea75dcebb0c4a2eba6c5c2d51ff534de01780d29dc33b847b651998f620eec1758e1aa21711b40178796a4274a643d24c1b9bd6306a929cd3100c2494c8494fc19f821e92830c39720c14a9e16a92a69abb0b2c8424d3d899a177a89fc7af06b63aaa6b0c7b10dde36c2824c7b32092358489f52f5a40e4bd2932d2650f613bd63d98dff108e434a894ccd719b2434a5e0c5831cfe1ca43d84e2d9c5a2f043cc523f828607040ee50f397ee43ca770cd0d1dc1350e3cd8e611a8a050c8dd4df59e123db48604ca19c02424a71acd311c694c067e28f7ea4830b549204d8180ba1e9a905d20b0f3949063cd8cb50afa490486b90031c120d5c1ad8351204a1ea43d28d8102924c0439287950446328469881a70362490c6d38c250f3e46ec92b8d9d1a0243742ef929d218a124424c855f0aae1ecc3a0839719e21e748608513199e1edc31190da994332d4111879b0e4a05242c0857d248232846fa81b12492369c0ee879f24ae350c65a85810eaa02548494df59bea1f743d34ca1834e32846fa87551fd21e9a650cda9035e1e7c92b8d429beb1bb4312867d1fd2424c6f48df4a6031e6c6c081492482435c2c0857f0f6208c49808d3119414c063cd835106ae069c74a83791a8a4b3c3d34ca18f36360492090d70f6208c40a4835b0f4a32d42c0857f1c6a39ac7118e0d06f21e9c65080ff00b64c043cb84251ce532863d88d81046249042c08cb51c6a1e6c86b8149200639ac70691bb06b61ea47048ca10f2648fc3d94ca18b0232d48498c7d0f6208c49208e351c460de43d38e871a0206843d28d1d240e39ac74d87a9204a15f47f890db0ba6157c2ab8ca10f3e4314894849919c614fc77a85411a7a357465f90ab200a32241cb8f9a99433fc42e985810f4e32d48498c7d1d0e08c42be83bd1bfe32847cd812b24e538d671681012125373e3cf91099b4e06c26c0d2410f52400c6c08581196a1e543d892930f261ecc9208227247d4a4e7168dbb9b760bf4849523f9c360fbc09583309b0349046c087a9196a3a7c92c879f042648fc716929321fe4422949ce2d1b024a4c884523fa48232d43cd90d706b61e946c087a91d3e49643cf8213247e382480185811b9e1c9c949900f1eb618943d38e3505f20bcc17482fb1e4243447d8877d1c4a3a9c3d981c323a938d66c091089b9f1e7c109835b0f4a1ea470490ff1fe2189498287a6a1ff481c3798f550f4d2f6e8728c291d4d35066d38f7f1812439279acc1f21952ede55391e115494c4e385906b9d12323478e4eb78d8a1e9298fd31f0f3d33167f88cc51e45377e17783011bbd37f62ad855d0f3601848864caf8f3e32bc3a08dfc996b32d475b8799044a04b412a4cb58f5232d483593130f4e15fc9208bb70f5232d479a8eb70f324c4c3d387af24820d441ad83570f4a02541128d4100c2052492481dca0d73adc3cc93130f4e1ebc920855b0aba1e6c117806106a20d5c0a49249012a077265ad24126261e9c75b8799196a1e943d48f35213e41ac5ed855b0aba1e6c0308149034e432c1bb8c1f1d292f6e3d48799025a01845ed8795241a3fc48bb90fe9a831e6403087a90f3204b45ed8795201e3aec8bb8d40a0d708943cc4f359d6e1e6411287af24823cd48c5879a996b1ebc16890d69e6b3adc3cc93130f4e018479a530ba40e1bbc90c4f359e6a4c2a5edc799025a1ec490c881917b53cd609693130f4e3adc704924117e63cd42918cc9213e409465a87990afa41ac6e787b11c6a486440c91b51c65373e3cf8149219605ac6e78cf11a1a1d047b690c51bfa0ddc909530ba616382492087af213e40945f98cb51d6e1e6498987a7025a15f403081491e6a1e7c786839707361ecc2dd879322163a2439e8cc5235a37f40d84f358f323cd48c28301011e4662885c7b30f6238d490c8f4f06da0dcc8858e809d6f))) (q (q (ReplayFast.packedGroup 6 0x3e6a8c9c2c5232603729a6d34d1b5d4d3e9a787aea70f382486b5385823e097a7acd1af1eb1471611e8baf230647143d950e58052034a6d7c79b1b8e36ba5e3c7a5244740949114bdb8f3e0e7c1cd8f0f17b62f1c8724e4f9bc6121c05d80daa5434d6c6784be99d7e2fa49504d89859e0e348014bf197e203629c5d38b1b1134a66948e4ea7074e2c7274d239a4626da9c6cd2313694e069c089b4a09b41349c64d179a2e4e0a68acd15270936266c493869c9f393c9c34d879b0e4e227dacfb52711306e3cc8d3321153fe67fc87a89c2b20dc70a53cda79a1e7a663ccc70f514e9e26693a6a3d731ac8f553038f264c0a602cc050f61498e9318798a5f74bec3cd53bf8ab64efa9c9d3930f5d360e2ad8d82a6e343ac9b850a3a1461eba605cc0b183537de22f8df69c0b38143d84caf995632ba9ecd2410f5d4b3620d92cc9f03481c7c04e03a1d6380a844d0890f314d0e3739342a447488c3d75205a1d648127cace2d1f29319e8758c66a5b31ec433e92d8a7af270c0ce89c0a7ab15743cd855b007a4b348648e3d0f2e016c6074c2b8f521b14615538f97ba3bb28f0cab123c22a9a6c2cd85271d377e03091911bbe3a4a931c06124c5394e7299382a67701840d383772491472e0d3837524914e6e554939aa5f7054497d51fb8f3a3c248fd8cee9ad73ec480b4c2d9aee347a7a6cf4d185a35aa9e8d3d1270546ce05e91b299fb38b485d5035a06a33f48e58ac0a22f445c99d516fa2de33b4481848112093b7e3d48e811dbd4f4e6318ee6a2b345646808e6ca32f38b48cb53d1a076394a9e7ce0902f63fca844d08b0fb2422270ac6c3235e371c70a53cd9b4e33bc1e38f7e98bb13a42c580d318ba38527f2cbfd180e422a7fccff11bb23fe484d8cd70dce3f9290bd2170f394f2e4cd8ee11331487635e8dd89af335e490e53c9a15620ac83e53c7994633b29e2c05b1d4546762df87b2a6774cec8ce8ceca787016c9e0c79b029600bc9ba8c0f1a894dd63cd802f26e94efe02d8d829eeb08d47ba53bd86ee0dc478453b78f4a41f49db90aaa77747d48845209845e4822884c35106ae35cc88453b99c12436a9dbc82b244e420a9dac21722654ece3868e88a0a732443c64d5f8b96357c82985cca7631e6c01481671cc1421613e9084a75f1cd46764ec9845a09529d6c7af275a3b2478753418f4e11849a053ad858a0b3c78753ab837a38ba9d4c0ad1be132761768d249ef33de486552f79a6e4bdc0694d779aee3272973d2e70f3d4e9e09682fb1d254d463a08ec4a6ab4d549a887a6a133162c3cd9097213231748d753a58e763c62824d0490f514e8e1b883771e494e864e181931381421e3d38371210d4d569aa87a8a73f02b406e539d983e427a7d4d0e3179e3a9a689cd13155e3ea49cdcac3273535966b28796a73733f499d53999a1233ba9cbcbc917963dfa9cad03d1c2f385c9c24f279e4e4e3a6b3c79f0b6e359a940c4e925013a563d887910e7a3a529c9c3971d552eee0708bbaa7233db49604e439c864e327decd1f21bd44967658bd1036137e66e38c3c99a73b8485f4ecb9d961e5a6b7c79d0e7635ba696ce091fe14d561149354a4eb49d43d7514f8f5e0b4489f4cc398561e9265bccb7198632129bbc70d1916324486a5355a6aa4ddc3d88795024a09529bbd377229e1ecc11e879f04861e742b087b10dda33e4092846b08b634b46768c3d1e6234147228cd31bf21e7c3d884651a7638b417b924b26b61c94678912518b63afc69990dca29f1ec437681250f1e453c3cf873d17ce37e28a7c7b10dda04949bb82371bf21e743c78cf908d6116c9258be70af6453c6b7cced1e6235ba6c1c55d0362052c3cd4d7fa04a3ab26b7c7351f353ea67d48d6ea43b48746bf4d77a43a35da687cfa91a1d344e7d48d129ca33ea472850dfa1be360a7dbcfb721be3ef2690d0df1f6e34829c7d0df140d4e367d48a889a5334a44e64d239a46268a9c5cd29139d4e2686f8a08a70f437c50553859f522a2a9c1cfa915194e0669189a0a6ff18943629080a6fb43ac1c2858aa0932d248245379859a4de28ced27923394d3e161934ea447488c80150a387260d3c851537b87020d54134837502ae38da9bcc2671c554a8e6e392a2a6ef049412f4d998f66038c6cc5261a4c23a4a9bac14b21914dce6d3879ea247369c8714fa59f4a1e6a60ace1b182a3c1a7f0c08b1fc149360a48da89e870e5c6a54ff39fe61e6a771c6eb1dc5363648187f512094cee99d8d8c9af701840d550ff8dde43fa89dd25b1c5a0caa6c6cabf1b193cf618a8f3c9f6f34a47db913b0f3e35ec81b89d2a27734a489d8fb69a53348c69489a11e861e74926912313553d0e6918d29134249348efcf5f13593ea67d487a523be3d0c3d34fb7939a3eda9b8c2d720054dbe3be87b2a6db0a3c75b9114a6d70a2c14887b49b5b39a4955805d100636b2691cd23243b25b4096896a9e873d0c90e8796a473158491c53699a0a34aa9b3cdc71fb233748404ed58f32024c76a536588ca160a9b1c2fd021d4b5e3cf85c325ad4d863d886e526b54d7e67c85b704b14d763ab921ea6b71ec43a08f20a6b333946708f46992f323464b4fcd89d23f32961c79709ee4b0a9abc79f0ac234ac7195355845a049417e8df8a6a7080470d4d659aca003c68c53518452049417d8df8a69f) (ReplayFast.packedGroup 6 0x440c7ad4d8ba4b60b6401d8ded01a938ae8d18e1524b61ebc68282d90f2a38ac6c590eb280e0caa6c5c2d923a5317692d87952316501c1954e2b8f5e34148c3879b0aba0b648ba80d2a34745dc6824e158f5e341416c879522ee3d4c3cd855d1c2a34ec04a80930f2e13dc5e091d31fe138563d78d0522ee0b648be920521330b6484c87970062034a84ccf530f361b0c704855d0f2a42643ce8e0905b2483c06c80d3270e3854a0391a320e639941958f23211209d466f8bf91c5636c28d1d4070ef642ec92f8741070639748d150999ea61e6c27b855d05b21e5406990e901b246247559407072e1ecc84c90731cca0cac7d5908904ea31749548bf8a1331dec92f8739213145f63d791771ea61e6c2ae87951fe13d4e16c918706b600ec7a98ffb1a76435c3cb90eb22ae160a8bbc7af05b21bb490a87a69a0b1ebc3d28d0524b645dc8be4d058f5e0b546828d8b0eaa38b487587af0f4a38fc04987971802025c043879521ae42541a88357204a4f1c64e9065066243cc3cf8c070622369c6ff8f0121c54f1e7488bf70661362e3d782d51b15455e73484f72191362e68290eb1b161ebc3d28e3f01261e5c6009343012e021c04a8d3b0f2a435c902909506a20d5c86d9157278e1e7c0748da7193a0bb43d990f31d0242bc2788f8f0b194f1e84a90250f2a419664e82ed0f660cc418893e6a2af436c04b8e91225a0e5497c81770f661e9c80c8e811a7e455a682cd8b0f5e1e9471f80930f2e30043ca8d0520ca382435e93c705aa38b45f080930f2e025404b8d3b21ae3aac95890252506160c2c48dcd200215842b3879f202e03a47808c9d1b4a4d6480c8f911f154a0e3ce8eab204a4e4c3d98e2d06620c449f392830f3d4f1e0498797180202543ca82d50ef642ec69d90d707b2160c6e6900119ca3d040d350658f5e0b546828d8b0f4a38fc04987972686025469d87950b06162462b8c9d0f663a0486d51fd8f3e435c75583d907020e6c6d4918d1cd24ba2682ce3f1d22341471691fd1c124fca8fecd051c5a1ebc71f8d8b0f4a024c3cb9343012e021c04a8d3b0f2a160c2c48c571ada43d43d94d058f5e38fc7488d8b0f4a024c3cb8c010f2a1dec6828e0917e6501c9f94d05a1763a4468280930f2e025c04a8d3b23fa1e742c48dcd0aca40643d38f2920ca4f1a8fec2c5073e419c75580d525f205dc8fe4d8b8f4a1ebc6c594110f5e38fc16a87a5010e025c04987971b161bb43d380610dba30049a18795203643ac3938753240a425486b93c9204a305c1ab92f1225a35748d480f9193a43cc3d98dff27ce3c04891879ea3532f846838ee9235246d46048c070f3e4abc7cc4d5d86220cc25cbd02123ea35ca9e4d3c90f49406e6e69020a6631af46784f998f3e38cc7cc8569266233b26c5c6ed05f61e9a600c79b09ee10849fb52f7858a02f41cf80d51d564bc60bb90209c7f1e9471f87af0f3615743d286c50f2a0b548b48ffd1ff138fe3d78e3f25e201843d3862505aa481497b52f19c7e43ac9788c010f5e043c74982d522d2362c94d90e501b2034c902879706a20d5c0bb8bbf20364f8c0d89227172e44046ae936b17f20cd271fd2f118021ebc3ca8e3f1a62018402d87a70f2e18942f2934327c60b547a0908901b2034c19892f71762378c7f28e090d7a4a6c1c683831b6233948008cf1211e31942c54e3fa5e230043d78795021e3a4c16a91691b16439406c8797177e4f8c73393e58f5e0b540d89019172e42ec8e8936b17ae4e12978c7af25e243ac98482d522ee036490292f70f4e46145d893e4a5e31e549254c018f5e481c81086ed0dce1e9c0308d7b27ca300474982d501a605dc94d90eb1ccd30060a68c0106024bc40bb8171241e46147878d3317622ee43cf8e3f1b3a437486c85610e7a38bc3d95417a01a505c2c254198ad21e7c80b92e70712369aa0bc38b071a50048c652afa4ae4abaa0ac7a70f4a0b5c69b80d30f2e378c9f185e51d2641ec6988f41188250166669404a8270e345fc541185aa40ca87ccd3b0b12163c053808f014643e49f8540f9f1e1e7aa06ccdf1e45502e71680fd21760f7c0d34efb8dda40847338efaa81315842c454079c5a0f6c85d50fd8f4e3dc474985651a62016c79f90fca80b33848004f799ef21e6a879d00321e60cc2a01c7a90f1e3b7aa00c3850f621cf46d94e278f4e10f471353ffa1ae0cac70493e89d433a843cd53fd983e4ad29fdce0d1e494fde9fb879aa7f30bec3d387950dda2f9a9fbc6c51fe54fd686b8c172005480e3d287a70bca10849018c8521f933a667490c4a7e71ebc15f8eab17ee0cc295fd2bf0f5d4ece99293b2a55b1b149569386998738241ad8cc2a7e30cac198925b1e2a4fbe7d587b2a0bb41743d24d999b323a9a8c6c79f07360e7c6d3918ca7db4f9c3d94c1b895e306a9f5c05b2329363e88f83eca09341246c74e5f9cbe363a9f4d25b201d4f9e39e85bb1bfd4f9617d8061021d4f8e3d3867d1bd144be64e8d6c9883310487e4fb39f6634f29ccd399225d4f865ee923c97e3496c195538b93924e2a691c99f1a453f967f28bf917e233aa7bec11f24d14c2e98586f30f4d3afe7498ebf05e20c0c7be5309a6121eba9efd3591e514f7671683051e3d4f6e2ef8cf927094e266048f069cb30ee41dd8e58a7571e7405793aa9eb33d643cd4dafa1e2)) (q (ReplayFast.packedGroup 6 0x3ec4785517d9ea61e6c68282d70f5e45f469d809501261e5c69a8ff6a2fb3d4c70a8d050f5e45dc8be82d718ba43ac86b4c5d8f36157462e917501a545f63d78d0505ae38548bb917d240a42627a9ce151ea61eba70acd0505ae1e543d787a5252e385469d8095010e024c04b87972686300497b91fd1c12436c924940b26e244bc3d385e5263a44b4941858d09e23a046e752838ac63a046e7cc9d0f654c761ab83511c121e946f1817720f64c742c691110ac2373a98ecccd06ae4004a028d0d19be3d048848d67036144be3d78d050f4a0b5c94b8e1501261e5c6008795012a021c04b934325ee47f41a88e0921b64924a0593711a5a157469d80611cc6468c73e91bb225e34047488e812639398e7348d730b1a47d4731512f8f5e341416b87a5252e38540498797268630048fe879525ee382486d8095010e025ca05937100c240940bb91a3221241943cf540b9a761ebc6e685830b12502c62b8e81225e1eca924c7951a0a0b5c3d2929723fa382497b87af1c2a024c3cb8c0121b634b42ae83572686025c69d879d24923a449418d070e4e4dc496390250f663a0468084f1237635ec3d39091007a493c0f481e703c235148328bdaa1231e943cb85e5190a42426bdc06106e247d46bd879f1b3a495c2b4929ca4931e741ab835101261e5c3d2839f017a03549248da120894a0e3ce87951a0a0b5c3d2929723fa382497b87af1c2a024c3cb8c0121b60d5c9a18097012a34ec748928320060e5c3d98e811a0213c48dd85850ad21e7c97483cb23194a0e68282d70f4a4a5c70a8e910f3a1e548fe8e0925ee1ebc04987971802436c696855d06ae0d449a18097012a34ec9589407074a4a0c3d393e30bca411406a80b701663ba4027805706623274601830b0f663bb43da87071a8a44046b981a321cd3ba63d7835105ae3ba473e8f0f1cd235cc3cf85851a1a4c52822ce0901261e5c69d87a51bc64924978d07b1e82501488852838f5e0d5c1a880951a760b5c03092491cfa39a46b985851a1a47d43cf93158ad233c466590649cfb303c6a25249818a05d40bb92491cf947f697b87af0f4a341416b92971c2a024c3cb8c01012a34ec3ca90d721d64ac4a038d3523fa380c5e085890ace15849f9879f01261e5c04b82d71d223c3c857915722ba06240ca8331006e4c528fec7af1a0a0b5c3d292971c2a3aac97b80970f2a1e741cf91fd25063a4269ac4f7178147f69c987b30f2a435c95890eb1a761dec85d873d23f94bde97b87af0f4a341416b92971c2a024c3cb8c011a6a4bc406a835706a2382437687a700c21b749038097012a34ec3ca9045204a44b40f58e190e4e1d4c8ce856508fe483c2c690bf1bb239a480085151c7946766838ced193a4674802520f8aca11fc2c690bf17db333c8004e199a76373470c5045a00642547018e198b12386473152f79a0a0b5c3d292971c2a024c3cb8c010f5e34d497880d5012e021c3ce92f7016e02cc3d783570dda1e9c1a88061240e40846bd8d732202066c9b590449a6b1e9468282d7252e38540498797180234ec86b8e03204131963cb85fd0bfe1af467890010b0a319469a4b978dda1e9c0308e89172e1e7a70ac7a51a0a0b5c3ca87af1c2a382436286c10d7a1e6c8728d3717da036490290d7241e1e5ca0394190f3a2efc9f18e9321123d041988bf9071a0e0c7b88db10ac63394678541985ae1e6c75590250f2a435ca0392b11a6e1e5c90780d9272607a41cd81e703c21ecc8658e69029235cc6868cf128321614a0b8ddf1d2634c40cf93411efe320c9f34e158f4a1e5470a855d1fe21b9c5f6855d1a0a0b5c3ca8ffd1ff138563d28d0505ae1e543d7879b1a6e036406987971bc64d0c5f68e15282605dc86d8be92612400c77d872719fa1e9c2f2907b190a3334a0a8e2d1e5241b46708d3119e2069c0d88d01184a46ea67ec1eb204a0d5c03091a3036244243cf8d6724ae15843a192fd1b8a33b277dc2d701a61e946f18d370f2e03648728efb177e406467e4be985ae034c3d28de31a6e1e5c06c90e521d6501c5f490eb280e2efc05a91e2a8270b5c3d780d30f4a378c69b879701b2439486b920f21d6501c5df87a727c617948448c8521fa504c1984bbf80c23a4c0878e67177e2ec48c24e159a0a0b5c06c879d1c2a400c0f39384a34701841b881a69df71e9c64d8efaa30b46148f14e159a0a0b5c3d7879b01b202cc3ca87a51a6e1e5c9a18bed01a6378c87290eb280e38540bb90db17d2478e03093e5021d38563ca92b10f360b5c06c8eab272640940f481e703c20e6c3d990cb1ae639a470a8e8923c61e7a70ac39b05ae03640f081e721d61e54a0392b1017a1e9469b87972686034c6f18e812832505c6ef8be98f4e3beea0a85e519092fb65f687af1a0a0b5c06992f121ae43ac37687a700c23aac90780d91df61e7c5f48e6720413bee3ce90250dda1e9c92b85611f3602c48c28efa97db341416b80d325e23aac81286ed0f4e018490790d7240e00dc06c9393015e1ecc8c2810f232a2fb43cf931f0ad23a047444bed8f4e01840748bed031235ea682c7950f5e341416c8e15234638ac69d80950126025c3cb8d8b0f36157427b8583240a38fe3cd84f70b061c945e0858d05b245d499b8e3f0f3a46dc2b385610f3e3fdc84a912d069e0d548e28d409c7f1c9416c90e9258e) (ReplayFast.packedGroup 6 0x1e7c95f87a5220a08dc67387af05aa1ebc3cf821f17220d441ab8c131b4e442461192e6a13305cc6074fa599ce1e7c10f8e149b7f36fc3d74bd997b24ee2899c21f009e039c08753b986620cac5ee8bc50f694f6e7d883bd1b613abe75794039f56500c92d8f450f4948a603081b12696069a930c73119d936fe6df879524961e7c10f812124c21e6c2ae922909ee1e5c02d80931d2613349ed5229a4c21e6c2ae812105aa36fc9aa879524961e7c2c1911d012a1e94195921524b61e9c7f88e09270e4fcc73f838d25b248a2930c12105aa36fc3ca924b19ce1e7c10f8ed724c20cc4195925b27723d4c6ee855d0a4e3fc29dcd355012a024c0438097019e16243cb8f1518ae14143d98e812772455a930c12105aa36fc9aa87952496339c3cf821f0b06498404a925f071a3d4c839835b27e644ca6dfcce70f3e087c0908e14a4c3160c2c78095029241d40ee4ce799ce1eba8d9d1b30f394c6e9fc80f7263535ae9fc82f71ad5339e0928ce705aa49846df902d01a6498416a8ce71b7e40b43ca924b0656496c3cd84f304521bbc2ad8de31f4a4fdc84c87a49b7f1e54925832b0f3613cc11486ef0ab64d546df85830b1e1e9490a92a51e661e9c77e855119c64cd2673c2d524c21bbc2ad879519ce3fec816918701a603643d2803d252e34b43d29297205a08a42ad879524960cac19893db0f2a492c3cb84fd1c4e403425a85831eca3bc2713c7970f4a4d0c27e82290dde156c3ca8e93211634c40308bf90aa21e9c7138d031ede44442f2867108c2423c6768c6326623212673c2d524c208a4377855b0f2a492c195833124b634b4673916109fe13b427e87971f66474c052808d27e145869aa85830b1e15843ce91611f663e5a8b0cd310aa2097c2cf85a7034a45842ef8db31b1d3e5e749908d03b6301c7cb4ce785aa49843ca924b04521bbc2ad8ce709fe13b427e87971f66474c052808d27e1474e02d8e9299cf1e7c3ca855b0dde0b54930924b0656496c69693550452160c67387a51f6649d49f981db071a44ca673d35524c2160c3ca855b0dde0b54925832b24b634b41988229220a3ecc7498f1103b63e5a882d3551a62018402d9104a4c304943ca855b0dde0b54909926121d6339c8e990951f4a40946f1924f20ca034c5fd8e9099cf1e542ad86ef05aa484c3cd84f324c21c946df87a519ce15445c88e091eb60d5495290a5201e0cac6de8ccf22764fe48cf9361269a1ecc678879d1a02408e1cb9022a4c304943ca855b0dde0b54909879b21d649848e98fa51bc63ff492780d30f4a4a946f652618f2a156c37782d524261e6c279879f21d608a46df87a5242a1e9c6738551087a10fc3cb926117c645f462790e91c123d6c952936ea2fb1e542ad86ef242636fc3d292150f4e1e6c2798ce70aa210d4265917d1c123d6c8528fa5201e31a43108feaa2fb43ac8744ce7a426339c8be8c5b240a4292909d0eb24254dbe195926f26de4fe2930c05b24c23c4617680e92119498602d8b9524c1484e67a92052425339e6738ce317ce3c428bec79b235e45f485252999a5a4a6a7c4cf890f3945f63928fd91e91372e6e5879c9ea71ebc16a87a51c2a1e5494b8f531c1245f43cd855d08523fe28becf531c1245f43ce87a5252e38549aa87950f5e0d4494c8ff121b615748f193c321d61c9439390950f2e409420e933b00c23d0488887a7280a326e2f2907aa6771e943ca8e090f3a0d4494c8ff10aba4f0c3cb841d21b64d5499d87a719361794749907b1c5a333479493f9280a3384651909119e14cee1a8879d26aa4cec0a48e62a6770d5c1a8879d26aa4cec8d181b103ba44243cf8d671aea1584786874117d94a669aa86ed0f4e018481092091cc53d4e3d292971c2a1e547a9879b0aba10a43628ff89ea745f43ce87a5252e38549aa87950f5e2e4476b8f5325321b1435e90d71d56501c9fe87a719363a4c8448d3100b63d04738879727e640046728db107064eb46998f2a99374f8c9e18796a7fb01849fe90caa53338543d78f53172245f43d287952532326c938938f0f2d49c63d38b911dae1e743d2929726aa10749a193e30bca407c74990d71d56321424492712222409487e90cb071615e466952998f2a38543d78f5317223b5c0309019253242ec2ae8e2d219643240878bbb17124f928bec7a5252e38543ca87af22fa4e9c7048d7b0f3615747f84d7ba74e38243d78e150f4a4a5c8be93550f2a34b41ab855d21b64f0c3cb841d2686478c39392c7212a1ecc7408d0109e246ec8888d7b0f4e4f8c8488e930e762f9a8f1c7a51c124f0c3cb841d21b64d5476b91e30f4e4f8c64d85e525e23a4a8f1c7af00c2406473e90bb005238b48f18bbb021d4e9e3d78e150f4a4a5c8be8795274e1e6c2ae86c51fe14e9e70a87af17221e9494b917d0f2a4e9c3cb8c9b271f016c9e18e930aba3eca5c8d0eb21ad4e9e70a87a5083a1e543d7929722fa4d5476b93a727c6326c7498b912112015c938832b17760cc49c790caa74f01849d381a727b615749d1517d8f2a1bb43d38061274e45f47a9902127b60d4476b870b258e42548128b96a2fb1e543cd855d08521b147fc4f53a6aa408470190d69c2b1e543d78e151ea61e6c2ae917d1c12341469d80950126025c3cb91771c7d34167a9879b0aba38548be8e0922ea341416b80d29e17))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4480153b39a764d544178d370f2d45a68b4879d1dae39a43ca93e724960cac1988bdd242615743cd8ce70b1208bc9d98ba9872e3cdc18e8f5306b62ea29d9cce722d24f9c2c4822f24263b5c734879524960cac92d8fa50f661cf46d88db320324ecc3d38fdd1e5e1e5c74785051d02436a8b4c2291f4a15ac909855d0f361e7476b8e690f2a4f9c925832b06622f7492d8ce71c2a4f548b487410e7a1d0c3d98c9d072e0c5418e8ba91c120d6c3d28f5321b63bcc5ca907d0f2e33348004ba98f3640a41db90c921962ea47c092b4a2d33b5c734921319ce15743cd879d1c2a4f547d2856b0f2a4f9c925832b0662496c6d8877b20321e9c33b867119da45a45f387b3072e4e4a7c0c04f1dd94e4e2ae879b0f2a4e4c801914f1c123e043d28c85278a3cfa5f3ce6919ce40643d386711f4a15ac33b8ced0f3a3e7c5f383f907f632747698ebc97cf1e5464b8dff196e40948a751698f3a3c042dd92571d7a1ecc64e8ed29daf4f9c909855d0f363e946b785611dad35be673858f0b1634ec9aa822f230e3d4a76bc2291f4a15b4909855d0f361e549f3924b0662339c70a93551dae160c6b787b30e7a36c46d99169203207749d990a90f4e028c2f687969adf38443ce51699f4a15b467387951b621dec6d9901903ba1e9c79b8677192d4f9e1148fa527ce1e742b085b7212a40947cd91690e4e1c9467387951c2a35bc3d98f310e862f9c19883f704bd45a68b48fa527ce1e742b092e70b1945a67d293e70f3a15842db87270e4a43ac909855d0f36339c3ca8d3b26aa38548c38d372536087c3d287971c12425406c916908c2409497e90db1f1233b47ec874321894b9e7d293e70f3a15842db87270e4a43ac909855d0f36339c11781491c2a4b9c5c89095257e0d5c81287a51f36441479881b10e86359a9f3c7270e4a43ac909855d0f363e946738795212a4afc8129257072e1e9474490650f663a0439e93e70ad22f9c1988f9f224230fc2c693bf1bcd30fe6fb821f187d44868758ce7045e44847a94f118f660e7c7a78e8109e231546f387970b6a3c449f54c978f661cf42dd87950ad215ac7408e89192e3c72909cfa519ce1e54909879b1f2e492c874879d0b6e158411485df1c2a13349aa8f710b1e3cbc80350e98f2a3e947cb924b065639fc909879b19ce43a48309281227235649aa82291c29356693e8582a2731e549b6911507b21e9c89c91aea0c343a46d990611d553e5e909879b1f4a339c3ca90eb0e4a1c9c7cb879d0b6e158411485df24ba385426693550b1a13dc3cb805b1ab24fe43a08743254535661958331211a3a4c73f8c071ab22e527cbd0eb1f4a1e548748e7f06564fe439e92c70f6539fe704925b1fe1484e11487951f4a484c925832b24b634b41988ce71c2a4d5476b8e7f0f3a16dc2b0825f1a7a163c2c48f971e5e015c027879709ee455c8658b8917b139fe6738e1526aa1e54909924b0656496c6968e7f0f4e41dc90a8f5321d24e4c0ed90f90f66160c62b8eae9cff339c7d28e150f2a484c76b935524960cac92d8d2d21d24e4c75587b3204a3a54744825f1cfe358c98b4fa5824a3e9416a87ae9f4b3e943cf821f24aa39a48104f838f361b142148ff89bfb30043cb525599ce1e7c10f8e1526aa1ebc7d286ed0f4e018437386dd240e49542ae8dfd204247d43cd8bc10b1a35cc8848d0b1f063f9a92acce70f3e087c70a93551f4a1e5492a920d0b05495692a87a519ce1e7c10f8e15223a4d547d286ed0f4e018437386dd21d63c143ce90212412398c8d3858c9e0b1e7c11b8f04a4ab3e9437692150f4d3e960928fa4a77f1ebc87493bf24aa400a782c7af0f3e43a4782835106ae44246098da718463dfa7d2c7af05aa3e947b1879b09ee1e5c274855d19ce1e7c10f8e151b7e1ebc3928795193e1e947a9916908521b1404680a521361c846678d6319e21ecc66f8c9d17ce35b264fcfa51ec61e6c2ae879f043e1ebc3ca8c9f1c123d6c1a783551fe2358c6d3925b19f61ecc93793f9047a3c2a64fcb911b7d3d8e7b18ce70f3e3e946df87af0e4a1e5464f87a5266e4efc74187b2a66f36fc875929aa453087c9144c9f9b7e43ac95f4d6f8f3a40943ca85bf175a3e6c23a8f311ade327c5f383309ec736fc3d7879505aa484a9dfce69043e38241a883571b4e4efc0d8879700c213c43d38e811ec53c4610f805b1e222e527d2cdbf21d61e7c10f87951f4a32d4973879b26523c0412f52e799ce087c95f80951ea53e966df87af0e4a43ac3cf87951f4a4d54973879b05aa157499b879d236e4c6c8e29002a6374b9c3cd855d1f4a4d546df8725266e1e748db858d0ac644743d287af05aa1e7c7c7821f2636500c9fc82f71f621ce46cc54039b7e1ebc39290eb0f3e087c3ca928d28063fc43d98e09208e428c9a78f7f202e355c6d3531ba5ce3e943cd855d0f3e36fc3d782d526aa16347c7821f0f2a4c6c94692051fe14cde9738fa50f36157488e87a51b7e1ebc16a879f26aa16347c7872521d6087c3ca90e9046e38247ad93371fe23a0492d8cfb0f663cf46b552e78f5e0b543ca8fa526aa16346df92e70f3a158c3cf87af0e4a339c10f92a50f4a44148b48f331c120d441ab91091a5a436c6d38d0d23ea4efc67887a70f2e333420e8c9a9e672e446df52a5a1d64afa64fd02507f216fc64f52e7a1d6) (q (ReplayFast.packedGroup 6 0x1e9478e8e810ad216d40cc8c6318aa3e8c7734f1d871a4a7c78e902b23ba0fec1fc8cff275e485a7d1c05d1f454c7e1c287b1280243ac673879922b61ea437384a90b761cf416a812d03aa0e2c98f90d918c233747b38e8119e21ea4839913b243a1e927b3c543240e1b9c2ae8d9d1ece1e6a7f6c67b1fd94f2609682d523a130b66168330a4c33a04930902aa3ab47549e48c8b20a550061c287b10f2250025c4d0cb21922e241c58deb17aa0e143d88ce70f321ecc9cf8cef07263aaa9cfc7b30f4e066c843939f26d60ca45de90b0984f309c6058ceea10b02b406c51d59906321c3c651b78f6204b43d4900f22763bc26c6cd8d238536d63d88ce70f321e5496c4fcd902e4dac18e8330a73f38b433e8331273e1e9a9f4c28f27d21e9436287a89c770cb418e8e3aa3c32a848f04f439e861e72762c12b0f623b147e687b30f321e6c2ae8d3d0b6e3a0c3cf4fcd9ada1e6c16a87b30f623b143cc855d1bc604ac06980d517563f346da91b7025603546f680d29b6b0b546f1812b01aa034c3d88db51bd93f3616a8de30256034c69d8833235e462c9028ead0f4a3f341c692d9225a1e9c147932ca36f34ec16a87b10f3637948db88290f2e02748ee87a725b21bb473f8b909bcb13e47e94db58f36476c6da87a51bca371a6b6c79b0aba3d646b651998f26400c3d9919923a93d663cd84e909f23d626b6c79b0aba463a931ce0f0dda1e9c37792070292490c0d7805124c61d646b6908517aa06340c493ab0b6e1584862526380ba1e5c02c80511a6205247078ce724c60b5492980d921ca40348498cb5210a02ac5da80af03ba1e7471d838b0ac22e940c5922d1ef138ee9b587b506320cb2842c2d523ba4a3c1c682f3210943863cd82d504aa01446b6814921c1494e02e8797099a494a870c0511a624adc195833122ba4e7e18e936a9adb0b5471691d10662349413e831d25524dac6b68029273d477616a8f1523ba4a3a926c21b24993bbe77787a69d4f3a9c40190e0a4371ebc1ad921aa5934b243d351fba1d6501a8d8ce810e1a46c27c7c79d1a0215a43cf8f8f078208dc8fd514f9f3e0cc27eec5610f3a090c6a84ec39d563efe3cd837506de3efa66accd520f538f62ae8e3d0f3542de2b590b69c7b3c246b98e3c986330c47cd52fb81ee45c279bc2d50f5d3cbe6f1848d01a54ece8758ce70f62310c9d98dfa9f7f0e6c7df4ba987de400a88fc7b1223e3c1a76bc35106ae3b5a8b4c5b726513b5e6b98da8a49735d42b093e7996a163a61fd0eb252a160a621d0eb252a502296ec19503613b6e94a85889e4b38247924f45851e3d12772cee51db64b7264ec0a526f1423687592951a9145168a2908ca4133aec7e38f6aa1571b1497a537fa6fe1ea2673cce70f514a1e943879a98ef39a40a48582a50b34ec04a85829ea71594230858c9f7f35cc792506985b241a28a5cd3b012a452a832c7410e8637e2762cce70f5130b65fc80d8a09f40c48278a2121be3d7c61652c3821e422c02d92c29f0f3e1c935540d8dba503476253a3a746069a905c73d23593de63cd8f790f6a061c8dd4e7d9cfa4322939cd0b1b4d35be3628ff8a41b4dd43cb51218ac613c42c65229843e01848fa8d7324513e0e60f8d729c2b051c0ab8ceea42b05dc0694dcb9cd205242c64ce782421ebc16a8ce6a4d740941cb8f9b24d6372a7d2c311062e484e748917099cf339c3ca92130dda1e9c17d8fa50f3615741149215065638543d2925b1f053e967d29213224248342b086ed0f4e0bec6b7921506564ecc92d92730b1148363ca920ca4e739a43d285610b6e339c37687a700c21b9c36e92070f2a43ac3a99095204a49cc1cb839324163e246e48c530d7a33540d692291a8a359c6f183571c6e489c83d5273a04a1b9c36e87b323923d3c9398bac9adf484c37687a705f6448419892151f4a158467380610dce481c3ca8d6f21d61d4c84a902517ee41947df8d751a764d547a9821f2536034c1ab81771ace06b2890d2130dda1e9c17d8795242a0cac3d2925b22421e6c2ae86c51ffa3fe2890c79d224208a47085021a376066c0d65121a2424ecc3ce8e6924261bb43d382fb0656496c90a87a506621b9c36e8fa50f2a1ecc2dd873d24e63d3c78e9095062e0c447df858918ae15ac6788f9f0d7a33448019021250a31dc63d90aaa4e71cf43738e811bce08a49395121a4261bb43d392150f4a44843cd8ffd27ed448690986ed0f4e0bec90a833119ce44849048c9d062a3efc2c18d3b04523d4a7dfcce7045e3efc7a95209a4261bb43d386e70dba3e948908d6f0ad233c42b582fb06621e743ca87b30b761cf474091b91d12323434283111f3e340c9048583188634ec8b85121a4261bb43d382fb066248543ce8fa50f2a1c9c3a99095204a495c1cb90651bfe1ecc8908f9f0ad630fc2c652139f4a339c3ca92130aba1e6c9f3924b06560cc476b8e69276645a42db85610b1208bc70a8ba91e5e1ecc64e8f371ea648541ad92fb1d861e9c864879704ea14147ee8741241640948a74fdd9b6236cc7ee8e3b03ba42245dc8d6c9e5f08bc2b0873d1b621dec6d990190f4e19dc3388f311b5d2ea6909855d0f363b5c9d993e71f4a45a42b0858919ce08bc2db8e690f2a492c195833117ba2ea42b08589045e39a492587b30e7a36c46d990190f4e3f7479787970a0a) (ReplayFast.packedGroup 6 0x339c74e51f385aa0e0c6164b998ce61e5c7008b9923e545967a187ae9ff73fec8b24ca18f3210fc6505015a01a160a9e9d0eb0f3e310c6fd84a51e5645ea843c79b210e3c246a2527f8f624a5493f540da64e34c421b81a6a28f24d48a389329cdf04ac73752b1a7363e329d2c6752749420e136809d2105501e639879f0b761cf4626539b953e2a5c558939a9bb71e642498dda99ef00dc0948059052233da9abc2d5258d46665578aad176e2a5a8dfce810e1646faa02c12d06614b4602e8ea29caf1d247194f5585f23d544068e569abf314465385a51abd43de6ee87a4a4ff1ec4118927ea21b34c4903854922193f8e7168dab0eba386a85bc79f189a48d433a8cec988f481c3d4835106ae33bc6808ee31dad31363cf8c4d188e42da88bc495222d352e1ad87a50f520b549904cbb86b61e943d486f30c4a34b285bcd2b216d2f3e95c922a9cb30e047848dab070638241d4835b074a0d448dd87a90f4a34048098d2d1bb239643d98cc70dfa1e9c7718d7320322f3c3cc4e59848639625e7c7a923760d4476b8d731a8a06bc0d3803d005e442c5e78d311976352c8d68fe2a42b0ea490a4e73805e052c0c253058f624a54017803b221641bc3cb87a5259e1ecc278850504624c147398e2d05fa4af494d8f4b0f5238243c992c91d024cac87b90fa9ce71ec471192071a3a3eac3d488391d02436c704929aa0df41bc88592cf0afe39a401d87a51ce600bc3cb85e50872378c3d78f4320b24a6c7a587a90f3a38241ca92d90c4a321483d92d10dda19f430f940521b54b461188f431c724cfc7f091bb03ba071c0e092d119d541be01d87a51ce6378c017910b0f2e1794967857f1cd21ebc7a182d520de4a6c7a587a91c120e543ca8db50c4a38e41188c851fc24cfc0ee91bb038e07048cc92d18f3e340c17a85b725a24d5a95cc439257141be82c879ca3db088c12e50a38f26428c3d9525fa4be4942a00c5bb0f22177a8d9cbd11aa53fce3cd92ad1fe53fe616a8fd49e372f2c8dd53a18436369c7b052bb8f3219f495d53d7a7ae4e848dd50778dce41da962d2c50f614b2e3d3867d259547ce8f98ed8a58b19f49624f43870a1ec47a187950f51402e805879a98ef1e9c33e9092a50f13cc943525f8f3219ec2339092a36f4bf406c4f438f5207541c287b119ce1e648758db50f4e3d0c09684cd0bb2175416a91b724be481c36e86e718ee3c6c7fc832b23ca0cb41748de3236635b4a00803723d950061c287b119ce1e6463b8f1b21d63d0c09681d524be1b7426682d51b6a1e9c2ec85d5236e481c3738ff923ca378c19582e9236635b412f906302920cb41c6838b06320c4c3d98ceb280241bc3cf91f11b523e149998d0b183e431c6788507219546ce1c287b1071a1e748b8906303a246cc7f051ed84be052401491ec9ff30b5492d828f102e0a2c14887a506623fe43cd825f0292501a7fcc6c523b63fe412f8db70292418c5e29247247a1e5c299802909d6035470392b098ef0e143d8925f0dce1b7490391b721d63d0c6738799099a0b542ea85d9025a36d43d381d51c5a12c49e4913b20e60cc414582910f4a2e3c36291db1ff2097c6db8c77178a491c91e87970a6600a427580d51c0e02dc958c0bb218d2e3e3cd825f18ee501e5e2915d2479497e8db90eb070a3d0c3d88ce70f320b542ec812d1b6a1e9c0ea925f280e2e3c25893c906621e6c73f825f18ee2f147b08bd7256146de1c287b119ce1e647a184cd05aa176409690eb1b6a1e9c77886ef279244ec8398b8f236e41dca0687a50f361af46db93d319e13d0e7a190150f3615742ef50718256097a5c7c3850f62417492f50159e8643ac1c28db50f4e07543d88ce70f32405490386ef171e41c402c80510f2e05247b0932922a6443c2368fe8a21f38b416a812b04be3c768ae8bd72771454e7a183850f62339c3cc915326524054377814921d636d43d3920720e21e5c0ea8b8f071a494c23192cd0bbe38b433d86750eb21c2c798848f1bba0b5409587a506623bcc78e8cff23ba1eca8a9cf430bbe1e740ea83850f62405437790eb1b6a1e9c0a48f61240e41c43cb8b8f1a621b9c7a18ce70f320e2c2ae870b2052369c3cf91531fd2456c69d87b30256498a8a9c38b1b4e1e7c3ce8149070a1ec40ea8ce70eb2454c887906b20ea0e5c1218d4b1d6a37aa80ad0eb070a36d43d387b1280e40543d2828f05a23f5280ac12b03aa097c1c287b105aa43aca03901517163d0c99485df070a1ec467387991b66418c3ce8bc5230643ac6da87a7280e497c33a867b03aa0e341c5855b02923d845eb92b11c120d4486d8da70f3e1cf43d9830d1e2a0c547f08cff0ac2438467693c11c3a1e5c6678c34a56307543d381491ec20e143d8925f05aa43aca038fd5051636cc95890cb21922f24014936b22c606543cf873d17112e2e1c287b121d6501c16a812b0661417616a812b20e644ec82e4f439e020754095825e9d6b1e741cb90eb1d6a3d0c5c58f0902ba058c95a8e0d18424f342018e95063a0c648b187a69bd73c246f58c291b3d4f4e3cb87b119ce1e6477886ef0ab610dc277855109624f4a6b0c7a923821b0486d4eb78f52496c1478eb71bb150061c287b119ce1e6416a812d03aa43ac39e915b28023a542dd8e2d0cf619d425884a90966481c3d387a91ac21b9c98f90730662))) (q (ReplayFast.packedGroup 6 0x32761818c9ca6bf1e743cf935f26124d5469187b1046a1ebc8b58ec921d61ea42b08e9927ce3b548c58c1b2622121c2148bc71f353b5676a93550f6208d43d7916b21d648643d3879b1e3609540a491f717523afc2ef81dd0f4a459c5f98fe9237a4f0c1a88f511a62472a984c7a90f5e348c3d88ec921d648643d38d9f046a4d7c3ce879f0ac245ac74c9309251a3204633879b1d0a47dc3d291bd19d238b47ca8fe3097242241ba836f1c663a4c7108d3303464e441678d45240a378c6424ce98f52348c3d887af1d9243ac90c87a71b3e33a483692071d3946f62f285e70f2e016c8de4ce99a461ec411a8d31096e0bf47494c678f3a1e7c9af8d230f523b2494690eb0f5e158474c93090f6208d48b592190f4e367c6338ce90f5e43ac8c58e990f4e367c11a8e2d1f2a3f8c8cb8df71d2642249038e3300b634cc3cb82cf231233d49014ce99a461ec411a8ec921d648643d487af0f4e367c3ce879f22d6319c2b08ce91e3e34c417e8e9299d3348c76490eb240e3a7278fcc810f3a41b478f8cbf19d2371c61e8ca3194a38ca674cce519d1319e6408d230f621e743cf8561096e12e42578c2f1c663a6c63393dd20da328c65f8df8a51b43ac3d785611d324c243d8823527ce16349468f1b1a063ff43cb4f1ba7b209527fec5611d3241a43d287b1046a45ac8c58c1b1ffa4c4260dc7b1046a306a946c5610b1a4f9c74c87b1046a3afc681879700b6054c9464ebfa4321e9c3d882350f3609540a48ba903ba459c75f933f1a624bfc6a18f1b2191340e2b093e71d321ec411a916b2316462460dc25517524ca274ccd3b012a1632764d35f0f3a1e7c2b0858b0f3a1e7c9af8d230f6208d43d78561252a368c76493090b1e45ac74c8e771b5638cc2578c1b2112340c6c482cf1c4240948db4e9985fa1ec2764d35f0f3a1e7c2b08ec8a51b3afc0ee51898f36462498852198f6208d490c4e1f8c4a387c94653e7a7ce1632764d3550b1d348e67381250452095276ad3551ae94d7e9af84f31daa348c67381251d91348e3d8822919ce047c12a51ff8f3a1e7c2b091ff1a454d7e08f935f19ce3aea9afc79d0f3e1e6c3d4811f26be3aec5d4c7b1045a1e4c3d787b31dba0bf419893b31752386a9afd35f0f6208b408f8e990f521e743cf856122d633146dc9269220e4f0c95a8c430f2e40048ff90db1c124a6a6dcc7a91b72441c9e18f230f2e47fc8004db98f5213b46dc8ee323fe3c8a662c79d0f3e4d7c3d8822d023e45ac3d48561198a481c8a98ecb0de615143d3922121893b2e74c87a90f3e3b2c9c286bd235637628a9c11f26be3314903879d0f3e1ec411687a924d2095495a8c4322a533163d8822d1d321ea43cf8cc524d2097c76586bd231d4d7e08f8ce71d75466654e91989dab13dc3cb8ed50126047c02d8ecb0f521b1427c87b1046a3a643cf879d1cd245ac9af82f10606354c6f1930f26cf00bc3cf85610f5248ec7ac93672185354e6a98bf51766036a9afc79d0f3e1ec411a811f22d64d7c6d584f70f2e024c02d84f90ac239a48ca8c1521ba36740d8535f89ee1ec43ce82fd0f2e024c08f805b0f6208d43cf8561232a4d7c7194ed589ee1e5c02d87b1046a1e7c3ce8561023e024c17e8ed5232a39ac8b58e329cd71ec46d58e9b1cd64a5491c50c3a18a47fc66c90809d971ec411a8e990f3e1e943d78ecb0f3a1584734811f05b2377427b84e909f21e5c01880931d6a037423d916b2186146c9bd516b8b6e45aa9bdd0c31f3614747034ecb8f621ebc3d2879f0f3a1ea4734811f05b2377427b879700b6024c76584f70f2e3ad49aa937b00b608d4734927d03623a141b78bd11886428c677537985b208d402d803101260374087937917f12f4e7658bd303b9463e8d590daa56b20bc9e18796a20f39a49039107034d3a6674c82290f62339c8f74d3f8f621e3c69f4ebb8452095274cc12505fa1ea474c87a71d761eba74cc22d0f521ebc74c879b1cd240646a592869d33367c92d84f70f2e3a6495a87a4a16f42dc3cc53b39e864eca637c45f18dd4e161149384a74b4e943d85351a6a21ec26c4cd890f5d31363d88fb11e313fee08f84f31ff61e6a9eac79b0f3a05ac28b4d5b8f3a1e7c0e58d5a9cb339643ce5065a0ca1e72632c6c118c938ee7e68e3a9f1f158c7c74fe99fd24f528d8c70b236131be6378c4ca04305cc8105193a3261eba7accf59231d306e69d8c1a9d7f3afc3cc53b5a76a1e626d6c6ef1b59420e84187969eab3d543d85167a602459a8f5cc6f23d53a9e753879e9e5f04b4797535da1d64d72946c2fd25194c7e6678c529b3f0bf475d4d2389f245ec6658dc8a357333c8d552218eb648828efd38d23be348a7e4d3551f913a56095900ca79b04b42668ef6984339a40e98582a73306749cc52b585aa40ca7fec2d51ff92e2601580b701a9315e2c18c570b11346e1118d1aa2e745cc0d84c3599f208f47e8535588ca4d52870c05b00ba1e6496c87a69b670d3c1aa8da69b5b481c3768daca6731e3c3ca93389b5b36b43d35365a6ca160c9aad3550f312e2e36e86e719e13ad604990689d331e9c1bc8e98a237446c3d752dd809a4b729ccc193273130be6178e32a0eb1e543d44d4d82ea442c6a68588a0d711b46ba53018ab61ea29c8cf09272142fe85f8f89218e159c78093009fd3339c11687b0a2a7) (q (ReplayFast.packedGroup 6 0x4fa48878e691cce476c2c153e982560b5433e87a71c5a1e5437793e91cfe4ffc9ba8f43227a1e5a887d2530f2a3de42ec87af20e238b409582d506622f1433e87a7279241dc148828b24321e94887936d20ba1b1475b81a7247a1b7402e827d248e1e5c8a18e5d08424394954853301163c542759102a21f19f43d38f610f2a494c7bc85d90f5e4f24148828b1c5a04ac16a833122761e6c5c7910f240e0dc41bb9115032234b46778f351b293de63d79253025619f43d38e2d0f2a0b548388fd5066233e41458291178a177c74f855d0f362e3c733837106ee45747b08f79032246ec6778f351f09494e3ca84cd24a634f47808c1d0cea19ec33e87a70f5e41c47168f010f2a339c10a82230456094c3cf921928024d5461087a50f66162462b91f91de616842d18d4f19da3b646d88d3117161af42fa82d52026032c06393b6983b43dc3ca92531a7a133460e8f010f2a339c10a822b0f3e313499190a70b7250049aa8d5f21a130763ca92531a7a3c0483850f78f2a494c69e8f010b6e1e7c10a9070a4a71ebc929867b0cea43dc3cf8c1d0f3a3cc491c85b71e86158416a8dae983b133492990f70f3e307433e87a70cf615743cd8e6726021e5467390a121924e8c89587b30e7a16ec1158db126aa4c4c85b512b848644ac7a192a6a2574d542c480cb1a9d428692990f70f3e307433e87a70cf638b42ae879b1cce4c043ca835721424d548fc858922564b443d98243268a3542968c79524a638b433d90f70f3e15743cd835b0f4a42849aa91f922561624a07923906ae307433e87a71cce4c0439e92d1192e090c7ee8d4d181e4ef40b3816302ba3c24810908704a606b46138fcd064e30a420152d18f2a1b9c9a18db10f2e0de411592d0a25740941cb83a727da44ac3d950a18f2a494c33d90f70f3e38b47a182d5214241647a587b3204a4fb4895c12b229d428633d8f4308b24164a0387b2a1ef3074929867d0f4e19d42ae879b1cce4c0487b90a10f3a40a489583571b4e08540d850a18f36399c850835106b60d5c3d293a11f3a3bca850c79b1cce432c8508ddd0f49428616b8ef31f3a3d0c10d90a11ec2069c60f934aa1ef3074929867b0cea15743cd8e67099a43dc3ce8f31192a432401e848f26ea449a64ac55d0f364c041a883571b4e08540d850f7983a15743cd8e67260240a489583571b4e08540d8512b983a494c33e87a70aba1e6c7339301042a4e8a60ed2530cfa1e9c2ae879b1cce155c98084cd0f2a1f7402e805100b21e5c2318c1d225631cc87b8fed192a11f4647847719261e743d78ddd05aa1e948b293650b12315c9a18e0b0f3e356c10a85771ec247c482a818921924ec49ea80d11c761ecc7408f2d0e72400435e90b49c174fb41218d4ea2cb1e548b28e0b0f3e41649f64e0b8f36086c70591f1019e4322895d25319ce1334698867d0f4e01743cb84631db24c042ae867b183a1f7433a879b1cce3fbc8958ced24be16243cf8c49091e086c6e082d71ec2063c0cb8c7f0f4a1ebc2f58f431dae38dc86590a1183e493260ec05d0f2e1e6c73392cd0f5d43de247865b21ee1eba929c55d0f36399c3ca8ce724a63074232879b2602133467390931a62503473e802f0f2d3076980822726aa30742c452538aba1e6c73393010f2a339c6da90bb0f4e481c92981a71d7e4d5411185889d7f4c0460ed3551842133495b90d11a6208ac78c90bb0b52481c60e4c19a19230646a24f3b936226cc4d68f5f1aed353e82b85611a9d4b862b585889a7308b408f825ea6e71ec410c90709a4b349477b87b2a6071ecc69282430446096a692c7b31e86416274bc12b05aa1ecc74b8d24a14f1ec485388451e3141ae734814b029241ac3cb5099983242640d9930326e52ffe236879726aa34ec806825520d21e6c3d2855d1d3130760d688030f3d48263d4879b0aba42ac3d283790f4e20142ef812d04be3a0c11b87b30f3a1ebc09687a90f36157490382d121ae43ac1c283d7226e48229cbcf090f3a3c047e285bf272e30728f6cc1f076d3b6e8758edaa7cf4f9c86853d9a7b247b26ddce2d1b754c267a190eb1782397469d930897833d0c5e0540f8ada503a789cdab1e252fae0698e23213a2fac5ff912ca3b71e6c8ed93f6a6cf4d9c2c14d278f5e0b5487f8e1b2006349c94c5387a6aa160a60ecf0919de1e747e28c1ca2d70ef47d4536799ce1e6416a900c9e571ea49af87990f3e1e742db82d50f621e4c3d98f2b20063ab48758f431cba502491c879709f234ec06990691bc64d9c8b587a49e571ec49af87990f3e1e742db82d51c8e409427c85611b923e6c617849b233647dc9af87990f3e1e742db84f91b921584617849523fe1ea43d88c43234a1e9c36f8f2b26fe1e92795c7b126be1e643cf879d0b6e391c27b91ff188615847958797270e46947cd849b00621e9c69c86df25c23cec06e4ba9a4ae0e5c933d2670bbd47de69d935501b14866673879905a241ca5e3cce70f321e5469e91e49837339c3cc87a90f2a1e6c60d86c50a4a1e946b682d5240a41cc9914c1b99ce1e643d487950f360b5476a8ec50b7e34f43d484f709f21e5c8bd8dc70dfa48ec6ec925b23c93b563d486dd1fe23d2492d8cdf23a23c8274cc7a90d8a45ac7f84ec9a40e3eaa79dc0891e7545ae16a93209a47090c11e935f823e4d7a984d0690f2d) (ReplayFast.packedGroup 6 0x4b6c87d53df8f4e44649ef8cf0a4231e6c658811f1a72348c3d9822d2422481c1bc87a71c3e4b7c3618fab04a948469858d390f36339c11692110f4e0c1478381ff1ee94846658811f1a7208dc3ce82391a4633e41168ce71c3e3a7460282fd24223c1c198832b04022f745fb8e9122664b0c3d28d9322914dfe90383790f4e0bf49bf833126f21e92658d30b045a32c46598cad22f640049e18796995b34e411b879d0ac6340408f930b19f208b46568d7f27863f248608f9b18be48a49be8ff6a4531e5c69c8d230f66047c9858e850f2608e411d822d19ce38246a5835106b646ec1ab8dd924523da46d387a51c0a0f0438387a7182638b487385e51a6203f40278057217209ec8478e4f0f693f262b18d01204a4ccc8018eb106a243ac1c28f691f92368c90a8da89aff34046cb902526663ac41a881791ed236a2656ccb3195a1e743cd8fad1afe365a985d30b045a3df469c8d230f66047c17e82d50656496c96f8e0925360bf408f82d50662484c603822d19ce30149858f7d1a72348c3d9832b24b64b7c90281a5205a4d8a909c38507060b54985822d1efa34e469187b305fa047c195925b25be4814704833117ba2f14909935f047236449f9811f1e1e3a449da8ceb021e44f48428df10f2d364669c921326be08e41c282d5261608b47be8d230f660bf408f832b24b64b7c9028331178a4d542c18d9120160e141c182d51efa0bf4195925b25be4814704833117ba40b46c880dd23261e5c5ca93a919d5484e1c2838305aa4c2c1168f7d1a72348c3d982fd023e0cac92d92df240a419c909911f205a037288fd3550b063644805c4f32015484e70482d527e6484a985d30b023e3aea985c22d0de61e9c1828ce7240e4c2c8758d391a461ecc67c811f0f26313c816911f1e8a47cc16a87a523223cbc7fd93f7201a2f026c9ce651b264de43cb4d93a1d6364a5fbc7b317ee0c5c75692df223249b43998dab1de92e567878b95021d3d1617c8f44a6b70bd46f75273a40e44649398f16a447488c8a650e5825641a2889c78f222547ee8fd8bff05aa1ea467387991fe2382490290d71d560f7485d8db120ba1e6c10a879f0e7a1ecc1cb879d04463a54a0451fb97fe0b5492d913b065a0cac8fd83e12006439412b87a924b60b5419591fb26b61e6c90d87a50c52188c673879917fe44ec1f09003204a3c8485d8f5b0e1e174c2ab85d9042a1e7c74a87271d124bac868905b258239ec2d48c309eb70b5489d8bff24b60cac1f090bb23f64d6c3cd90032536339c3cc90251c123d6c76a82150f3e30dc3d9905b0f3a088c74a8f89263e35d29adcbff05aa44ec92d832d06560f848fd900321ca4a6c3d4825726b608543cf535b8aba30dc9ad87b320b61e7492c8ec502f62f1a872c80b07ee1e7c61b87b297ff0b543d4825f19f22ffc875929b20064094872925b22760cb419583f70f66403c83191830e7a1e743cf92191eb62ff43cd8d6d23dd2ff637e879d05aa0cb41958bfd04be33e412a8ce70f3234f47c9879708da4974392912119e1486694d8ce70f3249a412a855d0bb248643cd8e3524364f0488487a50f2e47d4964500f8f660b5492d832d065644ec12f8cf91e4237fc17a8727253d439616a8bff21d6400c81293f52536481412f8cf90f52339c3cc90e51fe2095480790db0f36157c2ec921b24321e949548e2d0eaa31f433e91d106621e9c5ee8291178a0fdc9e487b31bfe1e5c8a786870d12376c82f8cf327761f747f78dcb24794eee1ab93bb221233bc6b98c4b03263d829ddd1f506e2312c0ce81aaa553339c3cc85d924321e6c87582d5212634c49e0879725924d1c79092a927761e7a9a3cd3106f2503417c934707d94aa612f873d0f660fdc6eb4bff84be33e416a87a919ce1e645ff879f25524c6487286c31d5a1b1481287a520e61dec83191831b914c6692d913b065a0cac85d877b07b61cf498c9002a5530b543cd92a924b644ec906832b21760f6c86b52a98f362ffc3cf825f19f20b5467387992552435c75591fb204a307433d833107ee1ecc39e8db11bfe0e0c94f4c1d8f3e097c673879921761dec831879d1d2a310a954c79b0f52339c3cc8e091a5a095480785d92432399c7bc9093217634c4a069173a7821e5a5ffc2d50f52339c3cc8bff25364fd48018e0917e21e6c1ab920d1fe2095480785d92432399c7bc8da722e5483616a913b1a9642ea5f8c25f0f52471470482370f3a33e416a90e524b644ec85d8d4b04aa35b62ae8d6d1bc62f1a872c7a921ca3fc25ffc7a919ce1e645ff90bb17e24174872c55d04a92fc616a8ce70f3242ec83987a52276097c11e87b317e23d0c12a4bf18f361ea4673879925b21e9c7638e9522862fc462b91c097e31ea427f934327921e5a5ffd1fb04be08f43d982d50f52339c3cc838507b209545ff8bc118ae39a45f8879b1bba1e9499090e509fe4d0c8f8920ca1cb08f43d987a9238243d48e28d9497e31ea42ae8de517e23eaa8a1cce7202a1e62673c229024a339c12a50f5a1ea1ea29b6d37d105e3b6a9ffc3970f5d476e9809400a21f089c7074d879f6a361c4e99037138d4a865c592a0a5632d243d48cb1252239b495853e99a76026ca0453c980ba4f027bccf7909621ebc90cc12b0f2a0b548388cf90bbe1574806879a9ef304ac7bc85d90f5e0b5490c93c90f4a)))) (q (q (ReplayFast.packedGroup 6 0x85469187a51a1232a47e981491a86306486487a91b4e33bc7048c4703822f347bf87b319561ec43c793db25b236c499e812d0f4e3ec49d090af203a1e5c72a80a921c234ec71290cf1db2489c2a590a8995734243cd81491832085465490c9188e38246d387a9195613fc80e90a90f2e178c9798ffe995734243cd8149183233bc10a8385247e32a48648c471c1232ac9d087a70bc642a480091349fa71e6c3d7879f042a348c3d28d09195232ac7e98d731b4e33bc6a290c902b6057c5e587a91c12311c7bf87b302564d0c3d88e8504be1e4c7ba837925ea35a43d392691c5a178c73e90a920021e5c96e805525aa4ee27bad08b1c123dd26b4d0c91c120de468e92f50f4e49a42f18d691cf94d0e84593430f1e1e5c7ff93db06f2347474292f50f4e3de46c185e31ad14f6e84590bb1ef209527bfc79f042a08f49718f7f0f624f6c3ca8e789fff3ffc0d98d8121513dd68f88fff036644f485487971b03178c6c04fd3a1161e6c7338c189a471e6c3d2879f1a461e9c7e98f7521161e6c0a4821b007a32a4655802f0f2e17a4236940d20023d427bac79b0f6200bc3cb93430f513f4e845910b0f3e00bc3cb85051fa6160c3928f55a1d60de47aa4fd39fa61ec270fd08b2216160a691cd2321161e6c967908b22161e6a691c79b195232ac800802f0f2d34e66738948a117339c3cc5119a23243d2658cc191a8a2f2c7b44ce799ce1ec43d78cb10f514c2e11b825e99630b54658879f023e4c2c8458e851a72348c3d98793045a339c70f82fd1e0e36ac711838121d648947ba935f19f24ecc9208e6920124fec6ee90291c1a40649e18e091a9639643d287a70f2e3aec71e85e5220e378c668907aa117339c70f822d05fa388c8758f75023e1e6c845914b021d422e116811f1eea387c17e8ce70f36388c02d879709ee30fc69d846d2115387e17e836f19624d7c1ba8e1f0f363c249c4879726c60de43d38f75023e08b488e908b021e11b496781a31a894476116811f26c60b546738d3b010e025c61f90f31c35387e9b1811f06f21e9c70f920719624d7c3cf8d391a461ecc67c822d261e447496f86c523161e941c183d705b2446c7568f69204a340473291af1f4a1d1c77a5389823e4c2c1bc87a71c3e481c7ba8d391a461ecc116809300b64f0c087930f07ae462c96f5363823e0de43d38e1f06ea0dbc9038f7519624d7c69c8d230f6608b475d87970126016c9b14f7599624d7c9858d391a461ecc08f822d1eea4e24903837906de0dd43d38e1f1d761e5c9e1930f1ac60b549bf4ebb9cd23aec27b84f10a0a1e4c79290f4a7133dd47348cb126be1e7c9858d391a461ecc67c822d19ce4e246f790671d4a1e4c80481a70f364f0c95a80fb0f2e388c78384f10a0a0e049b68c431b563834740940f1e9e3bfa752c22d023e09526f7cce7060637ba7bac2d519624d7c9858d391a461ecc08f822d1eea1e5c9e1930f1d4a3ae475a81e70f4a3ab49908ec31f8e481c9724ea5845a4c2c7ba87972786047c752920706f244746cf87a6a23b4d5469c8d230f66047c116930f25be30fc8c54ea5a6163dd43cb805b012632c49af811f045a4e24752879b261e44743d28c9d1af93dd6658935f023e08b46738f75250a4d5461f8e9ca50b4e2467392851c460c0c97d5285a1d60e0c94291709d87339c7618e9ca713339c17893889d870e0c08f822d19624d7c6738c0520ce30fc69d935501b13dd669c8d230f66047c1168f750f2609527bac11f06f21e9c70f920719624d7c3cf8d391a461ecc1168fc70f363dd4761913f1a72348c3d9811f26160de43d38e1f240e436c37b86fd045a1e6c9e18cb10f3e3a141ba836f26be33e47df839b06b646ec6b98e3d0f4a34046f185e523824be48df8c850e5631047108d3103624e6486c90dd0e9248c289fd0db0dee400c89f90eb26da1e946f0856923813b0e7048ec29eeb481c6968ec29f8f481c98790ab1ed61e947e3911b1a023da2658d30b1a72348c67c811f045a339c11b879d19624c3c7ba93c30f4e1e5c70f82fd05aa38149038e9b1b9a08040fe8e1b1cee0e0c9b685631ac24a149c38c2c9ac34f0c3cb87b3023e09543c98e690a0a37740d88e8121ea1e946b08e0926b23d026e6ce9b2616339c116811f1a7233e469182370f3a32c412a930f27861e5c17e82d51c0a481c7ba87a71c3e1ecc3c9879b1b9a386c73b93b326da4904a0785631cd214148a28ddd1d0243d43d28d611c123e449acd33326b1373690382d505fa3dd43d38e1f04aa1e4c0ff81fb07a637340d19325250a0774920532589e21414789932521e94906942901521153a6e9858ce7045a047c69c8cf91a4608dc3ce8cb104aa4c3c9e1879705fa0b5470292071eea1e9c70f87b30f261e6c87592051d36386c86d82010dfa1bdc80092411ea648cc8069121200643d4760872b229d48ce6738e1b023e422c043809721e5490692092329b9b4d8c6e681b09c0b38143d982550f264c3c3cd8e231e0e3b5c875936d1b5607fc99985630aca06bc77a8f47229e39a48d84cb185aa32c27bacce71ee932c69858d39045a339c65887a71eeb0c141bc8f7503fe3c1a658ccb1242234e469187b3023e3a143c98cf9045a339c70f92db26660bf4702926d1fe23eac3608d950d861e9401d8ddd1f063982936c6e91e2649b296dce091a5a) (q (ReplayFast.packedGroup 6 0x432470487af1bba1e941ab8c191a8a1ea4115920706de0de46588f691a3a4bd486d8f6d0f4e34045e485d3217e49dc6658f7f1a4644643d952259e0e48947e294091d3e47a294ad1f70aba1ea25efc2d721d64094801515599ce422c6098da91a621f2c8aa9092a3ef47dc5ef822b252a1ebc16a9003204a4bbc09685dd04be1ea490f905907e20fdc8a6879d213a0cb48a08e7ea43f422c3d487af04564bbc096825f0bba133494a82d5200640948fb8bdf0f66487c8558e8b03ce358c06a924f279d42ae845822b17be47dc85592950f5e0b5480192ef025a13342ee87a90f66487c8128d9717e2444c39286e71ef21dea5f8d0030f5e1cf49ae875b17e21e7a90fc25f213a487c5f58fc31bc6358c9e752efa156177c97787950f513c5e67390931eee160a977cce72156177c94a87af05aa4fd48fb8bdf1c1208ac711909d234a38b43d392bd0f2e4bbc673908b1c5a4a4c8498f17245630a470a5295a11643ac5ef8e09252a39743cb8d2f025a133479b92d309e643b2969c22b1e56422c8fb90eb252a39743cb822b1e2e4b4c3ce8d2f0bba3cdc266812d17be382475c90ed245e01743d38bc3004e02e40698ecd27d230143cf87af1b6630ac3d24bc3a11643ac94a8e5d0f2e47dc1158bdf1c1234bc09684cd0bba3cdc876922f00ba1e9c02a8f1717263ddc27c8eb917862f5c969879d226e133c2648c1121564df49dc8e2d1d3247946f1817b006248ec3d48f590f4a3c0c36f8f569d330a343d287a921f61ebc74c927323fd4b4e84590eb1a5e3cdc266812d252a39743cb91f717be382411590bd1d72090405b92d3280a3f545ee90ed09e64df2876cc3f25da43b29bece69245e015491e4d2f8f5e339c8458d2f2156177c87592951cba1e5c5ef8c1123ee08ac1d2937d187e423476d8f77245e3c5c8498e350ece3c1c61487a924ce3b929bec2d517be382411592ee9a5f42ac2ef8d2f0f661e4c3d44d2fa116339c85585df21d64a5472e879723ee2f7c704822b0f521e543d782d525de30fc7348d2ea5df34ec9aa92ee9e5704ac12f50ab99f208ac83851f78f5e422c3d4855d23ee42ac3d28bdf1c12481c73f822b05aa3cac26685df19f241c2795c12b22ea47928fbc7a90aba08ac3c987950f5e1ecc16a91f71c5a41c40958243047a0cc43ce879f1e560fcc2b0937d1c3547de8458bdf1c121ea42ae87af05aa0de41b79207045647dc3d292c90f2e43bc73481791c2a425c9fa8429178234ec97750efa1161ea4903837923ee1e94964879717be38242ae87af05aa1e4c3d987950f4e0dbc11590ef1a6210fc60781b126e61e7c7ee90710256090c7958e7525de10a48d953738f6608f49b951b38f2e1ea43c987b30f5e1e542ae8e0920e204ac121823d1e564c4497691b323754bbe3d487930f661ebc3ca855d20e204ac121823d1e564bba877cce721161ea43c987b30f5e1e542ee855d21263a54838812b048608f479590ef262147de67387af0bba2f7c1bc87a706de08ac1a78f6923ee409c3cb8e39224a4adc8725125a11634c421f91249c73339c8458bdf0f521ebc1b783790f4e17741a791f7204e1e5c16a87930f661e541158d3b212634c421f8c0f036236cc3cf8fdd1db6400c71c83951d9d409e6738379257a1e9a8fbcce71c2a4af43cb4bdfa7a62f7c11587af1a1247dc86b90eb0f521574838926799f2351c93353d385aa1eba85ec12b04bd4da6673908b1a763f849b490bc97f73ae469b8bfb1d9d2f7e84585dd0bb21334096822b0f5e4a6c684907117be0b5487583811cba40943cb8eb903ce4f4c8138bb51a6e399c73990151a9237b43d48c1f0a4e44546d45027a1164a6c3d78d09045641c45ef9025025a133416a90eb1cba1e5c75c81e70f3a409c3d993d3070217542ee85d92412342c6d38f171a9213cc69d93091e5e1e949fb87a89a1708ac838812d05aa3ae40f3879d17f6342c3d48f731a763b3c61f8c05238a45ea7b9c12d1e5e41a47ac87a50dee4c843628f7319b21c829e9d08b0f3a1e7c9e9850d1d19409e845812d1d06453428693d2a3ef08ac16a9355025647dc5ef907119f234ec81390250f524ca43c9929b0f660e0c72391791c892f7e16a8eaa976b422c09682d520192eae8458bab176a40345ef8be522e21e746648bb1281234dc3cb913d0f3e39748c390150a0a37a43d24cc9844208c46644de9a66637a474187b2a6674c843d44de9a11616fc058900d1bd247c499990cb218e3b841c0929a9bd3422c90383791bd2419c716833097633d0c0ee5067a1161e9c5f28bdf20ce1e742df8bb5176233fc1fa83fb20de50247534cc9a8121e7a67fd08b00761e940178797007a2f945ef90670f3a02c467f87a7259e10e42f28cc92002336c33c8e01253e1cd48948f9119ca33848694cc98f3a1ccc8638cc919a932a616a87ae9a133d0c94d4e618f36351473083511ae5348e69187a50f3634243d78ca921d632e465f8cc10e4a1cac5e581411ae646ec9ce8e609797422c3d8879f0f36085460c8d450f52369c6778f6d1e122f2c3ce92e3247e04ac742939718ea3d5485687a71a6210fc73e4c75a11631cc63a8e4aa15b422c3d987930f3a1ec48758f550f4e1894856906d19323f8c70087351ba637fa91fd08b0f3643ac91f857d27b23c6c5d78df5204a03348014ca9a116339c3cd87af0f3e) (ReplayFast.packedGroup 6 0x40545e0924b26561e747089303198e3a043d386e724c943fe27e8bc121fd4dd68459295025a4c8416b879b0f4a1334733915d0f5234b4999822b04be17742ec8d1d26ea43248658797006e4b3c3d382f91bae3f545ec8bc517ba014491e924309fa49fc70f52cfa11600f43cb87a50dda1b7c96785e5260a3194800907b199a43ea696c7a526420b5c09693330bba176469690111fe21ea2808d0eb25353fc6115825f1fe2404436093ee9a3b1ebc99087a5252a1e6c16b822b240e34743d48bdf025a17642ee8bb504be4bd480886c1240a4fbe62b8d4727dd2f7e84592950f364c8416b8e9521161ea43d28d1d06f20dbc9039295264243cc1158bdf196e1e7c691940d190e320c6448f2b196208dc11e87970f3a3e6c3d98ef51f22158c3c98ce5238150368458ce7196e1e7c94a879b17be399c1bc87a70f4a3474903932105ae08ac6588797281a4af49f185e51fbe38b45cc8edb0b123934418812b261a3d2a658d08b252a0dbc691879b1cce1ea43d28d1d240e1ebc01793751962398470491bb179234047bf87b30f2643d265bcce721164a543cd8bdf1cce0de43d38e870f4a34741b78375240e4c8411584951e5632dc61d8ca11a624c9c8b94cb7a1161ea43cd8c8719124e447228d4521961ecc01e802f259e38243c9879709e232dc87a4bdf99ce422c1bc87a71d0e1e9468e836f06ea4c8494a879b05ae43ac63c920527ea35cc5ef8d2b2722351401e802f1e7e32125efcce721160dbc94a879b26420b5c3d287af21d6435c8dd920517be31e41bc87a71d0e347490390f304561e7c6918f131c4a3f6c17a93531e553c4e3cf87a91e261e4c3d9823d22d53c4e3cf8d010f523c4c87a91811f512f3e5e7908aa1e733e41158f2aa0234c843d78f4320214c863d7908b19ce4a543cd932102961e5c8798dcb029a05047348dbb21d608ac0958f2b05aa2eac7ed8cf90f4e4ae497f8e491ed23e549ae935b213a4af495b912d1f1e17642ee91e5076e39fc8dd83b9198d3da63cd836f1ed246ec8f68e60a643422c94a879b1bba1e948798dbb21d61ea4115812b1e560b545d58fdb240a4c843d392f91a8a3064864835719760354266901f0f2e349c73e933f1c6a013402a8cef02be2f62693cd27211532ee84592950f3636ec16a920502561ea46ee87a526422eac3d392f921920d5c60c8d4504563cac7ed90f321d6078c3ce8cbb1eda39f4693d3012526349c1984f6d99ce422c3ce90f31b7643ac1158d311c6a424c7b686731c92466a65dd2950f3636ec16a920502561ea46ee87a526422eac3d392f921920d5c11585d90bba32ec97a8ff123e206bc9ae8cb91acd3db63ce8dbb21d64a543cd822b1c460dbc7b48f6d179243c485f4fdb82561ea43ca8fda975704ac6dd90eb0f5208ac8d287951fb71dac5ff50f3a52a48943cd4dbba52a1e6c6dd87af176a422c94a8dbb099a1e6c733812d0f521774654915d04563cac2ea85d91bba1e9499090f301b23f6c0698d37175600dc3cb93df1e860774a0781df0b1e13f47d5923d035e2e945cf8d551c7641bc3d34faba40e4a629efd08b252a1e6c6dd84cd025a1ea42ee8ca921e634dc3cb80d3006e08ac7ed8e671bba1e94990915d1e5617542ec858318ae351c27e85050f664f7c7d594051faa481c9f050f3a11636ec09687a90bba32a494a879b1cce37743d29321099a45741158f2b0baa1764879858318ae16246a38ed10f664f7ca028fd517ba4b6c3d3837919ee48f4943854d1a594b6e845879b1cce37743d287a925b64324943803725f22e3c3608ec8a7bf1ecc6ee87a50f521e6c71682f90f4e4b6c864937525f21e5c7c286c10d7a40949ef50f3a1164a543cd8e671bba1e943d48dbb195204b41158f430136022c0508797281a43cc9328e491cee1e9c71691eb260a4b249b490c9240e1bcc8f8879ea1e7422c6dd812d0f5232a411592cb06f20be487983ec9cef43cc73b4dbb99ce422c94a879b0f5208ac7338dbb005e1e5ca0687af2216424c7bc8e2d1e563a7c2ed879324ce1ecc7a18f4b07e239da74fcce7211608ac94a879b1e5633e43d48dbb00761e943d782d502564ccc733802f0f2e503488590931ef238b401b80291bc6177c74f8fd506622f145ee923d240e0de47c887a70c224c1497c8b9920fe351c9bb510ba216422a6ddd2950f361ebc6dd9225a1160b5474a4dbb8f5e1ea41158dbb244a1e4c9e987b302563cac6a380d31c8e3d0c7a580a122594896673908b1b764a543cd8e6721921ebc1ab8c191a8a1ea4115812b1e560b5467c80d51d3e078c73e879d1a6238d48498f79244a0de493b87a708fe12047004dbba1164a543cd8e6721921ebc60c8d450f5208ac9298dbb091e1fcc784879d08f23f84673879b1bba4324704812b1e56352c67c90791d3e39f4698909318f649427f0c79327a61ecc0958f2b01ba391c6a38fe11e860e547a54f09a52a1e6c1ab87a9045605747b48f090f261ecc0958e109b77422c3d49253252a1e6c73390c90f5e0d5c60c8d45090e36ec966815d1ed23c2684592950f363c243d4822b02563cac7088cf90f663a7c84c8e0d1c6a3c1a6ddc7a90456176c3c987b31e56391493390251e863d2a966d08b0f3a4a543cd8e6721921ebc9668797090e1ea49298357183208ac93b92251c6a36ec9e05277a1161e7494a879b1cce))) (q (q (ReplayFast.packedGroup 6 0x410481d8d0f1f36359c5318e0f1ca6088c8178a0f1aea285428f9043135a351481e8d85005e385c509879723c240c496590352096375c72183f723322b0c8244d678e4a04ac3ca825117fe481c37787531ace06ba7cdcd392116431450f8a3b0f3e47647dd8d790f3a477c78a87b1279a0b545c893d7271634847dc89c90e4a0d5c9e5899f123a1c9c2b090eb025649647e8916f23863cec6c38a19208240ec68789c71aee1ea458e9095204a43047708f9b169249d455287a516ba41ac5b3907104ae088c3ca8d75141e2eb428f8a151cda26b46a290431a3e3614017903d14261e5c68b9031259613f4817904b1bae274c68a90df23c2414481a904d23322b0c8248e4107f2397c7d78f8d25624e6c62992a124f23114617525999f2496412b5049a1161ec47e8879f16ce1ecc82492d7163a445a862c2d50f523c548628cc3196a1ec4831824319f21e7c393872522263152661d08b05aa04ac3cf87a91e2a1ec412b87950bb21c9c5c8909526ae330c81287b30f4e4fb4a039300a18b422c16a812b0f3e1ea478a87b1218a095c3ca8727212a4d5c8128ba90f663a249f6870b0e7a501c8a78e2d1e41431616a879f0f523c543d88cf90486418c86291138f661c9484a85692225431678a87b120c6090c67c879f0f52372c86292450e4e1c9462a5245a1163c5412187b30f62418c96287a70f1e33e411192451c1e3a2c8ed85df1baa3d842ae902927314f3678a87b10f524f343cf90eb0e4e3cc47e5879d0ac23fb409582d504ae400c67c92889fdb422c67387b11fda11e491a4fcb82563c543d887250e4e1ea49e6879f04aa095c77b822319f2418c3d98c550ad2444c16a9094a79b1e547434f31a1163c543d887250e4e1ea409684cd196a095c79893cd18aa422c2668f150f621c9409682571e624f343d987a920c633e43cf856922260b5484a4c55a1161ec43d9878f20c633e43cf90c51c66163462a8fcb1a563a046468e8a9e63422c09684cd04ae33e478a87b10e4e1e7c3ce85611fa23cc47cd902505aa425278ad2950456383a953d2a707123c526c2cf271b0a274c81b8d1ea643422c94a87b11ef21ea2980cf9f1bad3a1e74387af21d64c04780907105aa08549904e87a1164a543d892530f514c0684592950f624c0492987a8a6034c04875929aa603422c26685df26021e6c2ae87a8a1e708dc10a90bca603339c8458e09252a1ec43d787270e4a13342ef930126aa0d6c1ab87a50f52157487987a725963a1c376867d0c4a3dec3cb90db194e00bc63b814b19be351473e82150f3e42dc2d48d3f2722366c3d98c0d204543ce84592950f621ebc26690f30f520d6c3d285df06ae0d4498093551fde369c3cf8c710f2e107416a848f191e4252638d08b0f3e31c426685df0aba4a543d887af0e4e1c948759301005e052c6a2939106e24aac16a9095204a3e1c3d9920b1d113e1e3d7905b1f0d323e81292950f6211e4647879d27fe4fb26d3c7af06ae0d446d382151ec235cc095837117fe1da48aa4fefa1161c9c7f750f399ce422c94a87b126aa133487992bb0f4e360c63c87af1a3a177c9808cf51d420d6c1a883570f4a196c7f7d0b71b4e08547b08d731b963fbc8fa4ea19c123a843d44cf59b060b5c5c84c13842a304a750c79b09ee15747504d1da52a1ec46c187af05ae425492b8f010f3e08548384d83a1164a543d892530f5143ce879908b1b06133468e85df05ae4a543d8935521d631e485b865b0f4a33d43cd855d0f5142de673879f246a1d5485b4d83a1161ebc2669355252a1ec43cb8d1d0bbe31dc16b821521e61ea42ae8d831d461e6c612818f23762e42879d08b252a1ec492987a89a3b34743d44c7799ce422c698805d18ed347684592950f62494c8758f0105ae49643cf821520e14c8692c879ea52b4a549908d1d21e60b5c3cd87af19ea380c6ee50f3a1160b5c74a879a9a3b422c99082d7252a1e6c74a8ce72116347494a879b264243cc16b822b1a5a42748758f9527ea424c3d48d31179e1e9c8d287630bbe313c75193470f2d42768458d2d1a3a4a543cd90f30456399c84e8edb1c4638d494981a69db7422c6738e671db6424c6989075034e4c042ef4edba1163de43d4509d99ce42746968d1d0f5e4c84879822b1e863b6c61f8f171eee38b47ef8c8719063cac0958d471e0e1d9c5ff4f079e0e36ac77a87a8a13b422c6738d2d1a3a4c843d292950f360b5c115909d1cce4d248868e231db630fc7bb854d1fbe06bc0d3865b17263f54795812b174e3c72886cce704564a543cd93211a3a34b484e90f30eca1dbc2ef8f17221a424a9a4d08b19ce38b471a90930a9e069a84ecce705ae43ac7ca876b27ea424c84e8d310a9e4d22696d08b1a3a1ebc3d292950f364c8487982d7045604b426685d90bba097c696933321d64d749b8876b180a2fac8d2909d17f600f43d383f1179e31646635333a1161ea469687a526420b5c94a879b025a4ccc115825f0bba176426693751c12376466b87971b6e405462b8d47197a440a66bd08b1a5a1ebc94a879b26ea1e9499082d7025a4ccc2ee85d91c12376466b8e670f5208ac12f8d1d21fe47c43cf8e8f178214148008e071d02333c8a687b29783422c94a879b0f5e347411593751cce4c843d28d2d0f5243fc8f8879f1d1e0b5c09693330bba17647048dd921e6) (ReplayFast.packedGroup 6 0x3ae405e80af22da1ea49a8855d1bae0cac92d90771d6e34dc67886fd1f421eca900d2250f3546be3d392d90f51417682e91af0f4e4b643d4505da0ba1ebc3ce8dfb0ac216dc93184f91c3a48046e351af8f523a1c3d7905d1cba1e5c94082d526a246bc2ae812b1d7202f4057916d1d2e4bb491d917b199e3adc7fc4e978f6241742ae94011d0e1ebc72e87971d2e3be282ec7af244a1e6a832ccbd20c9473e8e787b10f5e1ea4377855920ba42ea900d3510f51473e3cd92250f5d45be8b791cf0f39489e913920097132e243d45263a1364a54a0492631c612e263d78b890f2a4a543d84b8997121ecc5c687a517462e745cd8ba11d0e4a543d882d51bfa3b147d392250f363004994855d0f2e177c01392c71a7641a2762cdfd0f3a4894994c79b265245a4780879f042a41c26fed2950f623a1c16a8b89171a1e940968dfd016e1e74912879b1d8a15743628ed497132e343d287931d0e0b545c4812d1bfa02dc5c3879d1f9e48943cd4fcf8f264a543d88e8705aa034c69d909b0aba1b146f28fcf23ca496c75b8fd70e4137f65c687a501aa3ae40148dfc97131e4c94a87b1244a1e6c2ae94010bbe1e7c780821520e12e365c68b890f4e4a543d8812b265a1e543d4532d8f5e4a543d887a90aba1bb48fd4b8d8f3648943d74b8997121ea2759d09b0f5d2e265c48795252a1ec25c4cb890f5d4b1e3ce909b072e4b1c7594b89a52a1ec4743812b00560b4c147922517121e6c3ce8b8d265a1ecc3d485bf0aba2f1a5c6c02b05a603545c691cd01a60a3c8f38ecd17de1e5c7148c010f51479e01591cd23ce0352828d0511e9a3ef28fbc725252a1ec27decd771f79498e3d8926323ed41a67d380d69a6f1ea469b90691e5e1e6c6b787a4a3ef1d0c78c509b8256426c8fb87b1244a1e6c16a8f430f5215743ca8e8701a6378c1118ff309f2306a7cfcf9f27d9426e11192250f36426c2ae87a8a137426c3d4908b01361e5c8fb87b1244a1e6c16a8f43255a1e5460090a502561e9483990bb264641c43739246a137026c3cb922509ee1e6a60dc12b0f621e6c16a87a918364ab43ca879d21363b548bf90bca3ef48943cd91f70aba1ea28fbd22523ee1e6a78ac79f1e2a395a845c2230b02422c2bf90eb221e1ec439287af218a4c3a887d295221d4c3e3cd87b10f520b540959071255a4c3c76a92472149422e3d4822321161ec43c787b30f2a1c9c3d78cb50b0215fc87590c50f360b54956900320b640943ce931121ae41c4737812b19f2391485b8481249d4c460959310a1af422c3d8878f0f661ebc8758cb50b0243143cd82d520b61e74801839527ea435c9568761212634c42be857f19ce30cc3af87250e4e10a461c841b0f4a1e5c1aa81531a3642947d68d0d19de2f4c9458d0724d631447ae86f92102496c3108eee9a37422c3d8878f0f6643ac68d85212445422e94a910e9ef33de48454ce799ce4f9a61acc3521153a5674a908aa5974b2c84552c5a58a422a637cc6f2115417682e908aa28f451c8454d399a72413a96cd2d9211535de69c8d769af334e46bc5239a472422a7e8cfd12115396e72d908aa2bf457c84551d9a3b2422a839d073211537466e8908aa01b40348454d2b9a56422a72ece5d211538c6718908aa67319ec84552638cea422a929c4732115399e258908a99ef117c8454db588da422a853c4ad21153c5624d908aa127339c8495225a44a431684590c50f523c548538db50f4e33dc73387b124a6498c3ce82d502564ce43cf8dd71b6e1e5c9d287b31a4a351c1cb831d06324d9c2c48e5d1aa2415c27e915d277a05740b18eed015e458c9599021254e37aa9d2d08b1b6e1e5c16a812b218a1ea478a90a71b6a1e9c6eb93390f3e1ec43ca9351246e4e9439e915b1b624c8433d86e704464d9c62b91f924c240026dbd08b05aa04ac86287a91e2a429c6da87a71bae1ec43ca925324c61e7499c879f005e36dc77c8c571d2e0c3418892370e7a46e45c58db0a14f422c931879d05aa04ac99c90c50f523c543d88e0f04ae3bdc1118cf920c61ecc85392c50f1e38b4839867b22761e9c6d88331240e1bbc3738eeb0f2e052c01790e12556420c8d693069dd7422c3d887b30f1e36c437387a5214e19ec7168ec70f3e3bac6f390011d021af48dc91d518de453a775d08b0f621ecc3c78db1214e19ec2c28eeb0ad23e7c8eed1b91715498e99c879f218a498c2b08588a4c7422c8628f1502564ce43cf87a90f62088c7078db51ef21e543d390bb22b61ecc93180a10116477299cd3391d061e7299cc21502564c2a741d08b042a43143d48f150f62399c741812b1c1e4ce47bc8ef127b6481c8f88d089d07422c8628f151cce08543d487b102560b548388e0f26723a0c8a18cf9047243dc6da8f791de24f6c3d98dad18ae1e9c9918f610dce1e5c7408cf119ee065472e87331bae457475490d4a18b431410a87a91e2a1ec4095933919721ea4862821520e233e4095930b0f3a3a0c78a87b126720b54875900325364fd45ff91c506ae481c37787531b5247242b18dca997332e45ff50c59a72422c3cf90c50f3a41ac8ec8fbb1af2477c50f93cd05aa04ac48e8a3b21d61ea478a87b10e4e1c945c890950ac22d7493a835727ae40943d28aa527964e2c4e4899f1a423ee492c8fd1218245bc77091c31aee3cec6c389c71432)) (q (ReplayFast.packedGroup 6 0x489477b90f30f2e1e6c970929b02961ec48648d450e4a42dc7288ee11c393b7691290eb02563b748068b890f353bde77b879b244a43ac0968b899712416c3ce90031c8640ec81287b11d66453277bc12d244a43ac879879725c21ec439287271dee2e2484a905b204a1e746e2935724b23acc97e8eb89def04b477b922525c21ec4393872524362a943d290f325364c048758e41163a1e5c8ec8fbb135a4e3482c879d143e37149ab8cf9186a28ec8b78fb9029635148648d791ca24f2c8eb8ee1133e27249c589b11f1a361c4e3904122b24f448219039272a34a44e98caf22be2a6c556939b252a412c8188e951b0a35dc8e19131123934a651d8fb9207234a47938d191aca3a5467790311a1a412c94a919927364a4493c8cf118c6374282cd22521d6416277bc5611dee1e72912d2251c822c74879879723b23eec5c48cf71cb61e7450f856123be48e47af8f85123a37cc4cf8de518da34ec09589d31cd213e49c18f8d20823edc72e8cf9047a091c51d93d12072370c75c900d1bc62e1c018802d135626c44e58d8722b2410c9ca92fd204a3ac475591d72116412c94a919919da32446448e0902561e5c8598fc120fa1e9c92d805d1c76489c947800d219933b627c8ced1a563f4478a8c2f16d2397c8bd92b11f5d4bf63ce856125fa34ac8f74e5d8256390a72dc2430256390a879d0f30f36396c3ce8b8920b643ac72e50f3a5c21ea487987b124361e948e792caa1e74b843d490f31b6a46bc3ce4db59b6a4892845d08b1a713ace759927a9f6f3edc81f4d29a11634a27dccfb71f7131b67598c6c9f0b3acc2c452399d6648e272dceb31cb539767598e5c9bcb3acc2c54e95a116284a8acd08b14293e368458a16a53700bc3cb5301a5c21ea47228b672602397c7d7929b1ca22d247c69159244a3acc97087b117123a546f2529ba60246bc0958eb325c239143d8929b1f0a40947219355229a489294dd0eb25354c063d492e121e6486c3d29301258a1e9c8e7ce4525c21ec476e812b239e4252962d2e11c121ec43c78e45258a1bb4312877f21b54c06875929a9c8b391498082150f3d4c0697087b30f5239148798215260204ac76e92e10f661ec439e92c50f4e43cc393923718e63bd2970c22b1c8933de7598cf725c137ce7598df2a43743ac90d4fb79f6e422e7598a0e9b6b13dc6da908a9a733eec7af899f1362271c7938a13206234e46c68a1e9af31e6c6bc8f35213d4d569aa8d469b8704ac76e80d2a6af4d5c6e14e43a6ae095a94ad2951c853ebe5ae8fae9def4d5c77b4e0fa6ae383a6e2d35704ad39169ab8e0e9af30d443d74e5186ae1eba85bc727216d47be8f7879ea07f4a5481f8e509f734a547dc8e509f773eec6bc53d1a52a4f429cad295272949ee67c823d24f639128a6d3570f3a2e24759812b04ae33e411e8e45229a1e7c2c88e5b186a1e5c75c92fd1b8a38c467687270b11473e9ab91cf04ad37ce6f984f324494c0681290eb1712400a639cc73260140ee9ab822b04a948963cd92250f5d46be9ab91af0f6534a694a8d29142e410481d8e53270227247da8a15208640f470b91e11f6e3ee472890391ae235e44cf89b1138e3c9c50990312096390c8cc8a9d2736344c93c8d11228e414294aca6326af1ea49ab8795252a1ec29abc7a926ae3fd494a8c2b0f614d5e91287ae9feb1ebc7fa92950f624d5c82e90eb0ba24a643d38ed524ad4a66376862525313fd694a8ff50f614d5e3d793570f3a489409594010f361ecc8b4932ea6af1ebc82e92950f624d5c3d99401a52a1ec4912879b0aba177ca008f0120e21e7a92bc2d520ba43ac92b8dd6a0e308548384dd782560b546eb92950f621e6c2ae92051fe93b5691287aea40b0b5482e9205252a04ac76a879f180246843ce82152615300660087970f363a1c16a905d240a4a540958ed523ee13a48bd8dad1c263d2476f9033199e1ecc91d8fa11e71495e3d79257200530ae3cd855d1fea30ac3d38c010f2e0174362905d0f5e0b5494a872723ee04ac87591fb1fee3b549fa9003240e1d4c377902518261e7c6398dc926ae3e7a7fac12b1fea417470490eb25353fd63d28ff50aba1e6c82e90eb257d3fd674387a51fea0b4c8ba91e4a0bb4a5482e515fa52249e48af4c7398e631ba958c7a5154a4ac27cfc7b3212a375c8128f9e991332246438e44a11715848458d7498db31b46358e310b1143ce3d8878f20b9473e1fb8dd69d673acc1118e0e97130b543d751ef8f3a15846178dc8a117422c2c7527b8f3e158491c8fd124f5417682e879f042a47bc3d48b8920ba1e7c09587b1239e085412f823d0f6608e411d8cf921e61e7485d92d91d8e32a43d391c726d61ebc9128d6d0f3542ee82e879f0f62481c85d87a9042a3de48f75039a07240bc5db8a9ea0bb41746d8909b0f5d36c611191eea0bb41743d792250f361ec4095825719f236c42c4925322763c6485d91510f3a41946fd513b8f5e0b54095913b20ba1ebc912879b1b6216243d8812b04ae33e46e190a71c66418c3ac879d1ed647fc6fd4db1a0ba1ec43d7812b04ae33e416a85610ad215ac3ce8ef720c645443d98db11c5a4ce48a791dd0f5146be0958ef6a0bb1ebc82e91af0f3a15846fd94090b6e498c7338bb51c3a42ec991879b197a371a8d7ce8705aa417409687b1235e480472e92810f2e) (ReplayFast.packedGroup 1 0xe45042a383a722c79f1c8a48940958dc4a44b48948758edd02562e2276ecedd048608f43ce856119f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000100000000112000000000000100010002000000020101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000100000000112000000000000100010002000000020101200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000100000000112000000000000100010002000000020101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 65, 97, 112, 128, 181, 184, 188, 224, 248] 0x100000100000000112000000000000100010002000000020101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

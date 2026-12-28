import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb85692d0)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x110e1a268)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x128820)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x145683286)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xd1d9c336)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x128649490)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf95eb3d4)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x17a6ed2a4)) (leaf 0xc216410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1388c0)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf05d93b0)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x15b6af55c)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xdadae24a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13e8cc)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x106605262)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16a2644a885) (leaf 0x1f23d45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 20 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 12 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x11d80a)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13683c)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x15069928c)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd65a5246)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12d653278)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xffdf825e)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x188f0a612)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xcb58f240)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12263d272)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf4de23c2)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1696cb29a)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdf5b724c)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1408d0)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x1338b6)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x16e25c49817) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 19 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0xbb56f238)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x113e2026a)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe75c738c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14585a)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x12a64d498)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfc5f13e0)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1816fb2a8)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc7d8830e)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f637270)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12c828)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x1626bd296)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xdcdb2362)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x134e624c2)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10960b414)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x115195) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 50 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xc157b2f4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1378be)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xed5d3254)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1546a1540)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd8daa248)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x2b7)) (leaf 0x16a2944a885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xced96242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x125643274)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf75e73cc)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x13222443885) (leaf 0x1706d95b0)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12781e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13f6774ec)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10de14266)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1722844c819) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xba56d2d8)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1358ba)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe5dc4386)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd2d9e33a)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12964b494)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfadee3da)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x15a24446885) (leaf 0x17def42a6)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc5d84306)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11e635270)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf15db3b4)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x15eeb6294)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133e604be)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x108609264)) (leaf 0x1f23646b899)) (.fork (leaf 0x13a25442815) (leaf 0x1fe3ec5f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 70 [72, 66, 86] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 49 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xbf57723a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x117e2826c)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd7da8248)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13d84a)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1015fb260)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x158900)) (leaf 0x13225444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xccd92242)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13a8c4)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12d82a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14f86e)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xe05b924c)) (leaf 0x3703005c8b61682a04c038)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13be70280)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x10ce12266)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1422644a819) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 13 6 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xbc5712e0)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x114e2226a)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1298a2)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14d69328a)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd55a3246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12c651278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfddf425e)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x14224447889) (leaf 0x184f022aa)) (leaf 0xfa1b42e84d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc958b240)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc216424819) (leaf 0x139842)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf3de03be)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x165ec4298)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x12689c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13766727e)) (leaf 0x1f23a46c8b9))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x10a60d418)) (leaf 0x1f23846c859)) (.fork (leaf 0x1ae2644b887) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc257d23c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b62f26e)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x12b826)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1576a754c)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd9dac248)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x130e5a4b2)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x104e02262)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x2bf)) (leaf 0x1c236450899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xd0599244)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x126e4648a)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x19226444885) (leaf 0x151872)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14267d284)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x134838)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(start h 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb956b2d4)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x111e1c268)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xe55c3250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x146685286)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xd259d338)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x128e4a492)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfa5ed25c)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x153876)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc4581300)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11de34270)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf0dda3b2)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x14a8e4)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xdb5af35c)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13365f4bc)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x107607262)) (leaf 0x1c23646b899)) (.fork (leaf 0x16a2744a885) (leaf 0x1f23dc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 18 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 37 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xbe57523a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x116e2626c)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x124898)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12de54278)) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x130830)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1578fe)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x121812)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x104159) (leaf 0x12363f272)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf55e33c4)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x16c6d129c)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xdfdb824c)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e280)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x10c611266)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 7 (by decide))⟩,(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xbbd702de)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11462126a)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe7dc838e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14c69128a)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xd4da2246)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13c8c8)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12f82e)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15587a)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x120810)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11fe38270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xf35df258)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x14621441803) (leaf 0x14c8e8)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13f8ce)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x109e0c416)) (leaf 0x1c236464859)) (.fork (leaf 0x16e2644b893) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11e88c)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11a62d26e)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee5d5254)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x156ea6290)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd95ab248)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1306594b0)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x131832)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x2bb)) (leaf 0x1722d44c895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x122814)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x126645274)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf7de83ce)) (leaf 0x1131c7)) (.fork (.fork (leaf 0x13224444885) (leaf 0x1736df2a0)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe1dbc24e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1428d4)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10e615266)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x17226444819) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 20 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨⟨(up h 68 [66, 72, 76] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11c888)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11361f26a)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x123896)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x129e4c496)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xfbdf025c)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x154878)) (leaf 0xfe1dc1f837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc6d8630a)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11ee36270)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x14b8e6)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1346614c0)) (leaf 0x1f23dc748b9))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x108e0a412)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1c2374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc057923a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x118e2a26c)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xecdd2254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x153ea053e)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xd85a9248)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12f65727a)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1025fd260)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x2b3)) (leaf 0x13a25446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xcdd94242)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x124e42274)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf6de625a)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x16fed829e)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xe0dba24c)) (leaf 0x1141b9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13e6754e8)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x10d613266)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1722844c889) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 4 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(start h 1 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xbd5732e4)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11562326a)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe95cb252)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1468dc)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xd5da4246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12ce52278)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfedf625e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x1568fc)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xca58d240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12163b272)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf45e13c0)) (leaf 0x1aa31442845)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14d8ea)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdedb624c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13866927e)) (leaf 0x1f23a45c879))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x10ae0e41a)) (leaf 0x1f236464899)) (.fork (leaf 0x16e2644b817) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xc357f2fc)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11c63126e)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xefdd8256)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x157ea854e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12581a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13165b4b4)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x105603404)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x16a2744c895) (leaf 0x1e23b4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd159b244)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b8c6)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf8dea3d2)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x110189) (leaf 0x1776e72a2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xe3dc024e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x143856)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10fe18268)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a26c4981b) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(bitC h 3 1 1 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb8d6a2d2)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11161b268)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x145e84286)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd259d244)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x128e4a276)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12e82c)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x17aeee2a4)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc458123c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11d633270)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf0dda256)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x14a864)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xdb5af24a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13365f27c)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x106e06262)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1aa2644a885) (leaf 0x1822fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 5 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 37 4 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x11d88a)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11662526c)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xd65a5348)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12d6534a4)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1005f925e)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x15787e)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xcbd90240)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x122e3e272)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf55e3258)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14e86c)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13a66d280)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10be10266)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16e25c43817) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 35 6 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0xbbd70238)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x113e2043e)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe7dc8250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x104a07) (leaf 0x1458da)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd45a1340)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13c848)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xfcdf225c)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x181efc2a8)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc8589310)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11f63746c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x12c8a8)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14c868)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdd5b324a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13f84e)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x109e0c264)) (leaf 0x1c236464899)) (.fork (leaf 0x13225c49887) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 28 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11e80c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x119e2c26e)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xeddd4254)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x148860)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd8daa352)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13065927a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x103e00260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x13225449885) (leaf 0x2b9)) (leaf 0x1da3345688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xcf597242)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x125e44274)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf7de825a)) (leaf 0x38c3986b0ce19031c61086)) (.fork (.fork (leaf 0x19222443885) (leaf 0x150870)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12789e)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x142854)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x10de14426)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b22844c819) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 30 2 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 17 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(start h 4 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 20 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11c808)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112e1e26a)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a288)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x123816)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x129e4c276)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfb5ef25c)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x17e6f52a6)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc6585308)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11e635468)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf1ddc256)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14b866)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xdc5b124a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13466127c)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x108e0a264)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1c2364688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 31 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xbfd7823a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11862926c)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xec5d1254)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x153ea028e)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd7da834e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13d8ca)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x101dfc260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x18ff182b0)) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xcd593242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x124641274)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12d8aa)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14f8ee)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe05b9370)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13be704de)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10ce12422)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1722644a819) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 4 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xbcd722e2)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114e22442)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xe8dca252)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x14685c)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xd55a3344)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12c6514a0)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfe5f525e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x1857032aa)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc9d8c240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x120e3a272)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf45e1258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14d86a)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xde5b524c)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x137e6827e)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x10ae0e264)) (leaf 0x1c23644c859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xc2d7e23c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11be3026e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12b8a6)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x157ea8290)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd9dac356)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13165b27a)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x105603262)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x63e)) (leaf 0x1c23745089d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd0d9a244)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13b846)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf8dea25a)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x3103205409812022443008) (leaf 0x176ee62a2)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xe35bf24e)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x142e7e284)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10f617268)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1762744d893) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(finish h)⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 41 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb9d6c2d6)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13583a)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x144858)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd2d9e244)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12964b276)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfadee25c)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1538f6)) (leaf 0x17626c1d81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xc4d82302)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11de34466)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf15db256)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x15e6b5294)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x133e6027c)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x1328b4)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2744a885) (leaf 0x1fe3dc5f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xbed7623a)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xa213424811) (leaf 0x11762726c)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12a824)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xd75a7248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12de544a6)) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1308b0)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x18c7112ae)) (leaf 0x1021fc3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x121892)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13a844)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf5de4258)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x16ced229c)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xdfdb836e)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f280)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x10c611420)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1422644b819) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 13 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xbc571238)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x114621440)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x129822)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce9228a)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xd4da2342)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12be50278)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12f8ae)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1558fa)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x120890)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11fe3846e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xf3de0258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x1656c3298)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12681c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x136e6627e)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10a60d264)) (leaf 0x1f23846c899)) (.fork (leaf 0x16e27c4c897) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 35 3 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xc1d7c23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11ae2e26e)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xeedd63aa)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1576a7290)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd95ab354)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xd219424829) (leaf 0x130e5a27a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x1318b2)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x2bd)) (leaf 0x1822e450899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x122894)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x126e46274)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf85e925a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x19224444885) (leaf 0x173ee02a0)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xe25bd24e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x141e7c284)) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0xd216424845) (leaf 0x10e615428)) (leaf 0x1c23746689d)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 17 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(start h 6 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 72, 100] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 41 5 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 52] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xbad6e238)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11361f43c)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x149e8c288)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd3da0246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xc217428821) (leaf 0x12a64d276)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xfc5f125c)) (leaf 0x1c234464891)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1548f8)) (leaf 0x1021fc2083f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc758730c)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11ee3646a)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xf25dd3b8)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x161ebc296)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x134e6227c)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10960b264)) (leaf 0x1c23646a899)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x1c237c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 31 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 50 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13783e)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xecdd23a2)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1546a128e)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd85a9350)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x102dfe260)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x2b5)) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xce595242)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x124e42482)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf75e725a)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1706d929e)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xe0dba372)) (leaf 0x1161b9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13ee764ea)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x10d613424)) (leaf 0x1c23746d89d)) (.fork (leaf 0x14226444819) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 11 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xbdd742e6)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x115623444)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14fe9828c)) (leaf 0x1fe3bc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xd5da4346)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12ce524a2)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xff5f725e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x188f0a2ac)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xcad8e240)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x121e3c272)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf4de2258)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x168eca29a)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xdedb636a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x140850)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x133836)) (leaf 0x1f236464859)) (.fork (leaf 0x16e25c49887) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 7 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 19 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xc3d8023c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x138840)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf05d9256)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x15aeae55a)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13e84c)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x105e04262)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1aa2744c895) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd1d9c244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x128649276)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf95eb25a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x113189) (leaf 0x152874)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xe45c124e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1438d6)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x110619268)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1762744d88b) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2132682cd1f1a0a20ea68fc833106a346668c83970e59346602383930e55344e68b8d131249345e48b8ce31231344e6898d111a1a244c4808d1d1a2e22d444e889f111621fc04888749a2f343c6898d051a122f1c6868d031226347448a88fd1a3623a44678d171076213468c885d10da220268ec90312021e0c4524d1b9206240446b878911b134666828d09178e340c4818901119e234445e88bf1162226c68b883b109a2174436887d10ea21dc063840b0e59345e45f88bd120624044198835019210343964d139a1e344c47f4d0f91e2336c4794d139a26343468888ed11de235c46c8d0f10fe227c5e088cf1a2b22f43c288be97832f0445a4d0f91b2235c43a877d10ed34466868d11110934366868d0310dd34366868bc710bd34366848d0d109d344e6828d129a133414684883c9a0b341466b88289a0b341466a8d0110262054405880d0ffa1fa43f1875d0fc9344e6898d091a1a34446818bc711aa2f0445a88d3117e22f441e884f10be21bc442889f10fe220443a887710da2174426883b106620d406584110e592f066888d0519ae34246868bc71a06341c5e08d0b1106204c44e8829116e20f444c884f10fe217c4374d119a22340c4384d119a222f1c4304d119a1a34444284d0d9a1234344204d099a12335c4154d099a0a342440c4d0599aa34143ff4cd58fee33543fc4d0b9a162292689cd131a062f1c6888d0d19ae342445c88bb114a341c44e8bc1110621c44308851108220ac40b8d0b90161d9c4064bc1914a21d43bd88769a0f2294445877f1119344e6898d0d1a22340c5e38cd71a0a2284451888b111a341c415884110a221844388883110a21d4437885f109e20f44148bc10ffe204c049880a97831fdc5e087f89a0f34246828817103220343ff8c390ff1344e6898d03178e34446868cd71a1234146808887111221d4438886110a220fc42088331056205c40c880b100200543f187e89a1b335c686882c99af208466b88229a27340c68988729a07219467088669a272f1c6898862978f215466c88569a27344468988529a2334446868843108a20cc4168821178e208a689cd131a22211a689cd131a0620c2689cd131a0e207a689cd131a162022689cd131a1e1fd2689cbb9176e1f82688cd031a1a20ba681cd071a062072683cd0b1a0e201a685cd0f1a161fca687cbb7176a1f7a686cd031a12206a681cd071a062012683cd0b1a0e1fc2685cbb517661f72684cd031a0a200a681cd071a061fba683cbb317621f6a682cd031a021fb2681cbb1175e1f62680cbaf175a1f5a67eccfd16f933fe5bd8cfd8e7e2de2678ccf114c933ee6788a6299f333c45304cf799e2297a67accf114b933ce52d8cf18e6e2962677c0090f4a002a676c0090f46002a675c0090f42002a674c0050f3e001a673c0050f3a001a672c0050f36001a671c0090f16002a670c0050ef2001a66fc0010eea000a66ec0010ee6000a66dc0010ee2000a66cc0010ede000a66bc0010ed6000a66ac0010ec6000a669c7410e721d4a668c73f0e6e1d42667c7390e821d3a666c7370e7e1d32665c66f00153326336800a998f19ac0054cc58cd2002a661c6590015330632b800a997f19540054cbd8ca6002a65dc651001532e6327800a996f19340054cb58c96002a659c649001532c6323800a995f002c3228008995b002c32180089957002c32080089953002c31f8008994f002c31e8008994b002c31d8008994717b40034ca18bd6001a64fc5e9000d32762f38006993717940034c998bc6001a64bc5e1000d32562df8006992716f40034c918b76001a647c5b9000d32362db8006991716d40034c898b66001a643c5af000d32162d68006990716ac0034c818b52001a63fc5a7000d31f62d2800698f7168c0034c79800e16840024c77800e167c0024c75800e16740024c73800e166c0024c71800e16640024c6f800e165c0024c6d8b0a000a635c583000531a62c0800298cf123c0014c6588ba002a631c45b0015318622c800a98bf115c0054c5d88aa002a62dc453001531661d6800698af0eac0034c558752001a629c3a7000d31461d28006989f0e8c0034c4d8742001a625c39f000d31261ce8006988f0e640014c458706000a621c381000531061b78002987f0db40014c3d86d6000a61dc369000530e61b38002986f0d940014c35858e0022619c2c5001130c61618008985f0b040044c2d857e0022615c2bd001130a61568008984f0aac0044c2585520022611c2a7001130861528008983f0a8c0044c1d8542002260dc29f00113066004829b0015305e00482990015305600482970015304e1378004982309b40024c0f84d60012606c2690009302e13380049813091c0024c07848a0012602c2430009300e1208004980308fc0024bff847a00125fec23b00092fee11b800497f308d40024bf7800a08cc0034bf5800a08c40034bf3800a08bc0034bf1800a08b40034bef800a08ac0034bed844200025f5c13300012fa6098800097cf03cc0044be581e200225f1c0ef00112f86076800897bf03ac0044bdd81d200225edc0d900012f6602b800497af01540024bd580a600125e9c05100092f460278004979f01340024bcd809600125e5c04900092f2601d8000978f00e40004bc5806e00025e1c03500012f060128000977f008c0004bbd8042) (q (ReplayFast.packedGroup 6 0x2a2771c35b0e553b860d181a1034a1d1c3988edf8d5e3b5a76ec7471cf63b5a6e3c6671b8e1d0a76dccd71a3d3b663a1825b05f53b5e39387469dab299c2ad8a689da729ec53e81eb03e61d22768c5510e553b3e09d81689d9b1cb47578ccd00be034a765c733028a02d40ce4ec987aa0f6c6674ec7808a01cc72b4ec58e521d1a761c6ad1b893b063a387230f8e1ca275fc1a3034a3a8e39187469d4f3a9c7514ebd8e1a1d1275dc58d0c5d3ae639e82190ebe087a75bc5130a2e1ccc75ac13b0e613ace24c8495039d37567508dd51cdb39b404380aa9d6301740b24eaf816a02e46664ead8e86175c6d586e49d5704440838cd09d0b0c643a24e6d9cda02a43bb8e849d5304ec0b34ea7836214543994ea5835a06cc39a8ea38a321cc2750c07b00b602c274fc7430d5a1ba274ec0c31bd23332644c633191218ba74dc10b021e1d2274cc72b06c61eac1ae4e7b9cf61b043984e978f7a1a5a74ace4d0d2e196c749c67119a53a462c585951853085439e4be38e56006c6ef8be318523342747c4e11d1b096c3a14e8b88661cb2744c743010e01ec666825705f53a1e02d8e8580da3332741ce8106221d1a740c6ed0dea1d1418787329cff085c39e4e7d8dce1d0a73dcdab05d21d0a73cc0d50e5939de39e8e750b1a1cec0ec82151816086a73ac59104521cea739c7430bbe3962738c6e10e8539be7268e311b2939b60558759015d39ae0c287309cd30be43a14e6783321cca732c3150e89398e142827904fe18bc2c5873c9cc312542a74e5f83b2085272ec5cb0b82333a72dc72d085e1eb42164e598e8619943704e5781a21cb272ac731093614942674e53868619d43a24e5184521a5a727c1f90e75393633f867b19a5392e31786310be618146674e4983061cc2723c3f907fe1d2a722c38707161d2a721c31b0e89390639a8e3f892a151271ec449088a073271dc72b071e15441ad4e398e8a0cec1828e37863a1e6418d4e35867638ce0d181cc9c631a0433e8cd29c5f199c716c1230e5d38263a282731c1138ae2ef8e2984c21cea713c1810e6137666ec872e9a5b34b43a14e238e561d7c7114e25863e1d12711c0190e55386670c8b009c2f385c5a74e219c322c0a70fce191609387670b8b509c371cb42f784010859386657e8ce715fd385e5a58ced169938563a2830d063536f623f8dbc9c171cc40d38e0a9c27069c39881a7034606b4399849b0999372e6e58b149c23372c58b4e0f9b962c62706cb25050e2c9a705c2df0301382618183189c0f1d14138833906060c7a702c72d1bf6333c1fd842a9c07112422080b09c030cec69787469bff33ac14e4dfd8a0a1cca6fdc3b70796333a6fcc1890e6137de2ff85fd0e8a0a0439e4df599ca08e26f9c48d198e36f26f8c5950b1a37be100873a9bdb0bbc0aa4deb824a1cba6f4c403018a1cca6f3c735087e15126f2c6991bc70c543a24de18e6a11142a24ddf83fe1cea6eec1fd0e75376e12a824d1999376633381249baf36243708cb90cc2334a6eac251049233326e9c7350a2e15326e8c31b0e89373e34c8dcd862e1d126a1c7330e62129c6a14dcb962233a45894dc98e6a03940e44dc785761cba6e2c6e50e85331634b8cbd198a334a6e1c607199d370639780f7020e34ca6dfc7250e8d36f623b8cd29b77175c3724bfb8e8a2fec18a4c9f8e8e1c8464f8726984b30946684db980620482648cc91199d36de3008cce9b6b1cc424e846d099d36ce27084d70e6a06843984db1834206c469e4daf88f2120c6694dad8c0217bc31a4dab8d721ac439882eb0e8d36a6182831a9b4f162439e4da580ca05826d1c2810bf20c526d0c27904ee1cb41ca873c9b3f119c2308cd29b3b00ac03580a89b371114396804500c603426ccc3070dea1d1a6cbc5d90bae174405480310e75365619887469b2733b46684d91865e1d1a6c7c7310222061a6c6c73501c215126c5c5450e69362637287429b0f2eac5dd4cdf99be2b726c2ccdf15b5360e66f8ad89b03337c56b4bc19782268a6bfcbc1134135f65e0899e9af72f044ce4d799782266a6bbcbc11331344e68989369a2f345c4914d759a2e24826b9cd17123d35c668b891c9adf345c48d4d0f9a1e23f26b6cd0f11f535ae68788f89ad3343c47b4d679a1e23d2688cd1111d5359668888e89a1b34344664d639a1a232a684cd09112d358668488949a4b349443d4d5f9a4a21e2681cd0310d535766818868978f2f1c42d4d5b978e2162682cd051095347e68f88389ab3347c41b4cd799ae209a6abccd71049335666a87fc9aab33543fd4d019a021faa6a9cd010fd135465d687d49a9f1d0437b4d4d8e821b0a6a5c7410d4935263a086a29a8f1ce42b94d458e72157a6a1c73f02a1350639b80109a7f18bc3188c830f9e333a69ec54d0e6934ee00f872a9a73061c3984d378342061a69ac58d0d2d34ce094872e9a631d0c27186990dc134be3a184dd1a5b1abc3714d2b810e019412780ae9a531cec2c585950e7a07640fc4d2780ca059266fcad319be2b525e0c99519ba265a688cd0d11a234445e04d218112022c3988ccd07ca33946674d0d9a1234346904d119a1a344444f4d099a4a342443e4d0d9a1234344404d2590ea21dc691c0690e5a0f24037872a9a43226c45888b31a0e2252684cd091a0621b2684cd09178e2172684cd051a12) (ReplayFast.packedGroup 6 0x355267eccfd1ec533fe67f8eee99fb33f47b24cff99fe3e3a7b8cf711ed93c5678a8f109ee33dc47b74f159e2a3c4a7b8cf711c393c5678a8e169ee32d047b84f15967e3c527bbcf771ee53de67bc8f749e2f3c5c78c4f779eee383a7bccf791c213c5e78b8dca9eef3ddc5874f799ef22c3278bcf1716153dde7bb8e1e9ef33de47104f179e2e38627bbcaf11eed3de65778f789e2f2bb478b4cf3948633ca7bfcf7f1ed13e067c08f7a9f073e0c7be4f979f2e3e4a7cccf991e353e467c88a0b1f293e6e4f18f9a97832f047b54d7f9afe3e2a6becd7d1f1935ee6bd8fa09af335e47d14f1d9e3a26146bb4d6f920a35ba6b3c8db1acd34166828d249ab7356c6af4d059a0a340a6adcd5b1ab934166828bc69ab7356c4248d59101e355a6aacd551aa21f9a741ce831e1d40962ea873a9a77095c3988fad049e333409f82f31cd53cf679e872c9c9736b47254dd79bae1d0a7a8c3bd1ea13cd60d18f349c030d0c7004dbb9b761d0a694c58d1a5139ee69183ce9b3711446cd4e819d0239ea71ace350e69388e7118d3aa04733bc1645021833a1cca80fc1970e6540761958746a037142439950198a961cd266eccdd0921405e2a48734a02b151c39a4cdb99b610da809c4ff0e6540462808732a01f140c399500d84361cf2805c1fb0e75402617b8742a00f1c843a35005885e1cb2801c01b0e554006093872e9fff04843974ffd8dc61d0a7fdc6e90e853fe628387329fef13243984ff589a21cc27f9c4cf0e613fc626587309fdf10ac3964fed99c6117a7f5cce1075d348603e8d209fd30cb43a34fe786661d1a7f2c57f0e753f8e1ae872a9a9b36ac6a64fe183961cd27efc1d10e693f760e787349fb70bf43a14fd98dc21d0a7ebc1c90e693f560e687349fa70c743a24fd1885a1cb27e7c4290e593f36218872c9f970d8c3954fc986c21caa7e3c0d30e593f1610c873c9f87339411c4fc1843e1cf27dfc21d0e793ef600e872a9f77005c3954cd999b20e6a7dcc57d0e753ede2bc873a9f6b15dc39d4ef599963bd27d9c141094e1cc27d8c06b005a02a27d7c33b06861d1c3a186ab0dc536667418d990e653eb603d808719993eae67285b09f531a0c342874a9f4f1d0c19e8fa585be3d3277accc11e6536ae6d58ef498f710a47458c7b193a3cfa66accd510213c7678e89a89f473c744d54fa19e3a26b27cfc9f913f93e764fc89fe9f3727e44fd4f99944228927cbca21144d3e565108a229e373c6c51a4f939e3628da7c8cf1b14653c5e78b8af69e333c6458f4f159e2a2d1a789cf1316ad3c467888b5e9f1f2dfc5c04eef9dde2e22786cf0d17313e3678e89ae9f173c744d84f8993f228027c3c9f914053e164fc8a049f0728845144f81944228aa7bfca2114593df678d8a389ef73c6c51d4f799e2e2be27bbcf1715f53dd678c8b209ee73c645914f719e2a2d227b7cf1316b13db67888b609ed73c744d94f699e3628f27b3cf0d1735345e68b89349ecb2dfc5c14f639dde2e2a689cd13129d3d86242847b19a53d7e07a80fd19a136ae1708dab0e853d763a185d709ba1b927adc2d105a633427acc34f06961d2a7abceaf03313d5639780b102e204a27a9c72d04ea02e40694f519a460f14054802b0e553d3e03a81649e9b0bec3a14f4b80c602a27a4c2f70e853d1e3578e7c9e8b1abc3a34f219a320e34790872a9e8701c46664d379a6e1cc27a0c2e305fd3cfe62b8cce9e7b18cc79ccf3908513cee30087469e7310b46508dfa9e6f06840e74f35834206943a387310d5e1c92799cc5f19a53cc61858cd09e5f332c6694f2d8e8e0c143994e7b9cf60c9c3944c53989e314c6fe4f2b81ba01940544f2982c22f7c0b24f278b161cf40228f209e4b017c6664f2397a23332790c58b1d22076439e4f1f87f610046674d658a461cc2688c35f0e55354e0d485310e6134063a182b905ed347610182090e91343e39580170eaa006a66bc14902d5347e22284490391346e05e8ccc9a17342c4564d139a26345e68b8d1b1a1234946818bc71a0a347c66b8cd51022202c687890f1202358404c888a9a37346c6868d0f121e34744564d1b9a1e24446b6890f1a362392685cd0b1a0e35844574d0b9a1633544088cd71a3e34145e38d031a4a341c4484cd599aa34046a887d30fa2354c3f187570fc9343e6878d111ac622fc45e8d6511ae1e1446c4f1d934e12644d24f1b9e361ccc78e8735146206945174f1b9e361d1c518852b145d3c765188ea7145d3c6e5188ea5145d3c5e5798ce515e93c6678c873d1e2e1d142fa8b1c9e2f3c5c3968b1b050a2c7278ccf170e5a2c741418b1a9e2f2c746fb8b1a9e2b2d0c6758b449e272d546e38b529e232d6c6778b5c9e1b3c343998f110e8a2e5c6cc8b949e232e545cb8f0d1e1f1bbc3994f0d972e3a0c5ca4eef970a2e1c7778ef59cf61d1a777ceef1dea1d0a785c13b02c93c263a38ed71d6e0592649c6e3192615ea783c3b3199d3c166d586af1b213c0e533855314d13c0653d8a7d0ade159c3a54eff80560482766c07f01061d225fac6af1b892fde5fb8bf517e23b3277eceab1c593bee26687309df31c2418a4ef799d2333a77acb8505c22e1a779cba5174d3bc616f82fc9ddf2e146d58b869ddb066c3994ee580ca3b92775c109022a334276fcedf0e8d3ba644583dd11193b9e12c8ee58062))) (q (ReplayFast.packedGroup 6 0x82c1088ddb1f86333286dc72d199e3c7c1da8e8a9ce702bc86b8e730e7543662e88ebaa1af02bc3b280b0a1ab021c12680aea1a71d0c2e18ffd191e18d2868cf1f0e66333c09d83fd1ccd433e20283fd199d43366bd89bea1973f7c3c78fd6a193357c81550c794ce076c53450c59942333a861cf6b166e2b9469250c18e5a3abc7e350bf8a263adc39981b11a7142f675590bba0da38b26ffc1d71bfd42e60ea8fc2a16f175c73150939b6e424a85ac72d071a0eec7e750b38b0e18ba858cdf71f9d42be6db863497fb377c5fe8e4ea15b25ac7b089689dfb1d6c0808efca1573aa439850a99796302466650a7806638b2852c0a302c1428e4058033101942865b58e3116d1427e6e386651ffe00c439d509d9276044c49c4db78c0a36da84dc08f011a333284cc09d1cd5425e45f80bb1179425653e81f114f5424e31a87cd0c61397e72f873ca123118c2348e4c9923313c648508f8cea0b3c6f1508d82223d7a845ceab1c4d42263958d110f5e3f2a843c6af1df542167e3819302c9420632f9080a10704f40b450818cc6334a5ebc72d00be3f1c5eb8164a0ff04f40b3507d9be61cca783c3c31e0d41ee7968d3ca0cf419c3a15063964a418c59350799d561cc283bccd3094211dc7fc50759ce232e46e2507199a6393483850738e86177472c50718d563b5a831c61120c541be6048df8a0db0adc1598cd0a0d72dac3438b6898c331841a78c6506963d647d48cdca0d307747e150678d56197c7fe50658ad615943a550638c1e333a830c3d3199d41765468a891e1e417282fc65b0d561baa82ecaa1153a2adc5598f8b20b73dac5738ae52052349459b8fa29e5b143428b8f2ca0b30c0418590578e8e144c39950558a36143c7965053805e1caa828c2e71e9930fe39d83731f7230fc688504f8c62323c69f504d84be17643a1504b952e2ac2824ca97155933ce5368a7e9ab7356c5424cf794da2a127c8cf9119ed372e6e58cf29f373e446794f9d93963e727b9cf731f35411e4e58f9a9e3b3c744dd504592ae25ba7b6c95712e935c66b8893e9edf24b449f4e1d9ae225126b7c92d12893d967b28d6e9acf359c6b74f1b9e36356e6ad8f699ed2372e6e58f759eea3dce7b98e179c2e3874789cf131ede3c466b88f109e7b322479e4d719ae23db47b2cd0b1ec93cde79b87349a0b19d43a24cd599aa3412816ccd52059342666a8d08a05f33548174f1b99aa3c6a6adccd51ab53da666a8f689b9733546e54f7599aa3dd27b9ccd51ee5385e66a8e169c3b335470e4f1399aa3c4a7b7ccd51edd3c4666a8f109ae333546b84f6d99aa3db27b2ccd51ec93b6e66a8eda9ddf33547774d0b99aa342a818ccd52061358666a8d60a08714dc36250418c260f4281fc6890ae940f63448562a0771a241bf50398df61be281bc6fb0d4d40d637d8560a0670b640094d0d8626054a684cd091a1940be68488c6a06334248184d619ac240ba816cd6120593b6e76d88c29ddf3bbc4614d059a0a230a818cedb119140be77788c8a05b34144644d0b9a0a342a7b3cf67174140ae7b38b9e99fb2dc467e4d5f96de33f27b8cf7116cd3e8e7d18b669eef3ddc6af4fa19f42357a814cf77165d409e7d08b2e99bf2af466f4f8d957a3e32787cabb1f1935465488aa49aaf2a3c5524d5995222a9a678ccf114f13dfe6788a769f273e4c53b4f859f0a3dfa70ccf851c3138467088e18978f27144ed4f8f938a27725e0c97f178135b64c08bc09a27344c4b34d639ac635b2686cd0d1f1d3b6e76d88a89a0b34144544eef9a0a3bba6aecba3174d35563f18d549a071f946aa4f638fc63d8a6bbc7e51ec53c5678a8b649ef33de46bb4d5f9ef22cc2692cf7916553c5e78b8b289aef3c5c5964d059a0a2242684cd051a113b6e6828eda9ecf2e4c7b34f0d97223c3267ecb7719f933fe5ba8cfe9ee32cf47b84fa396763dc27bbcaeb1eed3e865748f7699bf2b4466f4f8d959e337a6c2cacd1b093e2e5658d849b072b246c14f6b958e360a6c0cac51b013e565618d809e373c6c5404d5b9ab629ba78dcd5b14d533c652b8cf09f2729546784cfb94a633ea7beca5119f533e65278cf89ef7293467c4cf7949633da67aca4919ed3da67b48cf499e7291467a4d5b9ab633ca7b4cd5b148d3dfe50f8f7e9c3328747bf4f8194363e02710ca191f013e0e50b8f829c3f28547c14f9794263e5a7ccca111f2d372e6e58f989f2328347cc4d5b9ab63e426e5cd5b141d3e164fb8f849c2327d47c24f8793e63e1a707c9f11f0d3e264f78f889e3327b47c44f9d93d63e727cfc9e91f393dd67ba8f9e9f3727947cf4d5b9ab63e6a7bac9e71ab7356c4e44f73939a356e6ad89b89c2f356c4de4bc193262f026bfc9911afd35e64c78d7e9afb26346be4d7b931635ea70ece1d1af13c764c38d789ab7356c78e4e1d9312356e6ad896c9e2725c46adcd5b12a93dbe4ac8d5b9ab624f2788c9411ab7356c4954d719ab624ba6bac90d1ae935ce4858d729edb3db46b84d6f920e35c26adcd5b1add3db66ad89089adb239c6b64f8f91ca35b26b5c8e31ad535a64708d6a9ecb3d946b44d6791ba35a26adcd5b1acd3d9646f8d5b9ab62302685cd5b118934266848d0a9ac335846854d5b9ab6229a777c8ab1ab7356c4474edb9ab6224a66accd51db5361e5d48d869aab1f446aa4f638fa6) (q (ReplayFast.packedGroup 6 0x110486c8f270c5d471633a87450cee1cf413f83f50e8a19e48e28d991b99471639587330ce619c43de87430bae1d1c8b686050c1618043048f0720e211dc8e1846321f634641c48c5718c236dc6888c850aba3a448e051c38d161b3476b51c19ff61c5c74b50fb8e563f2c87d8c60a0e341c43a350fb8896164c66c4d538cfe3b5a8dcc8bf080e22f262bd00f18ae3fe262ccc5518b237f28dfd1bf237219dc39e827f211d46fe8dc91bf0e5e354c032833b037e0d0c3a387431b2e19d433b873d04fe3ebc87d87310a2e46ca87dc6770e7a09fc33986710e8601946cb87470cf237346cc90fb02c205ac75b813b20ed43ee6cc8cd3092a1d0c03280ff01f61cac87d8f0b061a47048e18d19071a395a8e1c48d1ec2319476591150e76396425e8e98a38306546f990bb9a32035a87dc7470e66144c6f9914721f53ebe1a187430cb63eba86ad0d50e6546e633a8744a1ab36f47fc51bfa37e435433c86752371420e07a9082a1ab46fc6a985410e5e01941a183450e86138426d867921b2365c398873b1cc6435c0188ee521aa01ec12a8ccd0cea05946e6813d02e20c2485d51bf8cea1d12611cc231a7146e633b91b8a37b33843008e5ca37705042578164a373378c8b5c27f0e79441675291049aa73f5c6a98743068645aa6a9c72f1fbe3f5c3c787471aa6019489283430cf2365c33a86770e7a09fc8dc81a10e6246cc26b8e2d82ca06346e651b9a24a19dc39e827f0ce619c43de86750e5e01947eb86791fbe1e3c3a38d530e6646e46e3865b235e3bfc6de8cd30e621cac23184a51be6406c8a3cd19228146e6399873d04fe01941a28d970f1e1d1c6a991b90e5600ac02280fb22823eec87d81d90e7616348a38d34a37346dc39e827f00ca1e3c3a38d53071a424469a873b21ae00c4772825523721cc47d6817b1a6638b407a906d061237328dccedf1b3237328dbc73d04fe01943c78747227e395c68c80450e56424469a873b21ae3b945e78ddb18263732848c67f212237ca793cf270e7546d60ed873aa3671d1433c87430e8e34b43458edf236336646e651af9b8e199439d90d7006205ec71651ad8b1a34d48d5c7170c6d46a612e8d00a2c30ad48b051a7893a45ba8d2c6330f9618d2624cfcf18923f428d1c72d071a396c7e78ca1220146867e78fd11892328472e519f8e5a0e341e28fcea05318cc3468ec0a3032a345508f8d222e2ccc5449181153a2aac5548ab9041a3e2c6688ae7212a40a28cec079199946065999180a33731842968f58a33329f43c98a7aa32f299c0f48a68a32b3c7c7f751938e6a0cf48c8c1a71fa9463e0d08fd4a18726d47d989b6a0532a0c8148a991f462ad48615173a05e22fc45e840522e546363c3819ea31722fc20188bca19b3e644b990cd1f3d46264da8141136d433686689cea30f18247625185964a2c9c8bfc28b051233328afd11722be2ccc5468aa11f1a460c87a8aab22fe2aa28c1cb3322be460688b905ca2ff0834668517d911602244465173914a40b48b9888aa2f700a404280aaa2f32aac3cb8aa8a2ef182c21c8632a2eb36dc3195173914a40b4817888d117a37a46905171876a0f1c8b2516f8e8e334c72686bd1dad45b6751868d0c6d45ae33a8744a2d33d8c1a98d54a2cf03ec0b04ddd94ce155c534500ba0161e446ee51659b6e397431b516395562aa410782050e9145861588cd0a27300c489c515f95c2165456f515da2ba3a8a83bd0770e65457665e8dbea2b7185c762515985ce39aa8abccbd1ca9455672686bb1d89454e53e81ef14f545467d8873aa29f3e645728cf51ed629c455a8a83153134861f08d20a29b3d8c1aa8d54a29705047fc5149884e395a8a3c7130c6d45166c98f60a287103c89f4c1b983630bc66851419cae1e1406b513f9cf21db47e3512d939e44b289ecccd028a059266dc60b19b544ee12e873aa2730974054513782da02c289acaab041a2aa2899cfad015d44c644583e1111944be0eb8cd0a25b3e7c7cc5123880a448a895ce4f183e3342894cc551d31449e4e089d2a23b1cac30291011d320d4488e8db6a0b733dc54f8ab91f1633cc54d8ab520b531366248c4d2025439688083c721c9449633a8744a2473a741fe912199ce333a61ccc3906f5447e73887c51ff53bfe07d8efea23b15547d5511b8062376c0545119807e010c3a45117964a183459351159bb63b927dfcf610e6604ec7764c2b98563efa889c08b199944368868fd0a2231cb4691806b1f9e443e1c6872aa21b121c808510b9ec21232884ce9d1ccd441e3558ffaa20b354c3a34ef787ca3bdc66650f188e243c2879d02f1ad235cc49890f2a2072aac1058aa89a9b095485c50438a6a410c6a65101876a0f1c66750ff8e663c7c87f8ccea1d31cf468e90e90f2239fa87fc4ab203543f61a88e98a1f71d1c6fe900f18c641c2876c74707f643b478f50f9a1da333a87bc93b1dd624e287aca89153a2ae47c58ae720523e8c59b8d2515ca3dac5598ab515562aa454c820b1506333453e81f514f532466508c90a1e7250c6b7893b1ace13144468cd4a1e311b466950ef876e0f2c8728dfaa1db36dc3568dbea1d71d0c2e38e9ea1d31cf47e28c2903aa3472873c5c30b9a3c7a872c5c3215d438e0a0813b1bf943867d485271dad3476041807f1a3a3eb286fcb6b1eb62da286ecaab1552) (ReplayFast.packedGroup 6 0x19471651c3a20a46fc33a8745050a19e48e18d991b9946c63a191b70e5e1a2c8df91050cea1d1419d81bb050a19e403291af0e623b7c6cc8dcca36f46fc3de86730e86441433a874506763a443a391b70bae34bc39881a10e6636f433c8285236219c466986770e7a43fc0328e2d850a45248a5ce571be60114231872aa36f19cc33891bf0f7a1d0c88286750e8a0cec7488cd3050a19e4032872f1b2e46dc8d98dcd0e6236648a551b78cea1d143a180650e5e19e48df8285220a0cec8d891b71b6638b28dbc6730ce246fc3de91050cea1d1419d8e9119a619dc33c87331b7a46dc87fc5ef0be643fa8d8c7470e861d1430286ad236236fa748c747195a19fc3558e952397185c80351499a3245228e4c6af1b11400680087691a6545b638b8630989b1ab47fe50e98d5e3d728dfd1bf0cf219d433b8f070e7942ee3ca8fdaa2e304fc8b85119a232304c85d503d9b8e1a2c76e8fdaa137222c84d888c98631d146cc8fd298c3092c6664c1194ce07845344f579eae1cca7dfcdf31f7e12325e1ce5717863f1a87dc25d20113c1e3a2827f1bc5452e656910503421ccc83b8477229605928b8c07b1cd5443e09687329cbf346472b8e5f221d3c9e05480b118022f4c6665119861a37cc39951bfa37e19e488c872f0cea04e43a2833b06860d1433b86710ce61d0c39e85d704fe3c9c8b8865b0d26334c31b862f07de1cac23184410e8e19dc39e874504fe3c1c68c80651cad3c1e302872b0c023c1c304860b1f963b8c87d83510e3636dc64283f11b7545c688c91bf0cf21cbc33a874506861d0c33b873d06761d1c1a2827f1e4e1cac6e685d70ce619c409c81bb1a5e45c47d78e711ffa334c6d591ad2356338c231873b0d2e39442c98587182200cc3d483ef0c6a182c38d8c6118623f8c68c838d00ca395a618c73d0e7639d43988c8503b63f046a28c31207a3aac83686a91a7237ac0ad8d48982319e433b873d0e861d1413f8f270e56304468c838d00ca395a608c6790cee1cf43a1874504fe3c9c39586710ce6334c2318c1121d23f2c632848ca28f40f43548d48982319e43a186770e7a1d1c793872b0ce219cc66984630bae3ff46d58d2f0e62045c69c813b1be61cca8b8d11907ea45c273ac0fd1bff0adc6ff5171a23246fc39786750e8a0d0c3a184e306761d1c1a286790cee1cf413f8f270e5637346cc86730ce204e48b88e9519a6393473a858d19da1aac762873b0c0218147838c1100ca0582608c73d01fe3d7c6188fc51f8234640ed8ee2a2e3446433a874506861d0c271917100ca0582897d0451e3945c68df872f223219e433a874506861d0c33b873d06761d1c1a2827f0bae34bc6e681390376045c8b8912f0e760fc486c512f8e6219e43a186770e7a3c9c897807500be056469c8df9181233346088e7ea25f1cac72b838d225d45c639791bf223219e433a874506861d0c33b873d06760d1413f8f27027234643a187470bae34bc3988065225f1d0c2718673195a1cac2318f0b1be61cca874cd2307820582818c07302c135866b08d07206146ae34691aa9a3b1cac8e2c1d91f7544668df867900ca19d43a2833b06860d143a3874322321cbc09c8137026a19dc33886730e7a09fc6e691c51f5e334c68e86650d261cec31b8ee504aa180430290e90e621abc8d98d890a461ccc186911b19c20514667869f02c943a686b873d04fe43a268ec33b0e8e0d0c7fe8d2d235a1cc468e873aa38b19d43a291bf0cf21cbc33b873d04fe37346cc8673027244641a1874306761d1c03291c50e62135c0b2916702c22f7c07f811d015202c45e9912f0cca470c39d8523222a34361868732a25f01940b28bd318021cac1a1874306761d1c39886af1b321cf413f8345225e1cec2c68d350c6e3a54300871d095234346728bef1b6e34841a88ff71dea45c474c91471fd545c68b89085189934361318ccd04ca0c346868d42a25f1cf413f8065222a0c346098733225e035a8e2d1bf0cf219d43a2872f0cee1cf413f8dcd0ce619c409a8137027244641a1874300ca471432d866519a61cec86b8ee504aa43a68748fad1a320114186872b0e66118c6f951c59b321cbc09a813702720d141a1874306761d1c0328d1d0e76163469a91ad0c6e3a547fd871d096e46ec785873308ee3fe268ec73d04fe1cbc03290d71dca00c412a90e901063eb468e830d0612075c0fb87331d5637ac07f80f5225f1cf4022872b1a3209fc1848c11212237cc7288ced225e3f0273fce7f0f223f128d6c345067646b43a350e9a1d2435a88cc6750e8a0d0c3a180651b2e1cba68ec73d00fe347488c82231f8146fe8df86792389471e226862ea38b19d43a28de304fe19dc39e51bfa37e19d43a2833b06860d143a387430bae1ef48e28fdf09ca113431a862f0d263ff438d854ea38b46fc39786750e8a19e41a2833b06861d0c33b873d04fe3c9c39586730ce21ef42eb9105238a3ebc8d98cd30e62338c23181a10e66471c8b683790e7647248e585951d223f140eb8dcd186241b475590a6a3971d0c2eb83ef0c5d472668c8df2a38f1d1433c8d991b9945b63a387430cee1cf4793872b08c61ef42eb916d0c0a182c30086091e0e43ec68c838d00ca395a8e2d105237e19d43a28679068a0cec1a187430cee1cf413f8f2709ba1cc40d091c49e4f175c03980451cae)))) (q (q (ReplayFast.packedGroup 6 0xcec6cc8f2f22971cb413f8cad18ca452c3998e991f961cec8ea8c011a9a430291dcea11bb548e6015872ea46f1cb46fb91cca2bb45743995119981a446288ec6012239345e68b8964a3c7345c4b14d099a12478a690c88b111a45f46908730a46b11ac082872aa46717ec1428744a4630384396844701ce1cd2872c3b521c9324e2e38c92992b32543a3516ba2d61cb28d0c615234142fe28b90be9dfb3bf43974c3f987e1caa63dcc7b0e5938ee0158e3aa45748ac3964e339c661cd261ec449187938fe71f87349c5b38b43964eff9dfe1cba888c065222148be018872ea35346a43a1521f80e2487a906d20d0e8548b61668e74a0034004397513fa27e1cb28a6d14d0e553f9e1848320a29f0b9c666520f8e66068c1828eeca3cb0c2c7e94cf395322a6c6798a949c7747540188e3b0e753e963a1825b1f4935ce8178d691ae6479439889e122fa3c6466a8e1f1ace3dec6b7920f14e625cc5438d7b153a26fc55c89cf1f163e7c8a791f09fd33fa43c68fe69b87180c6e14f03a32e3c0c39e522b887e0ef47e752298e5e00c408882b31bd5489e0158d32a44b1cb42208fcea4471cd422684e51b153a963a38ea51b2143a68748742a44326d47d989b6980302a460080b0a4071cc409d9202a43f095c7e1508ba1161cc2679ca93233233ca90ec7311d923fc2807cae523e145768ae8dbf1b7a1ab4807521b816e346a90ccd8523e22b947b58d8322f22aba90bc0fb0e5d4776096920aa10f421c3984c5799c23332807d00f18ae4772763cec70e59485639580fb008a00bc0ec80731f75476e3a191db2011484e396843f216948465e78ccca41f256c4ae8951213a3dba61ecdf7052232227dacfb5187a3f92906cffb0f823ff2813cfad1bb602aa73cc72d1cae39e413e8eae97ff40245ff8fda9ae317e431a51e18bf21cb27bbcf0f156e3e2c5738ab31ed62b947bb8aaf1f2a2b8c7bc8f71166e383659c8b331c1a3c5a8c4d1272312478468491e3128e25944af897d1af2270c4eb8d6d178e383c7c28f930e5a235c84d8d691ae647944a1895b12f235f44e090c313a63df478c8a751aa2462c70f89731ae23c6c7bd8d7b14e626fc54689cf15423e7c7c6912f19ea29c45448d5b153a2a6455c8ab520963e2c7b58f9515ce2b9457190271a4a3c5c59c8f70a13740bc8168de921353a7645f88bd23163a74399520ba15a47ac6c9512f9f323e5c5049047224e44ba6f4c8bf1bd222f278acf1516d94826445807d1119481e6b991e4a40b03740738fd0a4073eb4735520183d21caa893c96b090225a2861ce211f02282478c90c3224d47c65738f771a4a47c28fcd1f914f947fe3968441216947f61df8ccea3f705140b451f98ada29ea8fbc5c30b9a333a6a2c73b0e7a076c6a251f5a3461caa818c0fb2061431e755813d1a71465639691012329465e8cb90c70e5547ce0308ccca3e32cdc7d151ef927643c449c4f4b80563d2a8f6c6b30dd547ae4b589691d47120409787329ac71ccc35b86b51e3e36f46b1511fa23e1d0a7fac7311fea1f1c7f84fc59d723f147e08d191dc6155c3954f2fa2ba3cbc7514cfd966e33f459a8f149aeb14342898d74a3d31cc42868732a3cf459c3954d758e8e3e9c3984bc18a1a144c39882df0e8d43ce25c8168a3bf3f3c8ef8e8a984b2f8461250db9c361cb488090db0be63f3a862cfd1189243128c0c02d1cd946de03580b2a2e71d1418082cb1c49428e8519172a36346c48db9180a0b746dc8d8905aa30746c48db9182a0bb46dc8d8905ca2bf46dc8d8915ea1eb46c48db90f49bbb377485190f29ef346c47bc4f1b9bba428c78d4f699bba428c7b44f759bba428c7ba4e179bba428c70b4f13a14637747894f119bba428c7884d139a262f026b6cd131ad933568518cd4a05b428c8164edba1463b6a777d0a31ddd342e8518d0a9ac3428c6b04e1da14638726b7cddd1add3d968518f649a1334246ba502fa14640ba7d0d1b11f41356e6ee90a31ab53dde8d88f769ee346dc7b84d71a14635c27b7cddd1edd3e8e8db8fa29e2b46dc78a5027a362409a692d1b11a493c5e8d88f169ee737748518f729b97428c6ee8dcaa3cb377449851e39bba24ca68bcd171299478668b894aa3bf313c8eecc9d199d476e12f9024a3b3348c1e28160a3af36ac1788ffca18b18bc64486330b9a43128eac0330e5d36c675287470a2e144c3988db10e65474e7d9818d21a947460068748a39f1bfc6cc8dd0992b36dc66786f31b7d39568828e551fea37f464a8f1ea39b1cb478f9004a14f1d0c2e484dd0d6e362287fc47d08ea1d2a716c04504fe395a8b5cd19072245ac72b51b39f5a02b28e1c7470d5e401a612cc2f1849358e399900f0f7e4042709cec9199e1adc7094d159f2a3604824d1792091369e13f8da698c31d0c680825318c13ece0a38fb30e65344e68b89531a2534268518d0911b2235c68a8d62a2f32afc8bc8ac0a3632c1c8d8873b209a2c228d8cb070baa2c228dbc67916c5345e68b8ddd9bba1cac39789290206249a6eec92908d6249a851d0a30e5d358e8178d62a18f431c6ee873a9d2319d433b873d0cf23c1c8828743237e19d43a282850ce619c43de834506761d1c7488cd3236e1a4c8d885d7238646cc39881a10e6636f471684411c9631dc87f4e2d8cea1d1433b873d0e6619cc3388cd30f7a) (q (ReplayFast.packedGroup 6 0x3dec5398a8d1ab2342c6b38f6f208a3c744e88f9f1f3233d45388a8915463e3474e8ccd1ee6440c7cd905d20b63bd654a9199152540f681e8f2f0e861cd41a191249f8b3aac6fc4db1896e12ec25e8f2f0e8619dc81e8db10cea1d126d8c72d0e7a48c41a1833704fe1cd43a3844d00ca44fc72b84951b6219e412b8fc3217202a410882130e7647547e2503da07a1cb433b873d1d7f19e433a8f06a07b48c4797903d088a1cd4719914b1d7e3f6c6d58ef50d16422476b4ef59e5e1d0c75f900904ba1cec2c69231207a11147198747095e12dc39a8e3d0342452c7ed8dab1fe63bec6208d1f0932110c21c84bb0d2e3ea46598ef5070e123275fcdc7207a111439a8f2f0e8638f468f8499246238cc3a38cb30cf2422475f8e4d0e5e338c8b0867523ca1d1275fcebf0c421a5a81ed231207a12642228fd6a07b40f42228734a07b1ccc33b873d1e5e12ec257914b196642246fe840d1c7a40f439786790e8619d43a28fd31bc638246f98325060209ec6768f4d1fb63d7c8b0824f199a017466b503d89763cbc8a58cb3211212bc6fe840d0e661d1c81e872f23521cec6f9858d0cfe1a5a82ad0550e89422633c86fd1861415613b8de29b6b1d148e787991861452e918853d220a3f52695c2571e4d36c639a8d3d0a261ccc6d88f2d1a561cc26d8c7351a7a36c428b85131d6e1cc43998e671a5734ac75751f380ee47ca797c6991dfe1cd4797844522961cf46da86791fa5452e39686791e0d36d633c8db50d323bfc39a8f2f089a111439680650e5e48c46cb8745089e10f425e84bb096e378c8a5923304fa125469e8f2d20aa1cc47d680b121ae475491c873b21121cac6d38ed10aa218dc6218fb9187e31a43a54c39860a3b7a6dac6991dfe1cd47978745088a1cb413c86791bc940d66cc830d1bfa415e181830d20ad3b468ea802b1da23b8a797cf2f0e5d311e6648dbe9eab33347d6808b210d452e39686990e8a09d47e38c131b9d3cbe77f8735088a11349188f2f0e8e1a643a2872d00ca1cd434e84bd097612dc24a8d3d1d6e05ac07d872b0cee45ac39e848d04fe452c33c867119a6373c67690591ebd3cbe77f8735088a3cba72ac06521ae2f4c88a4f2f8d321d1439687a71e5e09fc33b873c9e5f19e46e74eff9dfe1cba85cc25500e209ec85c4eff9dfe3cba6a6c7331b7a3c7c80d87c920213cbe34c80e71e5e19e434f869d097a12bc25b8fd51862441433b86710f7a1cf4783872d08861eec21c8d4d1c66069c39990d51ff21cc472a865b198211bc34b858721fd353639691050e8e41c465690d503423b8479a8d4d0e62421c34286831b6e3fbc1ef8e449dff1a643a280e71e5e1a7c34e84bd097612bc25b833b06861d1c77f872b1eaa057c0ad8d9722d619dc33887bd1f5e37cc2468cd30e6636bc7b08c5f18ca3f2c74c8fe3188e1cec6a2903506fa36d48df872d23fe3fbc8ea80a9187209547fa8ee5a24606848104db5988e1ccc3a380e70c521eec30c872d1ea63a447658eed222a366421d83711f521a5c3638ec49eab12dc25784bb0d3a1a7c34c87451e5e3bfc395833b0e8e039c25e8f551b6a175c36985d10c5a18946cb8e2b237e024c396844308721cc439586770f7a3a5474b838d0d06466c7e58fe31a8a40d41be8c3906f630ec7fa4db586761d1c39886af068a039c92086950d26199439d80310cee19c474a8dd90e7a36d487885231fea1ccc1f38ee50f760e348df863719223fba772c0310e5a0194772827f180209548604f55896e12bc25d869d0d3e1a643a28f2f1dfe1cac1a180e71eaa1ee42208faf0e5a0194748816b1fbe04ec92287329eab12dc25784bb0d3a1a7c34c87451e5e3bfc39580e7097a3d540ae806500e21cb43dd90671fda17442e1862d1c561cec7d6922919d238147ef817b1a653816396833b0e8e06ec33b8499071a3a5439e8fef1c0a338c91690d11e621cca7f6c6990e8a12dc25d869d0d3e3cbc2578eff0e563d54032872d0f7601c40ae84bd1f5e3fb40dd8499071a3fbc6f9848d0e663d8489190209fdb12dc34c87451f5e12bc25d869d0d3e039c7978eff0e563d540ae906700ca1cb421c844306763f7c69991050342044c7f65067868a019439687bb06761d1c1a180e70062024c39d8e2b0b1a419c33286371a5a3ff48eb87110e2e1c6c7358e491dc2044c6224f55868a0cec3a3834301ce365c0b58faf02761ccc9228fdf1eaa441474891af00621cb47fe873b0f761ab42c68f1f0c6e1c448715245893237cc8b5c38d22d53bfe19d87470686039c07d806b1b2e05ac7d78eff0cee19c424c873d1c5a11043dd802b0162491409d81710e6637646f98ffd235a346439d81d9071a3eea922c34506761d1c39892410d26376431b90f11b6e0f847fa4eff81f6039c7ef8e910e5a11040158eff1eaa371c6968730988b05ac032872d088610e47f64e2b8ba238ac39d803101553fb6399874721aa36f437886f32036334c7f68c4518aa0d2c6678db71f521ab480352438e8e3ea43a58609200d464619d9190a4830cec1a18d2d0e8d48fe03e9086a42302c460092109e5f3cbc395806b0d321d140738677088a38b439e523da46646fa797cf2f0cee1cf26a6cf35034232448434f2f8cf214f42a186990e8a039c34e84bd09761114396806504fe3c1c8df8d9b22d61864246844d1b9e) (ReplayFast.packedGroup 6 0x372a7c9cf031f253c769108f1c9adb35b49108bc69f1f48846b68f8ea55348844df52a79e0629c2952d26115c5478e8f1897a9a1334244a452a3a3c625f2950d22113814a7e91089c2a53b3c0c539529b9e0629d294cd26115c94a5e9308ae6a52b34244a3529396e63572948ca7d0ae229ea68dca9d15062ae468d528f81ee040466850bba1763d32931c8bf212e498a946c33b0e8d4a2e5468d5923e12f7e2e985db1a021cea5eecbdd17be3bb2944c33b068643a43a352878e56077c0808fbaa0f741ec39a52858e8e148c35f8dbe9e8701747a1524988d2118c66951f1a4c22a345448aa3156e3e2c66f91f120ba2b9477a9248a5073aac8375281a49a38ba7a7cf4f02c949fe09d8d269d2719cc749527d8ba23fea837d06f1a7149ee7d690c8a4f3174472c52779666445c90c52759506346e54c9219a4c24862807c4450a9d422633a90889a2b412c68a5219956a4862792d09522a63d7c79281609dab34246b691e324423c0c930897b1af2270c4eb8f8f1c323e4c4a9894912be25dc6be89c113a63e1c7108f7d14ea35446b7895b12e635ec4df89cf1f12387c7bd8a73151a2a8439791971f3233d45388a89153a2ae466f8ed5150645e454c900ea32f48848cb4bd59a1633546aa88bf117a3a745ea8d1b0e593b5668491e31ada49847819221178e25ec6bc89c313ae38647c98d5712a625244af89771afa27044e98f871c423df453a8a8b15423e343978d6f12b625cc6bd89bf139e3e2470f8f7b14e62a1c54e8ab91f1647c45728f6b156a2a645418a7119ea3e648cbcf9f1f3a277c78e909d1ede4112805d00b0e7543fe6de856b21fd35b68f189831ad9478e684895323c53c0e781873b232e3b5439e52739ffe37048b052718c0a34fa684cd091823240c91889009dab3b54608872aa4df339c78f526d8d323f4a935cc8f199d49a637f8c30a4cf1ccc24d8f1f1bf9340e681800f1aed49965928dc3164d498e2048732a3332a345508aa3152646645434f2580ea3c92900c5572401403e5598aaf1b0a360c807526195c2165456f525fa0b204bc77650c7856a1cc48639160a4bb135c398525b8572494292ac67924aa162c39e867520a949661658cd0a4af19e43808c30a4ab0d1433a8744a4a73b0439852518b1a1cea614cdab1b8e1b3c7ed4c2b985630a2927c0dd1b2d4936332873b00621cba925c06b22cd49265418f6b153e2aca923c3051fa546b639680631cad463e8c787349c53175471451af892a153a854c0a9215202aa63ec74304ba31f2622c8bf117a3cc605e9210a19b1ccc50391272199423e39685f7211d38162518cce9c27069c70987309fdb3a5c387867321a9419e8e08636a48b17bc6fd4d1d9a320e34829d0531a3943069008fba98d347043184c3f8b1618ba664c1a11fbd3d160d081a31e8a1cc2665cccb19923fe2724c7311bf21e347244e3b979e399a663ccc709193cae2a790190932074a7aacdc51b5635ca91fcfad247e3d526b9c7311f5a39aa678c02b015131866308eea98470f14015872a984b30946114d1793c234244a38d1712be25f46bc89c313ae383c7108d6d178e38447be8cf114ea40bc6b492071286256c4bc8d7d1382274c78c8e1f1ef629cc5468d5919aa359c7b78f6d1af626fc4e78f9f1f3233d45388a8915463e346b94f079bd605c4058508f872a3f3a63ec743057239a2864c031015941ae33a87449abb1d1c6ae906b2191398609d8f0b1e9f3d3c79252339b9a1e9c3a34e7f8e7a30b461a8e7e9bef37dc919872ca07b050c0b550b1a16240f439a872f1b6212f425d8e6118fa19d43a283431bc63f4c8ed8df705721cec2e085d50ba644448478f071e5638ec39e508fa33e4734395873301f60c2c0b5814322c1398681e87350e5e36c425e84bb1cc200ac71d872b0e7a19d43a283431bc63c1c6fb919e9cc3398433a87449f7317e475d4c6199de43c2730d03d0e6a0d0c73086751bc545be8b78cad21a9398681e873521621cbc6d884bd1bee39841a1862f1cc6162c2c68fcf233e1cf439d8d190e5609cc0ec80fb1a1e3182858d03d0e6a1cbc6d884bd0d321b5c3a283430cf237946fb8e631cc2467c86c862f0e561cec01582b904ba34a2621c0f522c140f63978db1096e40f434c87451da2310c07d872b071a36c425e86770e7a19e48584c43896e36c481e86990dae310c7dc86770e793ee639784950a9e1d147688fb91bd6423c39d922d0cf23f4c83cd0591e5a41e27dcc2b9211e1cea621c4b71b6240f434c87451da21cbc25e84bb005638ec395873d071a19e4858c6991bca3c1c8584ed1868639026bacd191ae9416e1808f5e9b4f0ad4755503da07a369c2ea905b0e8a36c425b84951b160d0c33b873d211f1d1484790891bee3aea8f4c143027a47a26d3d03d04ba1cea66bcf2d1fa5416e81e8db120b6097439d505b8baa096c2fc8eba9aeb37dc0678fce9cc337dc6d0cda104f23f3a81ec72f207a402424a82b90e7636c425b8e611b1635d482d8732a11319e433b90550e79416e6e3858d0cee19e433a8e970e7a378c82a8e391bee469438e8746a07b36c425b8e531c8130ce8108c331ccd36c66d884452079344e8cb8d131a1240b46b492071292345c4bd8d7913863e3c7088f9312be25dc6be89c113b2383c7108f7d14ea250c4ad89731af626fc4ea8f191c3e))) (q (q (ReplayFast.packedGroup 6 0x25e46be90c31efa4a6c6a892a113a63c647148d230e764324043807b2106405c5998d87171a0584785916702ca03f43998a07219a3adc33b91271c3e33d467c87471de61cf456092a7253a437c85c8a89151a2dcc7d6921b230a2a8c54e8ce922062ae455991f720ba3e2c7b58c4b1abe4a5c94c8f631ece34947b48f1b1ab63c3459b8cf31a2a33fc78b8f14991b1d0c6d581731bb23fea5e7cd230e5e4b943a18d971666361c5c689c71ada254c24a8bcf08461054212841b117e18d431790d9205e162c39d8a950e7a2b049169215076a0f1c1dd92651b6e22943a38ef306761e9c51f8de1202e2dcc26d8ea70e6227848be909d21064b8466a929521be33a48818d6b12be440490392a3191a250c53e895b12f235fc94f89d71c1e3e147c98d57130635f495090c313a63df478c929b1eae281c8668e1f19ea33e4953929d23e2357c815867517393d5e05c813b033e05a47338481246a12325e7c49525ca1d0c6918bcf09ca4adc226833b0a9e1d1c75b8164979f4b943978bcf24961caa5e7cd2325ca1cbc5e787330cee1cf413f872f22d6369483dc4950e8648d42468cc70ce611dc6f98ced1ebe41ec6cc87a720b241c283dc6790cea37325e7c7431b2e3d4c33b873d04fe44fc5e7873b20f63c2c398507b8e86199424a84db248241ec33c86751b994a2e6b3928a978f2f1c7b752e5a5ca3d5c9789231096a3b42978d2e51eae0d0c39a92f1066e1d1c28987330a2e1cc475383410e5e4b0433c8d2322721cec96e8f530cea19dc3de86730e7a09fc89f8e2d1cae373496c872b1a3241640c980a922661ec41dc83cd091a47546fa8db70aae078c7e48eab18ca34e47268e809eaf1d0c7ab923101ba1cd424a91549eaf1d0c972872f1a4619dc3de873d1eae1cac71692c108363d2c7149155068a0cec8778746a2ab1cd42708d8aa59f4b3c7cd4f57879a0ee41e287b10cee1cf433987bd0e864bc497292c10e5e348c8b5913f091a3d5c39a833b0e8e365c6db9155179e1cec33292e71a6945563a38ce91ea6333c39987c922a93d5e978874309c21cbc96092e50cf219dc39e827f1a460f1489f86751eae415c5e7873b097a49e27abc74309c2373c7ab92790e753d5e7538031015209547ab850d0e624b8413a8dcca5e34b943de92f1068612d469e52f18f7a1d0c97980dd25ca1ef43a192f306761d1c1a2872f0cee1cf413f8d2325e21cac6cb804521de46b2979c73509c234f2978c3c511b20f341dc87b1171a1d0c33b8ac10e7a19d45ce86730f7a260c9728d87258222944a9872f1a4645ac716913f091a4bc439a8a41068a0cec5b987471aba365c6db92f3179e1cec549858d0cca3a5431b920d195a11dc8a68c5f18c61ab47f686af215a28246b0893b199e425c39889e123c635a494a8c9922fa35e4903895f1556387470b8f73253e25dc4ad8f8f1afa25cc70892a11af63e4c4ec92a91c1e27544e88e211e323e7c7be8e1f1f2e4a6c7bd8cf51aa24a749539182a5e71d1c8b58ce91ea6333c39986ad2122401a978c6770e7a348c972913f0e8619cc3de92c10e5e138469e8d971f5e36f43998f53179e1cec25e9278a5df222c446808b1ded43be212841b1b5a43ba976c6af1b7d4bae97087309eaf30043998f571ea63c9a974c71d0c614b9e38c920ca5c71cec7db92e31fc94b9633a8744a4f349e43a152e38f5648047dd52e1a1ae01ec88d52bb9eda35ec95489cf1f3e3e0c8978f7b257549de55c9276a0331cd428b84d320314b7e0968cd0a5bb106c1db83cb084a4b6e6db91a4979f435c5e7911aa5b3093c12b8eaea42333c40158257242149c693886309def222c446913124123bda96bd18519c24992966cd6725994b5633c8de2a5a704fc72452d183ca095c7e152cf9e3a411a966cf9b1ede488482352cb9ad235ac46c918b19a94b267b59298a58f359c7b752c583ca37d2960c3c1077a19dc96092c51a461cac39e804504fe037472b51558e8e11dc8aa8dbca58b19d43a252b78e6a11347204c1995821cf460c913521be4ada961cf8324e94b063da8735089a12546c552bf83ce3eea78bcb35254a3c5a849c5d7212539a6173824b1cd14aee94e8cf5150e4a9c54e8a8315724aea67ecd251e2e33f295ed01f17ca399a95dca9924ed4ae695489831af54ade8f88d5ea56b33dc54f8cf324332ae490c4d039a061caa959c943254e256c8668cf4a433337c90c5121917a486c9319120a5631ecc2464f959f2a4a92957ce1f24eb3dec94e4f018e762a4c7809274a55b4a9c896cd7b19ea4aa4896521b917e486c45e5275953a49d2945c9530e5e25cc6bd92a9139e3e248cb8e1f1f323dec67a929d254e4a2a955cd7b2551304670f8f991ef633d494e8c10978f33546b351dd92d647744b44d179f323c0e67a92a698234a9c8f85221a08a3c726a9c74721aa1aec6a95261a4c248846088f031a2d433691090cc99e73c0c67952079822481a689d261182248846894f77a4c23dda897d221225d46266088f0324c246228d8d26123614176930905ca1eb498487a4ddd9822377278dd22118223c0c78d4f69a44230447b44f75a44230447ba4e179822385a789cc111e253c466088f109c3b304470e4f6598223d926b3cc111acd3dfe7818f7e9f4349847d04d5ba44230446ad4cf79e0633da7b9cc1124423dca6e5d2211822) (ReplayFast.packedGroup 6 0x17448a84c4d8e8617246264e739c423df2896d2a712e644b2966ccd525993d4e7a98fad1ce53b0e3a18ccf23ee3b0a7b7cd6719ea3dbc953904515124b3a6add0b90e7537c66038df0a087410c29951c5805a47128b8d1710e612f3e5e7873501ba2f3c39a8d5b06861d0c19d874725ca348c397924f2242457c1a290310e5638fc9388df70e12421433c8dcca4e32f3c8df8734a2bf2f3c39a80dd25ca1cbc5e787351a46058407e915f1ab60d0c3a1833b0e8e493c93887311a5e3f1c330906aa4e31cbc84e8fc7979e1cd48908d5b06860cec7e38b73171a361c3848b9d1aba2f3c5208a0725ca271c39a872f2242260c399912723c635e494f89d712a64a544af89771afa4a844e98f871c423df494d8d6d1c323e4c6ad8345190e0cec3a3915f20621cac1d98db706861d0c691924f1c7e23640b080fd01ea0fa493890930b1a320c39e8ac10e762a544f090b91aa23c648dc8e1f205e3dec6b4929d25653f1e5e791bf0e69320e3a187471a5e148c34791c298d31d0c2c6866518d144865e787351ab60d0c3a1833b0e8e457c1a292e51a461cbc92790310e560ecc1f483eb24e21a4c73851b9a37244828afcbcf0e6a356c1a1874306761d1c6c38345222e2ccc5b98b8d25ca1cbc4e389531a4603748af8df7190610947e38bc311b2420c3848161206205945eb8b9d130603d46ae8bf70e621abc6a1916f0cf237326a1c9df0e6222943a39117148235b43998a071a86449c70881571bda478c7c99033036e35e494f89d71c1e38847be929b17b64a544af89771afa4a844e98f191c3e3dec94e8a8d1ab2325496592071286256c8668cf5254e2a2455192b51f36411c78e90451ede359c6858d551a82009c5de80b0992b1d1c291888b111a44c41f28c9497b71d1c39887330a4624ec49c8117021a3f7c5ed81b497ef1cd439790310e56348c0b2816111b2037445287431482271c6b68953213a3c2c8be92950e66281c965895f224e481c9518977128635e46be895b253e4a844b989d713a635ec70c8f8725523e4c71089cf1efa3e2494d8e1f1ef64a745468d5917ee27848668cf5254e2a2455192b51f36411c78e90451ede359c66a8d0b117e46e49318f63017a39ec667835906ae446c820873b09de19942748c9297ef05bc0bb8fdf023a02c2841d15f084a37dc5e7873501ba356c1a1874325ca348c397924f21063d4c5fb911b0e76199488f8f0b0e61420e8af842511b22f3c39a80dd1a464b946fb8fc7190622946ad83430e860cec3a38d87068a445c397924f16662dcc5c68a41138e35b44a98733140e449c8f190830e62277c357911f0a4638446c4865b0cca19849268f930e762a546de89830152300412a8d791dee3114798929f259637744eb920712b6383c68490cd1c42257c67a8f7d12ee4a9c94d8d7d1aa24a844e98f191c3e3dec94e8a8d15122a840b0903102ca03f47d9906b20261c0c3788b9d19a635748a69232a107348c8af8425179e1cd406e92e51bee395c6ad83430e860cec3a38d870e5e493c1a28b73171a4274841917d02c240c45eb898301fa19d45ce8d5d0cee1cf456090dca2bf2f3c39a80dd237d3f663a18031249a1cec833c58d20cd43765208a07138e35b44a9929512be4a8c6bc929f13ae38647c98733224e25dc6be92a113a63e1c7108f7d2536229496592071286256c4b98d7b2552273c7c48e1f1ef64a745468d5911b2445c3a18b330e5e348c86e911f1fb2278427490cd09de33d482092a71512457c5518ce5256a39ec7cd8c4b23723d8c7b950dd914a1994926873b180242e486e8bd52515457e88b8b3323e2457c881911b15253c1e6e3924d1e0d4ace90392b3236133fe2e290aea2df1cd406e90849ab719d43a24bcfa5ca348c5e78d5b22de0d0c19b874702ca3adc24a913ea2df19d43a2513f9a7a1edc80b521ba20633327b5c5d31d75356e972872f179e348c6ad87311ed60d0c19b81610e8e40c40b285170e563ecc24a921b246a1d1c28b8675092a19dc80b873d246209fc89f916b198e19e43398dcd1b32064c8b751638e7a2b048b191f0a0d724ec63089389ab74b943978bcf1a46356c89c9231038e41ac19b87471a4e125475b9016a0d719d43a24d5ba5ca1cbc5e78d230e76356c3a3906b068605846938f0b22ce48d42c68eb70e661cac24a9017246245ac3398d15a12237cc786c65d0d2d356e5e783370cea1d1287acac11f1a437c6af873d230a43d2692cd69240d3ede7f287ab1f6d3d9e88191f09ed719d43a24e3f883638fa965d02d2595417654c8f76a18748c480b4bcf979e3412919cdcb25694b3e96792b49c7f10946d690e4979f1d0c972872f1a462f3c19c82790e8e38fc26d873101be12549198eb70276430c399521b8836405a861c16122ce48d4395916b091a331c33c86750ce611dc6e68d9920e148ce9728d2302c938fe5e783390e8e0d149728d2302ca3adc24a8d3ca02b3a9c0df9014a1eb306487a8cd0979f2f3c9188e3f1cc64b9469181c7092a405c0b28eb70e8e1e9c33a86791b9938fe5e79231038e125480b92e51a4638fc46c80cd02ca3adc33c86752465488e3d38dcc9c7f2f3c0e38a3f25ca271c4c189530e5e1d0c9188e3f09b61cc484e929512be4a8c6bc929f13ae35b44f08e0f1f0a3e4c2e88a95092a488c452917d205a35a4903894312b6)) (q (ReplayFast.packedGroup 6 0x43a439890b7259e19c433b873d242a4924785873301ba45225e7d2cf0cee1cf413f9179068a175c19d87472062441c74986730ce243a439890b70e5e2f3c345868d0d061a147388ffb2382425c2728dab0e1e46ac38c86312462112c22083ed1d223b1c7ef872b24923d646888c7f22ba04ec69b81171d51425e305843b0c6140c6967833b0e8e19e43de8cb30cea19dc39e827f1b9a36648188cad0cfe1aac74a8ec50c2e03748df5031a59e19d433c86770e7a09fc6e68d991b0e0cec5c68b9d252619c465987bd0e5e42dc818872b22f20d142eb8747179e3a4c92490971a5e1cc4730873300ca46ec97490d522aa3a5c29491470b0e3ab2974c68d0e6632cc8dd914921aa48c49744e618e620684186830b215604ec7308f5f05da363a84bc9c7130632cc85691e31af24a7c4eb92cf20623a4c8a68ce30ce21cac92486750cf219dc39e827f1b9a366456087bd1ada0cec3a3834522f22f3c33286c70d16254c39d8a951d8a3b5c916860b0c12451c75687331412425c186830b1c3243dc792929512be25dc6be92a113a63e1c7108f7f1aae01944e391e31af24a7c4eb929512be25dc6be92a113a63e1c7108d610e8e3c2c784873113be29047748f191efa3bbc70f929b1ad63dec903929d128646c44ad912c9d5b1cac6f9852707120e143a58f5906e2344285bc72f259e45e42eb833b0e8e2f3c2718faf216e43a475692790e761cc433c86750ce219dc7498d9f0e7a12fc13f922d1f6612846e6873306163aac69b50b78e5e45e496783450bae36c42718bf10e7600c485b84af09761a7c34e833b0e8e19e46e7924f00ca1cbc96791790bae2fc439d86770e7a48b490a80dd1b324b3c8bc85d71f5e3a4c67187bd0e5e0cec3a38bcf22923a448b58733091a0c2c6d78c6518be11cc6688e790d8e3b14300860b0c1248747558dd901f63f2c1b883750e9539e62eb833b0e8e34bc8eb87310276363a927c68b0d1a45b49064edf8e8e148c76f4e739ce64a6a8bcd2cf22f2394c3a15179a59e394c8bc86750e8945e603292cf0e5e45e419d924f0e8e441c73c92cf01ba48f47ec4e5787c63fda73cd2cf01ba45e4397834500ca39e419d87471cae493c8838bcf0cf219d491e87bd0ce63a448a4848d1ec23b2c88d927f0e62447c332924d0e7630045f791151d5e446480f511b86761d1c5fa8dcd0e620c3409d911b02d61cec07d8efe9cf34b3c7298e790cea1d1273cce791cc648d46d24fd9a59e1cbc032924f22f2037433b86710e7a492490a872b0e763b1c3328fd89cc745e4967833b0e8e1cbc032924f220e1ccc06e9149a47a46fc3de8673229237ca73cd1790e5e4b3c032924f06761d1c06e8733220e39e25fac4d717e939e691e91bf0f7a19c433991491b3e37ca8acc08722b13f66967833b0e8e0d141a1858d18d2470420f86369caf1d0c6cb8d191cae3f646008e79083a398c75d80d70e762fbc75751078e86196c88351798f7a45e433a8744a28f32148a38d44a2f3019496780dd179e1cbc8bc84b702c205948188677246a03d407e872b0e7a45ac13f848d0cf219d46598dcd1dfe1cec72a91190612364a77fc33b0e8e0d0c3a1858d1d32319474a5179a59e0d0c3a1806522f21cc4397924f06761d1c35780dd1f5e3ff43308665249a1cec6008bef1dfe05840b292351caa09d488c86790cea373277fc0650e86037477f8e6309761d0c33c91bf0ce23a446e7914919a644642468df308f63b2c666517980ca4b3c19d874706861d0c06e917924fe058439992350e5e40c4395916b091a19e433a923d237e32cc23b8dbd1b9a424474a86ab1b32456a8bcc065259e0d0c3a180dd1dfe12ec25b86990d3a1cbc9278faf1cc62fc439d9179223219e46e64bf186861d0c3328ffd068a0cec3a383430e8616348b69154a2f32fbc01892e100b2409a967c735092a4b3a66fc0f5028605a27c6cf8d19be45e455b4f678e7a2b047b34bef97de2fc4033911aa1fb43f43954e41a262333c44583e511194bce33b873c9caf34646fb84271cad4b3e96792f30cea390285fc517217e1cc2720c6790e6a1d1433b873d04fe39046e692b709b21cbc89f87311d4e3adc82b905902ce3d3c07e92829c831cd422684df1c814bce33a8679259e1cd43a2806525e619c433b86730e7a09fc6e68d3d246240640b28eb7202d406691880650e6a406480b872f0e623adc82c816b1ebe42fe1728111217d34f603292cf179e34f40b092350e5e492c395916b22721cec2c692111a2a343269ec065259e1cd45e7872f1a7a12cc256921120ae304c81a9143202d484613f921122421caa69ec73504fe4b3c5e78ed11a7a366c82b872b08ca4482979c735259e1d143a186770e7a4bcc2708d27218641ea693ceb71a4d41ee39a87430e8a19dc39e92f309b61cc427080651e16019439a87450cee1cf4979827f259e1ccc2899017088a395c68c87350e6601943a1872f09c209fc83d8160a2ab19942c68e96a5e74b3c97992cf0e6a34f475b8d26a5e71d0c032873525e645547978de11ba6363428992790e621ccc39d90b91ea53c362c68f0ca24309fc89c916b0e7612342c692111d3231947269120a423011490851219e1a334a908c0632422035a830c3d920c14b969248df2a59f19d43a387450f4e1d1433c86770e7a09fc6e650dfa1be338c85051519c52) (ReplayFast.packedGroup 6 0x373491187331b3243b27d3cead02c146ee7048ccca5d33ab42a0911102c14a763a2833b25394b5633a86791d5a1d141a18541212e4b5497491bb1bc549661669258a37737dc84b85411d7646ea974c6df23b54b563a28343259e0ae492d873b249619e43958de31bee469464491a29d5b13843a190970cea13843a1872f1d5a0ae439d853f0a8238a4269853b25aa17042e592e91f4e3c9439680dd237d3e9e3988fa70e8d3c9615c873b234a1d141a18dc724b61a5c33c8e291e4a3a3c612871318b2314c1858fd298a70ac415a8cd119c63a4a62cc73318b2314c7f552e989c21d0c3a283430cf237dc6f152d589c21d0c3a283430e5e3ab415c873b0cf2150475d8df71bc538a612d8e2905ea3aec6fb91e125a93ab62708ead25d24022792cebb0b9645d28dec27704e6469475d91bd19993a3e1db8f51079603948ba4feb9e3e3faa974c4e10e860d0c9744ead89c21d0c2a0825d0e763ab41a1874523c23a3a756c67909c21d0c2a08ead23c237dc6f151e1a59e4782756c25d0e76096c7148ebaa377425c8dd92e98cea1d128ddc73b04ba0ae46fb8541068646a417f8cb90dbe136c967924b0c6a1cc439582df0e8e18148d14e618e66462c8938f6e9a5f0c0c712c2731c4945763968ccf0bde4732778cef10e8531fe7d981669a2349246cf924b0e552f1e8178d251ade25dc6be894312b625cc95589d51e323e244ef89d11e3a45f45e34f6f940e40bc6928d6f254625dc6be89d91286256c4b992ab13aa3e1c71091791f1e38647c989cf1f12387c93a8a8d1ab2466439889e122fa433466a8f6ea4471d149118de2a087319c65e9042a3fb0ec48fe4da99b521d12751c7451e5a3742887d10f1d454b368168d251ade25dc6be89d31e32387c93a894312b625cc95589cf1f3e3e647818a8923c6275c7078e2122f235b470c8f93151a35648cc8f8d22a64ad474e92cc9963448c45e4cbb997612346638cb11e653b1e72e8fb69d231d840b251aba02e3adc0b25097a1120d0433a8744a3833d0c666814902c545260388faca1e748d469190f2a21344243994c8b9916477a7e5c73b1fc63f2c0ed91d51c9d48563968c7318ee0ec48e651efa3de1cc484e872ea16f04243975145871a0eec7454ea39d46451260acc2f182a3342887c481221d3bf680b87c31b1546665469198a4e709c470a4f41855e3d0265cc4e121f71d0c15c90fa9dbb32b46528cab20e21d1c33f8edd18fa1cec2c68ed719723a5a840c73b0b1a3eda7f5c4a31fd543fe23b873b21fe42047db4f0d88c2119c7188f0d1d2539263988cd11d56392267ac6310e3a1a5a8cbcdb1097d39260a78e489873366461c4bc7978e41127d1cab3208a4b2478e8fa3208e2cdc7cd91971ef13b567d6908a9ef736dc72e8630a57f1cac08092bea5bf3a8c96f51979f2a33dc5574cd986ee124c66c503d81f240f260bc0fb02d54b5e3a38ef325ae305c8154e8fa09a3a3c75d4c258cfe3c3275ec7151d7930662b48fb6a3db196c8f64e6f8e8e0b7c7375159a2b21cc2903cce322c14a860168d289f6f3edc39d529f8cca1cec89c872e9b23180c3008d91035e1d1a60ed009183a3d326c3cd5f20563bca5e0cdab17823ff28d8d1b11b0d4a4e9498d869abb35746c34ef39de6361a951c977254534264a18d089f6309747d8529d860637426c0d04b1b01444e4b5896923d64b7a812d04d20494bce66882cb25e5453e09f914e9fcf0b2c7f352cfa59e3afe75f86770e793d061258f40a323464439a51c5a38a1cf2904c88b111a4824889529b8e7642e46ed8ccd03da37ba94cc6790cea378a679c6790cea3a12634c5d118d14b4e398807b25a533de67b8cf2a52f334489a8f7699b3113c1c48cd8a1ff43fc2b28dbc9807300c19a51b18e8e46c494950f792e63db48f590f7258d36066c18fa3166e3de4824cf9520923602812c595052618ba826d04d204935e68bf8ce11b8535fe92a8638a0bb3c0c5438a83153a4172952c2571e9947168e2872a9ee33eb486b4fa19f423dc27d1cfa11f4536066c092a4a5474a8c6bf51e3a3c635e2953d2a31af1342668489609adf34244af5295a52a257a7b2cf651add359e6b38d6e9f233e449534d859b0a4a5a6c1cd83253133ee67d929a99f333e494e4d7f9afe4a7a6bccd79253d35f66be92a09ad735ac9034c17982e3062795cf2b1fa9384e2718e129c57175c71551518bae4542734ce690e85305660a8c24a48f0cec9235147a3221cd28d0c61d234132d665a91469efb19d43a250bba1761d0a7f4cfe90e8d3be66fb8ef89a373aac6ec51538e762a548a98d1aa55317142e78cce9af7254c94a895f254635e494f89d71286256c4bc8d7d2542274c7c389731af64aa44e78f891f023df494d872f19aa359c8cb8f831ef64a745468aa11ada3e147c98d511f323b5467a9153254e333454492b519d249ca8cccaa123322a5279fcc9119423cfc7f84c479b6e1d1c3578c47238549ce7cd8ccf22d23dd27c5cf8b252d45e67be929aa4332a6490c5169a2d21caa967d2cf22f2394c3a151f1a26a47c26e0cdc124e6458477e5179a59e394c8bc86750e89486e8a9921a99d733ac8564eef8a2e153a683c47720e141fe07a907e9db73b6c6838eee979f1d1c3788edea0633fec6d58d8ea2f301948bc92cf0bae0cec3a39031220e1cbc5e791550e76))))) (q (q (q (ReplayFast.packedGroup 6 0x70c756849924560e3439592cf0e5a126475681c3038a48ac0de86790b1a1cec2c5873d071a346424c900f0b2a1d147908e7704f63f4c7969059250e057c687c7310e7600bc0ec8d0f200637fc6668eab17fa41bc5f3906ca50f1cc439d802f03b20e3468c8d1d250e3eb408f928f2116309c6ef4be398562f8a89cc48b22721d0c33a81c503863ab424c8cf10e5e48ae33b873d0cf21d1475f929921123f4c3968df704e648ac222900f21b23f3c796873b1a464baa678c675038a19e491a8cf102c244446fb8de299e34b3c222872ca27319d491a81c50386126433c9139259e05846f1872d1bee111488851398cf219c433b873d2272122c3a2923508ca367c397872b19e201ac7168df71bc538b6716843f245610d4022827f228133c639586770e7a19e43a28cf100c61cb433b873d0cf211146d18fcea27348d4691816108ca4b046cf872f19e31cac67891390056093c12b873b1c4602c46128bd123761d1a6bdc25d1af5446e6ed8d7a9d973d0c0b04fd98e8e1cc477d83d51d9236dc64f8dbf0d1e326c31b4c978c5e325c318515789aa4b0425f4ccb8e621ccc24d8ccb22ae367a85bc939216e24ea91ecca9195e47ba73fcca5195647ba85fca89217d2f3e3a38e4d179d35ee2c6873a98b30edc62c4e798bf239e293ed27d0e85412624a9048a54b4a943a151d5a3aa0dea6a7c7451b32353a6b5cd6b1af543d68cc90f4a1ff11fc87f4c2d985a39fa62ccc7318b139e66d187449f83185c7e050438e32410a8d5d1ab0e553bbe6d78eee9e8f3d1c3a14bdf8bae2f7a7f3c2731fcd2fd65fa87429b83370439751afa37e46ba66cc58f19b1491e923874498bf42ec2734daf89b642ea6dccdc71b71455e6609156a2d7254c6b7512d8e5600f482951f38e660fec2558477202149f6332927c9f4747ac89a8fa29e4748c482683f30151302e8068fbd18163c8a8a9d1531ece47ca6b5d02d1a4a35ac89688d8a49f343c66652c1877a4b026e7c72d0bf24892960d2c10e59345e54e8d169993332439a512d9d7a33528d8c73b152a46c2846d0d90e7533f639a81a71fb9412676e8de69b07412c6c1904919f938ee39889e122fa411c788922097a72f4c71d52d180da4b42619c7331d4e1cc4967872d1a4601ac038872b071a3a2c89192e9186641bc84690aa9f8b3eb47e24ee99bee09fc8cf4fcb8e560ed47458c551d323f2a784c0f5027a058a7f5c72d0bee431276ec4e5217532c665888bea3c337dc8f08de2a37f138485d4d179a2e48628cac5c30b9a465287cd0f90e8d3f063028621234532468828c911e3e1ccc0d08ff698833fcc6209086986f3b8c61b8fe2978b1c1c8924e7f8e7a30d473f8bc51f82088c1138748a0b715647b34fa78b863e9a8f8c73d158247c289bc0fb00d600ac89b81689e4b1d0c3a38c770b86181474f86ad1c961a3c8034fa78e5a439c8a88d970e56348c1c690db0f763fba75ec8bf219e22f28fac73501ca0cfc71951fb80ba47ea969d2191abd440e398913522063aac9694c0f8e56118c87e51ab83ca01b47dd521995162a0c55092189f8701b47e150bf953e2a7477a8a829b0f2dcc94990df0e3e361a752c2891d49305e39685f70b120e5479e4c899912473277ec5f31971425e5ce9292a37b37dc13d91bc9c931cc43a1833705be0c0c18090511de23d3474482b50562095c7248ccca1771d0c85d909723c21d1419b87471d5a4b3c3968445092a405c75b85131d4e3bf48ac8c170e560e3485f91ab1a464ba474550bfa59e1cb43a184452176425c8f08745066e1d1c24a8c170e560e3475690171d6e3bf475391590a2637dc25a872f1d1642fc974816b1ebe19e482c8dcc982f3ab480b8eb700d605ac07d872ea12f42ec3a192cf212e1d1c19b8f7ca12f3ab43968445092a405c8888eb7212e467c3978c170e55425e7568445092a405c75b911102c932e62e58eba9c53459c909872aa1773ab4967872d2176111424a8efca1774b3c39684451d5a1cc485d8e29092a405a714c7431c521cbc65c873b096a12dc8289097259e1cb42228c0f23c246948fa8ebc981f1d0c714872f19721cec25a9051212e4b3c3a291f51bee19e46f151f59d6e144c3968445200a469430292e902d603ec8fa52e99d4e01c47a19057221138a682892cf0e5a11147568e290e8a4ba475385390a263adc8d58f4320ae37446078e66a5d34b3c39684451d5a125480b4e29a3c24b3c39684451d5a38a424a90169c533adc8888164a1771cc43a192cf0e5a1d1c16f844521753ab6756872ea0a31d0c1279050a1771d0c7ed8f4d217638a439d52d59bee36643818dd09d5b14ec2a08ead259e4b543a192e901fa14fc39680fb0e560e3433a9235091a3e9c3a2867909b61cc43398f251f9e396c1e38f0b0e6637cc27c90ed0676416c7e94f25a5d214fc75692cf0e5a14ec2a092d50e8603f407d872b071a19d491a848d1f4e19e426d87311bee3c9420991bea0b733b482d8edca37f1d146e681651b32438a792d2cf0e5a03ec395838d0cf21d0c74581650be637dc79287449dcb3b943994fa78e8a19e43968d2302b244440388e8b1bee17cc6e692231bc636640df90ed0e6619cc891910f20414b4e9698ccca5d34b543a184db0e623ab4967872d0a8214ec33c867525d237dc2f98fa71a4601ac395838d1d16059c3a28f258276) (q (ReplayFast.packedGroup 6 0x468288ed11d17d9468e96791a298934b3c6245123a2462fb26eed1d11bb943468688beca1db43b45f65101a2022fb285ad2cf2169439e8738bec9e37474478d4f69a3a23da27bad1d11ee93c4e8e88f129e2347447884dcba3a2372a63dd2cf18f53cf69678f3c9ea33d445f64f1f9e3e2fb26a2cd1f17d9396e9678e5a9c97392c5f64e3d9c7a2fb2723ce4717d939167228bec9c374b3c70d4e039c062fb26f0cde117d937ee6fd8bec9b4b0e2c5f64e63870e2fb2802d2cf20093fbe9678fee9dff110c5f65119872a2fb26d6cdad17d93abe2f98bec9a1f17bc5f64f6b8bee2fb27d3c5f117d942ce2fc8beca22b1eb45f64dff871a2fb2979c42117d934c61df8bec98430f2c5f6509f88722fb27e5c7bb17d939462208beca38f11145f64e2f88322fb2821c3b717d940061d88beca02b0f1c5f64bdf876a2fb26f3c3bb17d93cae1e28beca0c70ffc5f64fa387f22fb28f8c40517d947ae20b8bec9e1f10045f650bd87f62fb2745d2cf1d153f469678fd0a4bf4b3c7e74fcda59e3f326d1cda317d9484e15a900897df00ac92d90489c5341342e88f4ca33f4b3c8cf50499af634a28d7c6770e7935c67258bec9e734b3c79c8beca38b2fb468c8395238935fe5f685f91afe35c276ec67517da10fc76e91af209238a424a854f1d4e2fbc852922a97df2fb471491af20921d1421f8edd092a153c19d87471d6e059a714cbed259e41243a28e29087e3b7424a854f1d4e2fbc397923501f603f407a872b071a451424684f124262fc419d873b0e8e00c428b8eb70e62497c85e5213a59e1cbc07d872b242619e48f04e299c52175c3a14e2997da4b3c3978edd087e46bc33a874520923b4424a854f1d4e48ac0518e28a35f46bc6824f8ba3a22b0439e913523322adc7c58f0f23d640bc692894312b625cc95589cf1f3e3e6478190bf23e23e8c8318f2b258d41861b8906107ed46be5f6843f235e379c824833b0e8e144c28b8edd17be3b443a183450bae2fc439d851d092a405439780312002410c71786790d2649fc6fb91c69c5f2fb4397843f235e379c824833b0e8e145c3988edd17de3b443a185d717e21cec0188495202a14742898bdf2002410c717811120b23d7a821cbed259e1ccc39892c1027641247688743068a175c5f8873b06761d1c6d6908f0e7a475c6268e711ffa34dc735869f20861c6c08c8ccf0cf21a5c72886351bee027c7908d291f9540069678bed2092379c21f8edd1da21d0c1a285d717e21cec39780312582423c39e91af06761d1c28b873117de400484f8fff1842041c6988ffd056e4bcc6ff871b1bee18d25efcbed1dba41246f3843f1da21d0c2eb8faf08c23a4a6f3c4950e5e379c5f6843f0d262f7c7244de797da1cbc76e8de70cee1cf421f854f220a4b0488a86790cea42cc5ef90551c6e4a649158ef920b2415c7968d751dd209ec7d38f6b0e5603ec68750b397be39c292fd25f0e65488e9678bed21124a649118df72166391288acbed20924b3c5f6872f258210fc8d7910524560294053908f0e7a2f7c88a8eaf1a521cac77492989d5f2fb421f8e48a22b496c7244bef97da126489c8de6a4ff19d46e651bb8cea378a73bc3430ba21d0a645d2cf191530c60b38fd318623ecc0c68ff89fd74b3c7f54e598e5e3ab489c8e711cb239da5e8cdf71b321c0c7425079868a03949154dff9bfe41e46e64feb8b163faa8a0c0e5245549be9678bed1a463d0c9378feea3a34b3c46b4beda59e1cb25dfcbbf17da47426b9c731034204ec6b94e2da09a175c05452eb8cb611847494cf1805a02b28e3c5d7238d311e6238746994f06849154ca98e8632a4653869d1bad309e6d586af1fb530a6614868b1dad41be4c18d7ca0071ab476252879d521d847855145a28a1cb2824d0490e6939de6dc873aa02f405c756854ea3db1c1c8924e818e6a068c19d8fdc9dab0d146e452d396e632b48fc90a125a52f060568781016136ee3178db11b7549ce9398744a37b1d1418283371fa530867ff8c211a6544f67a1913c9e5745a476d4d2b9a5602a2758c1451d6146a64a9895a996732cc6f94fe1893212547f051e7a5824b3c3968d230776479a75fc5d7187d403e3a282cb1c11488e33c8675244637dc912522ba456074a7d3c5950e8a48c477c8de3051e18ba714ce290cf247828cbd197200948ae89c8fd49b4337dc6d04bfb8152378c7e98bfb181a42a2799c48d198e3cca72fc24f05ba0bfa605c72b1a321cf40ec8c0b1cbd487e0f2827b243d44e639786750e8a071489c922b1f4e19e47e94fa7838a070c75684991f4e1cc4796900f1d7e1cb27d3c499259e1cb480790570cee1cf422292991c9209ec7d68e2aa4571d1491586770e7a07140de81c31d5a3e9c8d48f2a9c9319e484491e10c5d46a6796873123523924828873b0e8e46f494c4fa7888a4b3c396522b838a38dc33b873ca27307142c6873b2352163439d858b0e7a1d1489c81c5037a070c7568499259e1cb4807922b245a3e9c395802f22a22f0471bce370e892f0607d8f2d20ae416485587310e663aac6ec8161178201dc76a4fa79d5a1cb48078745071a19e4339868d1fa63cb482c8fa70e623d7c6768df30e660c1409d87471b1e3f047404fa78e5a0e343398679091a403c2228f2d21561ccc6f990db09e23e9c8f68ef91cb548ae967872d038a) (ReplayFast.packedGroup 6 0x29c7648dff0e5630ec6948dba987736c425e84bb096e34f43a1869d0d3e1a643a28ff50cf23be2764d25f0cf23be27fad2831f5e2fc47fa873a989f3a2c62786931c953fd6397908f0e7a42e490e8e8b0f7a123495b8f610e6604ec772521d9bfe1cac03580fb1a3940466fe8d3d096e3ff43a186990e8a1a7c34e8db1250612f425784bb0e6240441a2833b17e21d1c39d908f1b5a1cf43978031243a48b463092811bb2126407d8e551975404680887311bfa34f425b8ffd1b624a0c62091050e861a6434f84bd095e12ec8ad8db50e8e14b42978edd0e8e1cc47ee8ff51d9242246d64ff589321d1c1fb8ff5187632ec34591871c8940463988dfd1a7a12dc7fe8db1250631043a186990e8a1a7c34e84bd095e1ccc291851f0a421d1c19d8db50cb64a0c19d87330e6236f48088f0f1d9248741fb8c3b244537f66d884b7250634f43a186990e8a1a7c34e84bd0d921b1c6fe87311c02465c6da8d629bfb34f43a186c918821a643a2869f0d3a36c425b9283097a12bc6fe90990e8e0cec25d84bd1b6212dc69e87430d3a1a7c34c8c410d9237f43999283220a3b743a284af1b6a3f7424c8c8f0d6648dc94c4c8f8e664a0c6de90111e3e323c83c863523d632ca84cc6ab0d5a35326fec4c7250636ac8828edd027637f484c918e9bfb4a0c2638dab220a04ec7358745068a0cec5f887470e76423c38d873d0c6a37dc85c8fad061a19e46e64c419b6212dc9418d3d0e861a643a284bd095e31046fe87331fb236ac36491970e6204ec7358cff06762fc43a3873b211e1cf485c923f04e60c3433c8dcc99ff36c425b9283097a34f43a186991bfa1ccc7ec91970e6236ac620813b1dba42648c751978d5e456c3a34fd99a7a1d0c2eb8d3d096e3ff47ec84bd1b6237f439992830e861a648ad868b1dad3f666208db1096e4a0c69e87430d321d1434f84bd095e12ec6cc8db5068a0cec3a385d71b5a3ff47ec91971bee19e46e65197a32e33fc8684db59b6a1d126fecdb1096e34f43a186990e8a1a7c34e84bd095e37f48dd901b1b6b36d496a873d2232497a80dc7451b324a0c3a1833b0e8e406c27e90051bee19e46e651bb8e8a1d0c94191bb0bae3bea8ddc74323763ff465b865b21a932de941915b1dae32dc6de90ed0a1546ee2e492370cf246ea6fed2830e8637f48e7915b0e8e1aac3568dbd1e3e142a77dc33b1f5e36f4876850aa39f1d146cc84fd200a37dc33c8dcc9bfb1d0c3638745250637f480d928d239d37f66fe90d50d663c7a8e7d2d5239e47346d090d2988336c425b92831a7a1d0c34c87450d3e12f42578c411df63d14399901b1c261d1c802833b25a93bee3a192831df61ccc0d18f351dc21c5c3a34efb8e864a0c70990051bfa37dc0c886791b99384e78790bd1e3e384c3568746988336c425b92831a7a1d0c34c869f0d3a12f42578c410e663bec0d38747203637f486a8ed71e3e32dc626501b8e661d146cc901b217a3c7c2e48c9b24be42bc88c83451c6e1cf264dc7451b3237dc33c8dcca0373a2c243901a9df71ccc3988efb1d920f6c9338c9b239931066d884b7250634f43a1869f097a12bc0d181a10e8e1cc477d8c4107ae3b241ed8c9f23be398c6d28fa89a7b34f465c90191b6212dc94184af1db241e433a87449db337fc395806b04b6039488292391b5602a4059817d0efe3bea69ecd3d1b6212f492f8ed921661d1276cd25f0cf23be265ccd3d1b6212f465c925f1db21d1433c8ef89db336c425e8cb90e0a497a65ccd3d203232e434c8ed89973446439e8d3d203219e482a50199a7a406485987450cf23be280ccdb120321a7c69e8cb90e7643ec3975019897a36c480c8745211e1cf469e8e3724221b5c8268c1d2012467c81e82cd216140f6888872b207a1ccc644925b0e5d48466d88d3d233e18bc908872b21b235ec39d92a105721cba908c62f1d7635ec39d8d010e5d40f6185903d19a140663838f7c9a7b36c425b8e5325071cd424a8d8a9e9f0d141a187431d7f3dac75f4cd799ae1d1289fc743049e4a9466652b79d1613c4246515b9c72423c39e4d938676069c9154e559bfe1caa67fce5118ee33fa71dc4af18fe373e7d98e90a0cf1d0c3329066a3631cec5ce87450e7a2b0491691b0a3971a448e552cfa59e373a8cbd2cf232d4516967914497db0e345f64c9199222fb2792cf2517d932c66588bec9e433c845f64fc1a59e3f028f9d1f317d946569679194a3a3474471d50cfa19e2fb2747ce8f17d947f68fe8beca42b4b3c90a4efd9dfa2fb262ccc5917d932269678c88a21344245f652e9a5d22fb25e3d1d1178d4576967915c9cc347447308beca59b2fb48e892cc9edf47447b74ee59dca2fb275ecebd17d9305e9678c169cf339e45f650f7a3a243da963d1d1258d359e8e88d669a4b47446924d6ba3a235aa933d26717d9347668e8beca11f4b3c8475261a3a24982611cc2317d949169228bec9aeb35d45f65225a59e4892689cbed23a2344a6a6cd4d17d948de96792369f733ee45f650b1a1622fb26f4cde917d9426e84d8beca18b4b3c86251dfa59e477a61ecc3d17d947fe96791fe9ac7358c5f64e9d9d3a2fb28c4d2cf2311436e96790da9a3f347c5f651d9a3b22fb28e6d2cf23993f3e9678fcea1cb43945f65177a2ee2fb2851d0a317d9462e8c58beca21b4b3c88651a1a59e))) (q (q (ReplayFast.packedGroup 6 0x22948be902d1a4a34249538733224e25dc6be89d91c1e38844a1918b19aa4b1c4ae89732556275478c8e1f19f63e3c7088f7f0e8e04f433b873d198632f46628a7d22aa2a2c39d8a951ab22a849168cd1226a41746eb8623256b439c7e8505d8cee2b044c18ead237e28fc4e39275219a4172625c733238e386c24a86710ce63a0c8798a0713c2260c8f78edd114a1cc48be902d1a4a3424953912712ee35f44ec8e0f1c42250c8c58cd5258e25744b992ab13aa3c6470f8cfb1f1e38447bf8743202e2dcc2468df3256e13c423b865b1fa242847578d5f1cfa1acc6618cbd198a333c6fd8a7d22aa18ac31186171896271c5458a95166641d45938d77219a35645508ead19f228fc4a992b49cfb1ccc893918b1dba229474186730ce247bc4c18e7d1ff63ab48df86270c2a28fc4e3895316662c9c7b750f38e8637fc86d8cf521e530ce24a86750e8a36bc39891c71d061d0c80b8ea70ce619c485d872b1bfe30cc67a87331a0a1cec8aa8719197a1d1c92483051f7d33d66ff90db0d664b9285dc06b01f605aa619c6770e7a3a0c93e873b243a1d0c8e386730ce21254682873321b643ce2e18ffb0cb64b92682c6770e7a487433a8745217248b424a8daf238e405c75386731a0a3f14776910f091a48d423290f31d6a497c7578c329f8b1cc4185830d1f893b463988743006200ac926873b0e5645542e88dff210232fc6699249091a37cc63287331d3204ec6918c2302c9341627984f5091a43cc7455173891a13dc7454fa18e760764016822504b2393a95acf1113063db495589cf1f3e3e647818a89256a3e6c8238f1d208a3c4c73f90aca4434b1c9104eb59b5e3ad40b14e0d86023a126c0cd811c1a3e825f6cfd717da48c4859925e9e5b01ac07d90c902ee058a777cd991d0937863118c489b5f36bc6f091c71dde1d1c19d86750cf23cb2712d17d25993cb624a90171e5a3f4a962c0872589415e82b8e24a58b3eb4743825704f64b12732c27b1cc933c612e8cf09b17471c6c54e83892a3a0c8e3901722e634147be91c7202e0cdc768874721761b7436f8cf49a0b163439d858b0e7a341475391c7066e3b443a391bf1b5e144c75b81650e5e456469192e9250545ce74191730e8e35ec6e391e124b61cba8f0d1c723c2405a6bdcd7b1d06471c80b91730e8e3adc8048e490db6174439d8e5f23c31a5c33c871d23c218ca72fc62325424444395919f02c939263a391c71c92163439d92a10e563f0431a8df7253139268e38e489af7471c8268d7b1c9145ce7be8e83238e405c75391731cbe335c6fb90b31d4636a4398873305be144c17f9171209a095c6bd8ccd0c62415c7524cd7a2e619dc39e8f7d1d06471c80b911119ae47a47ed82ff21b244ea8f4d1c705b60b7c3988f2d23d249641904cd7a2e619dc39e8e5f1efa471c80b86751d4e1e64139827b19ae333439882df22e145ce8b98df71a7545ce33a86770e7a471c80b8ea71d4645cc39882df218e1cba69dc6751d0619dc39e8f7d238e405c753867919ae34bc3988d3b05be3d3486c873b05721cba69ecbe71c453a0e33a8745068219dc39e867920a9362e24c91391b1547a6794919f0e5603e48f4816a9b3336647418744a50748747454db18f7a36c425e908f0e7a12dc9418d3d0e861a643a2869f0d3a12bc6458ec906762fc43a3873b217236847fe924123ae42646b98273061a49fa6d0c4bb095e12f46d884b71a7a1d0c34f86990e8a36846458ec925062fc439d8c4f211e1cf485c833b0e8e37940e08faf0d3a4a047fa872f1b72326c90e922d0222056c7458cb3091a4b7c7724ec99b6212f4847873d1a7a1d0c34c87451d9248e4332873b243a1cba91ccd3d0e8612dc25e8db10d321d149418da11d9237fc39592391a32423c39e8e3719161a7c7fe8dab21a61ccc8ad830d0e8e34b46b992172355434e33c8ef921a64732645cdb1097a423c39e84b71a7a1d0c34c87450d3e1a7425784bb0d921b4c2e8873b19163b2490e872e9917174439d908f0e7a42e4941833b0e8e322c7f8925f1d16188c8738e970e6619fc09d910b1dc93fc639e85d10e7648743974c8b8ba21cec847873d191648743974c8ba4be322c3118ff11d2e33047994de59b6212f4847873d202212dc9418d3d0e861a643a2869f0d3a12bc25d8de50d921b4c2e185d122a21cec39590b9245e37fc8cf8ee91c5a322c76490db0c46017419d87331d2e1d1c33c867f1b9a0c348138f331fe137966d884bd1b42404469e87430d321d1434f869d096e12bc25d8de5210e3fd4627d28317e21cec19d8747211e1cf43a187310d5e4904397921d189e32ec7f85087a5061d145f8873b245e423c39e90b906761d1c7d7908719364094670902704e60c3493fc67924fd40963a38dad0e86333c7258db70d5a401c3478ffc9937353486a8c77193642ba843d28317e21cec19d8747211e1cf43a18731210e4904627921d0e5d379680884bd1b6234f43a186990e8a36847648dff0e5601ac91c8c01016202a484786791df2379475d902517f2302c39d4da19b6212dc9418d3d0e861a643a284bd068a368433c8de2a02334f43a185d71b6212dc9418d3d0e861a643a290111882441425d84bd0d3a1a7c7fa91411b6212dc9418d3d0e861a643a290111dba310488284bb097a1a7434f8dfd1ffa3fd47ea8dc7014a) (ReplayFast.packedGroup 6 0x39447a7505d92b625744a8909d258d4a461a18742a56f16346b84d518936354267ccef923b23f3a67dcdb1138d440e6cc8e36a36f05b48db50c19a3243027bfc6750e8a0d148444ef592ee35f284ccc9d1d1538163568e0521313c4e7ce8f131e3935466d884be97b32f645e68e229ab335646a88ef5151545060d3914099eb3c7c74552d3994a4b4a682c6750e8946568739195240a454439550179a4601ac8dace551d1539be6cf84610cfe39ba910cf191f12277c4e8909d24413906720917d0e61480690091b49a1327840bc89de9b5f19dc39e4ed184e60c346794edd98661cd28a4c0a9229202aa7a1cdc7249a199480580a90156301c7a1519d9b3244148e95157a462329a808c49b2022455a8bdc02922f646740554e258e6227847124c1b93c24b325f2cbe5183537560158dd49b0f017403d90c898671cbc6198db11b0e492c3954d879b0e19dc39e8edd0cea1d1474187431da2455439d921d217248b454a8b6b130619cc33891ef114a12546d7873122fa40b46928d09254e30cc6d889c713ae3e3c4f08e0f1f0a250c8e38b8d202e2e745b98d050e66281c8c591270a26436c67a8e2119aa25dc3a38ef319ce170c7bf92c71afa40ac881895d13a6357c78c8e1f19f633e46a89199256e058491a8df30cb64a4482e8ffca56f471c86d8c6f18ee49946738495202e144c3a3912723163b7433a87451b5e1cc48be88a50cee2b0439e86730ce247bc33c89831a463d0c95b8e0720ae4924599833b12a64a4451f92609b0f19d43a28e830e863b448aa873b186636c44e386730ce247bc76e88a5092a36bc398917d205a34944a189e11306361a768cc331b62271c339867123de3b7445284950cea1d146d7873122fa40b4692894313c2260c768873b2416361e6c3872b1a0a1ccc866918b12ba33549634d87986636c4925520b986636c4905924b0e55482e33a8745092a36bc3988c331b62471c9058ea90e6619dc39e8ed10e764874741874321b6170c24a86750e8a36bc4f089830ce619c48f78edd114a1cc48be902d1a4a34249538c331b62271c4eb8e0f238e482c7548a071c421ccc89389771afa274c78c8e1f19f633e48cc8ed1152a3e3c7c28f7f1aa2250c8c58cd5258e257480b85130e8e2e747418b8d0cee1cf439d922d1b0e487485c868b0e86436c67a8ce71ffa440c82e929125c9482e33a8b9d0ce61d147418b8d092a471c80b86770e7a3b4439d922d1b0e3b7490e90b9152a1a2c4c1867123de22946d7873122fa40b46928d09254e30cc6d889c713ae3e3c4f08e0f1f0a250c3a1923501ea03ec905872b12ee34146be8733140e274c8c585131be6436c67a8e211e3233543a3929119ce170c7fe8f7f1c3e4b1c6ab910319f633e44ae919920b93b46346868b130619cc33891ef1dba229424a86750e8a36bc398917d205a349468492a7186636c44e389d71f1e27847078f851d06471c80b8ed112862e343a186770e7a2e745b986790ba2319c7dd923501fa03d407d848d24161cac88789771afa274c78c8f811efe334c67691f9197a32fc7af8ffd1f6e416475690b9147e254c8bc895b151625cc6ac92ab139e3e7c7c192751a0a1ccc86692b71e06348c6438f5b184a1d1a7adc73d0e3e3d6c81182071f5a2f0459992d69a0b125433a87451b5e1cc409d8d0499a712346698df318ca1ccc74c813b1a4605927ddc6750e8a3a0c3a185d118ce1a3434589830ce619c48f78edd114a12546d7873122fa40b46928d09254e30cc6d889c713ae3e3c4f08e0f1f0a471c80b8943171a19dc560873d173a3aa43998a072316449c28985111c4233544bb87471efe4b1c6be895d13a6433478c8e1f19f633e48cc8a8d1ab23eec86d8cf519b2339c7fe8ead147e254c7819045217e3c748238f9b19ee3ddc84090ff197e49242464f77a45a42e46c391031eed3eee925872a98cf12548e3901718ce1a343458c331b6219c433986750e8a3a0c6d78ed10cee1cf468c8dff243a1cac03580fb1f764b8c75a81e918d61ccc7da85111c8930ce24a86710ce619d43a28e83238e405c6d78ed10e621d0c33b873d186604ec39985110a1e43cc395806b01f63adc68c8d1d1f761cec0f491550ba216343328fb51fca31ac7224eb7892a19c433991c70cea1d147418daf0e6230cc09d873321e61cac07d8edd00d6281c4f0898323de22948be902d1a4a3424953912712ee35f44ec8e0f1c42250c8c58cd5258e25744b992ab13aa3c6470f8cfb1f1e38447bf8b8d173a405c75b8ef320561d1c09e813f1d4e3b443a1867715821cf45b98e1b1896330c6698d9f18ba254c4e38d7723a23da48668f9119ee33e485f8ab523322a3455c8d851ab23e3487a8c8d1cb228fc78d90df22aa16349648a93245a48a494b8d86a5934b24395873116e6412c7ca8f791abe361c5b492bf05aa0b5c020803d1d9a389c5e08e9b166618c41468b251b053de67bc8d80a1bf45f4452873b152a48b485c90df230a46246af50f58e7a17448fb873b152a312491690b90c4e2ccc87a4cc38cea1d147418b8d173a12548e3901718663adc779902b1b5e1cc409d87330e8619cc5b98cad0cb642846af8cc31ff639f495a4cc396e619d43a28e83171a2e7424a91c7202e30cc75b8ef3205619cc65690a11abe1d0c32d8ced1b5e1cc409d8a0713c2260c33891ef1dba)) (q (ReplayFast.packedGroup 6 0x388c5f3818a98e33094749524f986648c48a34d7584e635d49275017891633cc6fb925ea37f01fc06d80aa9b17362c61987349b17362c8df9231202e31c463a8c791e1e4b048ae4f0fa37e03946878c7118f248c463a8d8b202e45746918f0f0e8649843958e5324160b7c6748e8919e21cec68792311c523aea905cf0f0e86362c8df9231202e19dc39e8ce918e231d463c874724160394687915d1efa498469192db0e56492439d520b9b1646fc918901718e231d463c92c122b94b6e6388c791a1e4b6a787d1bf01ca46fc787873b0ba248c42c68c969a3b31c463a8c7922ba386c6918d1c9e1f405c8df872f1b1619dc39e8f0f18ea482c8c08d23248a34749025181a37e48c46c58c7118ea31e48ae520ba37e48c43978d8b241603ec39551bf9b163c3c80b8ce91a1e46fc930872b23021cec80b8d8b1a1e49843958f0f237e33a43978dd5005639b4750904d238e348c6008ccd04ae1d0c84c8e031ab61d1c19d81a71fc2446c317867322aa38bc332920d198a32f42308df29c0719d43a251c7a38e19d43a251c798ea362c638901718f245746748f0f1a1e46fc39792610e5600ac73686770e7a471c3a192c5049e3a1c70151c798ea362c6388c7922ba471c6ad91470e8d356e67490171b163c3c68791bf0e5e49843958dd518e231e46db8d5aa4c33cac930511b80563a8488d509998661cd26c5cd8b18661cd26c5c6730e66068480b8d8b0e563cac6ff90991a0a48c4619914718e231e483c87471b6e463c6878e770e7648bc76e8ce922921ccc0d08d0520f230cc80b8d8b0e563cac6ff90992462463c6878c7118f2451c3a38db71cee1cec7f78fdf093211948da874319d2413412a8ddb0c6e05347728693091a48343558f609b17405c6c58f2b1bfe426491887331a0a30cc0d08c7118f2451c83c87471dba36dc687923a9b171ccc6828c33034241e46878edd1b1648c491d91471e75362e39981a11a0a41e476e8d0f1b1646d43a186770e7a33a46388c79194241342e88e6d0e7607646e187471b6e18cc2ca8e4f1bde307c1858fad1a4601b47438091200a30145f0906d0e5d2f8639981a102963b945f0818a9f5b19dc39e81d919d202b47d6827b1f85307e8da87430e66068468290791942174482686770e7a1cec0ec8d8b1a1e31c463c8dc30e8e36dc31985951c9e37bc60f8ce91dba39b406d9111015a3eb4041827b20d24af48f892051a3247145ee8c2aa57b1ccc95e901f19a204ac61651119a1e44426e1c6770e7a46d43a187330342341483c8ca10ba21cec0ec8ce91dba362c8268e6d1a1e44443998d0518663a0418280db0e76068483c8edd1a1e19dc39e8ce918e231e40568fad010609ec8348dc31b6e18cc2ca8e4f1bde307c5f491f1240a34648e28bdd22552fa695e901f19a22fa46164dc38e7619dc39e8d0519d21ccc0d090791dba02b47d6827b20d20cec1828d0f202e31c463a8dc31e7a3f442ca90cf1c9e399c80f8be502ea36526e1c73b0cee1cf46828ce90e66068483c8edd015a3eb413d906906760c146878c7118f234648e28bdd2256370c6c88fe902ea05fc60a920e99431ccc0d08d0520f2343c6c58c33236a405c33b873d19d231c463a8c791b5a1d1c182833b228e3a0407180db1942348c31a862f1b863ce46c885951fd234646d58beb241a371c2c6873b03b2393c7de8ddf177e376a650cd0f200a328431a4edd9a1e46d43a190171ca2175c8df8ca10c69426684c925e9b1700ac397512b985616543194c2b9bde30ac895523b99d248c48ab8e770e7648bc91d51bfa582394480251b58e6646d48df8e5320ad46fe6198734a36b405c8da8e530e6a46fc6c551b58e6646d433a87451dba44e48c79231202e464c687919f0e560c143a3872f18e231e46878bef22e9464e76e87330cea1d140d09078a36b19d433b8e370e79405e682901718661cd41a191b50e663c3c8c986f324de3ecc871914b1f4d49be9378df725313e9e3998f0f0cf23e9c88651938e8e46d439990171866464c918920b0e56492c3974fa79bee3e9c6f151b5a02e30cc39a8343250e329c785872b2462348c6ff91b5193a497a8dacc330e6a405c1a18ea91e16329c91891b4a34b37dc13b8ebaa02f30cc80b8733234a1d1c97292311a1e44447854e8585960c2c7424e5b9c1a33426adc5d10b1a18da7b8c5d71ca236b268bcf1d150e3e7468b51a598661cd480b8733034204ec3a186770e7a3aa49438f0b246a1cac6918dff18661cd43998c7118ea31e433a8e391a1e36dc937925f1946433c91890211fbe1264339848d1ec21aac33f8ec4a02f405c682526f82ca059c69187611caa3fba80bd0170e8e49bc3a152eda5da1d1a937cc7118f236dc6878c330e6a1bcc787926f02ca438c8829079234a48c47288f70a34b31c463c8db71a1e19dc39e91a51ab6396a7b8cc330e6a41e433b873d19d248ac73b873b21723dc2937cce918e201ac72a926e9cb731c463c8db71a1e3c3c6748c751b5a457472d91a5209a175c691872b0e7600b48d952ed8a464bb2972d1910cea1d1280bcd0518664644918920b0e56405c07d872e9c1b0b2c706520b9e1e343c72d51b59a461d848da5017986646449188f0f202e058273bce770b1a18da930cdff1c0d49269628cf0a0af30cc0d08fdc9c0f3c3c7f75181805a48ee91d91809e9f) (ReplayFast.packedGroup 6 0x487e8de83430e5e1cac01580fb00d642ec90f8e23015a2f9c604925b19a13ec67d890f0a2cb308482191651ef53ec68de87431a0a0d0c3978fb10cea1ef487d873b0ce63094657872b2176467433c8fd2995f30cc8de87431a0a1cbc3de834321f61cec6128c71195e34443398fb1220a37fc94d87330cf24a6492b8e351fa647946fb818d18a642ec61391db223a36fa828d1bd0e860d1c33c86750cee1d1439e82771bc543c68de87430cea1d141a190f10cf219dc39e82771bc543c68de87430e6219d43a283430e5e19e433986770f7a1cf487890fb20a21cec6128ed10e664a6c395929f1bc6487c85d8c0d233a453c8b88ccc9da346f433b873d0cf21d141a18d8b1da2455c7328ccd19c23972878d1bd0e5e1d0c33b873d0cf21d141a187310e8e0b7c8788e891c1645746d38ef0a2bb1d14180915ca1e346f439e8745068634ba7a0c4d71e8d499e399852324cd41766b3905ca1cf30cc52051bd98661cd295bc72b1bfe3d642318e98a4df3ecc63f926f246a4ada7c4cf892572273a976c7471b16180437992ed0e6145d672591f70b9a343c8ba526b8e8647dc93e858d1dfa49ac3184fd181f630fc3954e47a3da3f4a95bc4f71ce9397672e92b6a3cb47943a24c5998ee3162928cf8122f14a8695092509ceb1ef424650e1861a44f2741ceaf1f55496e7f38ccca49b4934691925b1d0637fc39591670e5d3a0e92d8e83249a438473a8e4724623f448de872b21ca36b465186df0ce6439a8ded24d1a46496c8b3872ea4b7438472392311d0639d486c873b249a308479590430e5645d4016925a9d0742cc6fb8d051d061cd41a186791bc5435633f90d4a49b49348708e472462436439d8fcf243a1cba873d0e11c8e48c486c873b1a0a3a0c39a83430da2170c2e6867721ce19d439e873322ba46f485c830b061a44f47a0867121e23aa47af872ea1e34384723923121b21cec39890f11e7e40a2878d0f10e5e00c415c8f5f1bd549366828e830e6a0d0c6fb9298a093497c86c921d0e7539d63a38e75216637dc68283370cf2378a92dc72f24b6412273ac7470cea46f63978d05066e391c91890e10cf23f4c6f191bd06060c0439990d90cee1cec39e82b91cea09ec12e82ff1b560b6c16e82df1ebe334466687311a3a338c0a48ce11d26059c8fb865b1b62135c3754e479d061cd472383432499391e3978e472152492c39550a99a0a42a439d8daf1d061cbc8aa8e330ba2420465f8f7d1c8e1ef433a8fd70cee19cc39e867925324a6c8ae8e65181a1ccc89e818d0616093c0b38c53023a2fea6d7d0e11ca243646fb9298a15342a46fb90b30cf2378a854c72f1bfe42a472891e71f9d42a615c803104ba2fea926c6750e892fee17f86750cf22fea7becf7d1f633a0c39a834324554a7e8ae87449c673a0c39a8d0506863f5c33084991b8e199432d86750e7638cc94f8fb1249a0974038872b05fe42a494d8733061a38dc6d74e339d061cd48708d0506863f5c7ea86750cb6441433084991c8e3afc39e915d1b3238cc399929b23a63a443954e339b323414741873506863f548828e33185141de33890769c8f1cbc74187351c8e36c46828fd5220a19d47a8904d04ba1cec33991550cca19c492b925d20ee36cc79686eaa4bb36c46828cad197a41c4375919124b93d4639a8fd51ea2463c3988ccb1aa21cca665d18f0e62135c7a887351b6234147ea91051fae12647198ccb0e5611946ff8673097e331c92b91a6999742ec0c68e371b5d354626b8db11a0a3544232846108ce332c3958bcf0e8e454482f8d9ea31f1cd46828fd5220a3f5c24c918f23221ccc683872b217600ac8db4d0788ca37fc339848d198e495c6834e47868634128b2cfcb22c9330634b8cc11d254386682834121113e8e7d190630e8e43847234e4fa402393a748ce9102cd4ab619c90889e5b3d14915529b9bfe4a6a8cad2c12449381e70391949b0f271c85b8c331482254c3978ebd114a2a5439d92cd13c2277c6c38f2d1ad542de8be92ef0e6146a66b6902f1a4a35bc95389d71c323e4c4bb8d7d13a63e1c71091791ab22e749498b330e62277c9778f1919aa4b3470f8d67235242dc93a90f7255a46c2929c61b0c463f446f08d8b1946494a8aecc330e6a0d0c71b529b9be6118c7494ccb834e44146198e3506761cbc91a846519961cac015806b0cea05ac33b901d22aa1cf42ca873b1c6e388c5ec81d9245a0c041818be7253633427f5cc691f96419a88cd1191fd5400e3a38ccf1b6e400a76acc331daa1cd2927d0a723f930fe6ff90da9d7f394475f4f6b9ed630fa90ed119243a1cf279ecf3d0676069c23086770e7a493c8ae80e518fa38c46c592eb1d26122c9068de19bc247da906d20d202e1acc3998dfb24be3a2c7578f1ea02f118419d83050cf23a4c80b926d096241d279ec33b0cee1cf4927915d01ca19e42458e791e79407623084891e1d38c6232872b0e5e119c23082df1c621cec15c825d05fd38c677e85d122aa16348d286311c62393480e92d11af131f6397833b034e1194395802b08ce48d43a182df18fa1cec2c68f0d1ffe37046e38cef060239bc74b4f0d86761cbc3a182df18fa1cec91a81a708c2119439586770e7a12647868c711b2a0c0c18092c51d0d457661991469e1f1a5c32d8e929d0f0b7c395802b20a23bc4743811b22c2)))) (q (q (ReplayFast.packedGroup 6 0x1cac39e802b00d603ec85d8fb31f4235347578e832182497a7d0c747249a3a7c7d08f071ac935363398d4c9f431d1c9268e9f1e4a371c3328fa09b1f46f44e38747222e3ec44c19279249a1cbc91880e518d22ccc39d921d1b1e1ccc8288fcf0a463abc7928cf49b1f46f4397874701ca3ec4926923118d21cec90e8dad24f2363c7e78e8b1d5e42f427a84fd21f1363e8de90e71f6249345c692790e8e2fcc5ce9293220e363c33090ad1b8e03949188f6b0e7a1cbc6828c690e7648b485c80311666271c88b8983114a254c5048c390e62277c83592cd111644c4977809b22ea3a0c2ca8e4e987346f48738a091f6249345c692790e8e2fcc5ce9293220e363c33090ad1a0a03949188f6b0e7a31a439d90b90e5e00c454a8b331b5a271c88b8983114a254c84e917d027642ec96689e10d5e36242618f2518723abc75e8ccf19c235aa61cd1bd034204ec6e38f6b0e7a3414802862f0b2a1a3c61c90d122123a0c9008bfc97e746f407292310e5e42cc8244d8fa37a439c0728fb10e8e48c47b5873d0e5e34149268c690e7648b485c921d1666271c88b898324f22e344528953223e3fec74f873113c241446d58f45213a45f409d920321763f146c78bf30e56444c61f8a0922124b347e6929f252549e67d892791b2e48c4979924d222a308c3a3908d220d308e8de8c230e5e3ec46828d2321921cc47848d8b0cb633b493c8d972462446439e92f3249a0cec0d38c491ff636ac65e86790cea45c48aa8e090e76376c85c927a989346f419d85d123ee1cec6248675245a37dc72d50c9a37a3ec432d8ced24f2365c91891190e7a308c9798d231a0a493439786b5223e49f482685c30e76432401890b9245a423419d8de1218a37dc68790b322023834395928f19a234f485d4de1a37a0cec91886230c3637849028ce91c3647c465187331e6a0c1466f8bd3203e33446668c2f1812300a846c65b0e8e19fc9298e96a22b308c691872f222a459c39552f38e5e4874979908ca22b49e47d88d972462341488a87bd237a0cec83a8733060a19e433a8fd2a22b2f7c88a874722ea43ac3469252a1d72f7c3a39175249a36b488086931d3d365e7d892791a0a308c691924d0e5e365c8758ee70e56445480a8bdf24ca19d47958747220e439c8de89830f7a41d450487330e5e1cec0188c010152095474e89c7249a2e3445289530ce642b433b873d245a46a49708ecf03420c3491a8fbea0eb19cc94d4f2b98663ec468287bd1dce1cac3978d231b2e493471a91470e661cc4339929b1843196c88f4ee79a461cbc6119166a1d730cc7d8872f1a46365c6828c23249a199488f87311b1646443a390eb2202459c3955279a37a49e43988fb10e5e348c0728ee70e76199492685d1223d49e68de8fb10e5e348c0728ee70e7619946118d0520f20d149268d8b226e4504395874721d64402611d1bd1efe30cc3978c231a463ec4682924d096a12e493c873b243a30843a38f2b24623c8c71a87bd195241d483e4f2b8e5e3ec492684b524f21cec90e8f2b0e56341485d80fb1846410c88c873d03b242e45ec92451ce23714349904ea48b1cbc61190431a4641342e191f7015a491467490c51be23332610d1bd096a3ec4795872b0e5e308c8218c211a4649347618d8b1a1e1cc45fa8f47209a3c8c6e392a11d1d4146873872f0e6242747d8924d171a22944a98e610cea425a679c30519e53ec67d890509deb4a9c4eb8e0f1c423e045048f19224e3bd44e9529fa1662e72675c9530e5e39fc84e89df1f3e273c955897319d643da828c6750e893ec63a18fb10e8e19d48288301253e46ba828c7431f623bcc5c78b9d2056414494f91aea0a3439c8de872f0e8641447d887471c860cf487d8b33130643c48518d2522d64a9c7c78d9906060c143998a072316449c4bb8d7d13b238647c992610e5600ac07d806b217634ac7ed82dd0646342459291f905b64b4c9098cd119c63a4a969c257199a2f6433b873ca3f3439c549873b0e5e1d0c4c188a512a633b473f91f912862f1c6ab895b1c3e25cc93a92ab150e275454e8f871c4245e49698f031f323e7c4e88f1d208a4b1c76d8cd51a06222c668809b24253f6e3a18f4d1fb644fc0a49160a4c31ccc39d858d1bfe11943398e751b7a11d423e865d24c230fc2e08c18a4c346f4399873b1f96427c77f914b24c2419462c8ec69c8730cc8de8743067a1cbc925872b0ce63bf49188e3d1c6a19d43de87331c864a6c1808303064a33b47a68fdb254a3d7c12791c122c1390e33c8fd29dfb46f4397874324961cac6ff833d21f61cec2c68efd0602390c75d91a10c65390e6fb90b31c853bf68de8743067a1cbc87d873b1dfa492c3958dff23b645846218f2902ce476403881430e663f3c67a8df72166339c94e91c0a3b746f43a1833d0e5e43ec39d858d1fb6476c5ff82db0c5e3ee47af8df7253a3b2a7d8d1bd20a21cbc3a18d0506863ec491890fb0e764b6c72e921f24961cac6ff8bdf181e1ef4638521fa37a41447d892310e8634141a1872f21f61cec96d8e5d19c231dc77e858d21e2305c39e921f209a093c12b862f1f72333496a929f061a499a90fd1bd20a23ec4918872f0e8634141a190fb0e76305c39e92db1cba338463b858d24263d247a68c1d1b8e3a5c90f8dff233e436c774867321661ccc7268e85240d) (q (ReplayFast.packedGroup 6 0x363c83c8f2d0e5e174439d80310b8617343a39117166641349268b8d12a648c47e58f230c3a18b471587bd0cea2f2c5ce92931e823a5c33b8f0f1b8e1984365873d158248f480590ad200e3b1485c8c07243a36748a88f43220a366485b8fef141245344c18ce921a2277c6894f419f62341491890791b1e1cbc2e8873b00623c8c7e592791e5a1734826921d1b3a19dc0388fef0e7a48b48918fb11b1e41e42e8873b0e5e341433b873d245a413493c8f2d1b3a28243a3924d171a19d45ce92930b86173488b8b33130619cc856906b0d163d046c34f2d8cb61d1c33f8e970c5a188c824872ea4ab1cbc90e8d9d246233d283cd1bd1b1e41347d880e520f21ccc92a865b1b3949568de90790e6603946c7904d0e8e495474b867f1b3b1cbc6ce87bd20ea1caa83cd1bd1f62341483c9105068a03947968d8f0cea19dc33c873d04ee187c7778dbea24746f43988733034204ec8918fc51ccd363e7d887471b1e3ecc39d924d17ea441c6828db30cc23efe397921d0f7a3efc3998df308c23a4a7dfd1bd0e5e487439881a1027619dc85d873d0e5642e491684651f8a3efa6d9c72f1f621d1c6c78fb30e7649345fa8731220e34147fd8e711b5612cc90e87bd0cee19cc39e8df321721ccc6d99203061a3efa7d9d1bd1efe3fae9268fea9b1f46f47d8874724f23414926872f1b1e1ef47d98fcb213e3bfc828873b0cca419c8aa8c71223e41e434286830e6244dc95b5051986646f48738fb31f963ec46828d8f0f7a271c6b68747130649348838b8d0e5e22944a9803120a2367405480ab0e5601c483a87331412428c84e917d22ae04ec0d08cc9213619d48df9149010e4a545ea834521c2399c7768137026a34945ce8de9254e41749638b3320ce2f2494989d712f241bc7b68a951da638644e98f931f0e3e246ab8e211c3e45e493a91991f1a4aec4f08d890cee1cf2851d0e71f6234146c787bd0e8e4934883872f20a23674395907514121ccc01880a900e2271c6b69117130649e45c688a512a61cc44ef90a3223e384469286610cca3e4c6b790ad1dea25dc8bc8d7d1ab2274c78c8e1f24ea3a749168f4320d609cc186894312b625cc95589cf1ba22ccc33a9209212d37468de83450cea374274ec6770e79414612c90511d3a19dc39e505196661cbc90e8fb31dfe427c7e58fb11b1e1ef44e38747222e260c926910724f21ccc8289075223e1abc2918fef0d261cac33090631d2a18dc03580fb217636f46f9868b094a316c30490d71e0e337472b874a9d3b439c3978fb11a0a48b49268b8d1b1e096433a8b9d25261d1c7d98fcb20ce2ccc12a824d1d3a1ef44e391171306441c45289531f0643848b38a091b121cc44f0909d22fa04ec96690ad222619848184d89986646f487389c71ada3ec44c18953205e34946b792a713ae282470c8f930e5e34147ef8135026e48b454a8031222e49348839279114a447c35786611b1242b48358ddd12ee2f1c4ad8d7d1c3e25cc4e9927525563e1c4e78e2122f23564793872b2412277c8be813b19aa399c77692c71792411478e8f9d1f323c0c85f92191da6030405f9026a413439c9668f9f24124bbc7cc8e831e06416a793d0e7152a1cbc01889c724f222944a9806b01f642ec86b8f271d9e277c9668f9f111a4bbc7cc80811d063c0c85f8f67243215648968ed2a2cf1cbc7d887bd0e8e493488390750e5601ac8b34f83a37a439c3978fb11a0a48b44a98255049a3a748178d251ade271c4c1924d1e8a06847fd873113be19848358ef5215a45e47c18a0920ea063c85d872a9f07439c8de895304aa093474e88a5178e06844ef89c70e623ec49268f451b1237744ad89732556273c7cf8f8324ea40bc6928d6f254e275c6b68e0f1f0a3e4c6ac872f04b22ccc93c92cd1f32222c90492ef1e0602547418f670ab2459c3954fb39f62363c3a392790e5e3ecc939873b243a359c757925e9acf46f47d88d050e8e3ecc6b386051afe0d1483c92551e6a4b5431c4d7fa37a439c7d8924d171a1d1c6b386051afe2e7494991071d3e19848568c7518ee3b0c7d98d050e5e363c939873b0cee1cf485c8cb1216e48b47d08a09138e445c4c188a512a62ccc79291a9213a130c60d4d67a1ce271c6b68fa114123ec43a3898312a62294682872f1b1e3ecc939873b249a19dc39e90b9216e40b46928d6f254e275c70c8f93196233546b3895b12f241bc4e98f87245a43dc7c48f8122f2356470f92752556273c6a68b8d23f603d484a86751b5a46c46678f0322d23e646758f12a12b46f41a29088a4e746f4682924d24fa31a41a28f2ca3f746f43a391171b1e3ecc7d08a091a9a3ec4682924d0e5e1cec91691fb068a09dc11282591e5a0a547fd860d1e8635fc93951fba1ce271c6b68fb10e8e260c4a98ebd205e34946b792a713ae38647c988a502c201c485b8cd51ace256c4bc906f13a63e1c71091791ab21cbc87b8f891c3e49d48cc8f8d152a1cec8fd924d171a19d46d68b9d199e4a4c8b48f111ad6444c84a922913be4aea6b5d0e7173a4a4c5998a950e7642dc75e89c712a61cbc8d4909d1ad53536397806b22cd3e868de8fb31f6234146c787bd0e8e493488392790e5e41d4847872b0e7a01ac07d90bb031e3e8483c8c6920921cec757921d19e93ece7d88d8f0f7a1d1c926910724f21cbc3999075211e) (ReplayFast.packedGroup 6 0x48c47288fcb213e3bfc71a86751f6218dc3a386771b62180463686050d0a19ec33f8e931a22492c3958dff22023d6495b8ffc9e8b46f42eb8e511e8a3fec7bf916d25193d168de8d630b2a39442eb8ffb1ce236ac7a287c509c6254c7bf873113c2271c19d8f4f0cea16346c5909d027635b43a3873d173a1cec94a8d3723ba1ab4949922d254625dc75591fd13ae0c2c7078f851e4240148688fab2402403461a918d1dd9403639e873b245a3aac165900d1a323f3a790d0e70e7a0b2c2ca8b331bee3abc7908ebd19ea28247768e73186a260c6ac8eb91afa3e2c4e98f19255d45b68b68e96a3bb25ac4b4847b23ba491c3a387bd18e1491e8de86750cf2491a8eec73b0cee1cf4916867323b9441e6b1873b1b621cf485c872f245a170c2e6872b130635ae8f68c3f141235aa653cebf22ea175c9678c551b8a3ff665a8fe2a49b49347fe4ffba49a3fea738d24d1ce137169268dc49fd7093c3a14f5d85621d0a6c9c2b50e85349615c8742a5234a448de4f9384ae1d0a7bdc25d0e8535d613d8d74a4a718b49294e059c0a1cca848c673212141866f39060a5b74b6c7bd50d19b164342697cd2f0e89336e84f8cda9ecb40bc7b24f85a1ce3e147c94e19a1ce38647c94e11a1ce38447c9502da05a34926b0cd611a4940be8178d24a4a3439c9284e73a1ce39ca961d0e725854abe87392ae9cbb4b6c72e50e9a37a19e4923515b8cea456a608d0e71821456e8de874522b648c487452ad8e8e45d434890029b6b1bfc6da4d63971a49345c74f7fa37a3dfc8de924d171a34146b192ad1b2619d45ce92931f623afc39e87471eba3fac65387330f7a441c83a872b239248ac88289831c42138c654910320ed38868738747222e2ccc399912723c63e3c5038953231640bc6928d6f12ee35f44ec8e191f2627847078e2122f23564397909d1286256c4b992ab13aa3c6470f927523323e344e390cd1dea3c0c7848a8922a54ab66b18f5d194e1ccc7d88731255a394483952ad9f623d7439891c90e8e4ab46824ca7a37a34147d890e9194e1d1c8e487309ebb175c7d850e9986638d28e4d24d09ba47226b1d1bd01ca30cc9188d05249a3ec46b190e90e8e41cc3998f5d1d0141ce7d88ebf0e7a1cbc682924d09ba41cc39d922d0bae447c6e390a7187e3f44018872b1bb234740ec924f21722ff47828eaf24be18bc68c859517c53c1690e8cf49ebb49347d88d6309ba41cc39d8d051d7e1cf485c91bd0372358c9268fb11eba43a43a38d050e660c1478285d71d7e1cf4918917f1a62493c6bc8d0f0c6945fe8de87330372175c918917f216638e28bfc733200a18d48bf828b028a44226b1c72f1f62479c8de87311b1634147d88ebf0e7a175c918924d1ac6422c7598f1f0e76199463490d924fa16348d2926b0ce61d1c662867919e62f448f94f1fa43a1cba5fecdf71aea18bc2ca8bfc9deb439c4f089530e5e1cc484e92951dea45e495389d71ada383c7c28f931ab2433433a8f032361422e8de872f0e6248c492681a70e8e31a490e873a9ac7358c7d89231244a3a2c757908b237a1cc43978f1f219e1ccc09d81a1204242ac91a80fd1cea19cc887508b8e62362c7d892251d5e37dc9188e8b259e341475f873d0bae49343978c7724d61cec916908b1ff6029485c91230cb6198439786931b7a35c473a8747246a383468d508ba37a3ec475f873d0e5e341491887311b16493463b926b0e7648b46d586ad0e8e069c706809d2115358e9268fb10bae138c6e28d630e8e1ab435790730e764b0475f873d24623414397922d1ffe46547458eaf1e3e42e48914fffa37a3ec475f873d0e5e493427190730e76341491685d71b8a358c3a386af0e6200c47388dc71a3237fc39580fb1ffe376482981b91d5601dc0ae8fe71ea9358e8de924d1f62138c839873b258248c4682872f1ac61cc40d38f3d1d6612fc90e91729ac73ec492684e31a0a175c6e28ca9258246f4918872f17e641248ad8eaf25aa358a8b9d1bd0676497c8b98df719e61cca7d8cc33237a3ec468290790676493470392790e76199488f87312282464491890d91bee4a6293ccc33237a3ec47038d0520f20cec93c8d9d0e6638d48fa830524622fcc7b58e370e79367661991bd0e5e3ec468290790676381c93c924d0f7a367412682551be6447c7fd86770e6236ac39e9191034e45c49168bf30136376c807908a9be746f419d872f243a00c4330865b1be64a6c33c86750cee48d4395873d217638245ec8ccc9b3b46f46829079067649e4397921d1b3a48c492f8df7253136766198fb11c0e341483c924d228e367461087309c0f3ec4682907924f246f419d872f0ba217342e1873b243a381c6fb8fcb216633d46d487329c0f30cc8de85d10e761cbc19d86770e7a487470387331c6a0c145f98e369c0f381c8de5079a4f241e4715908f0e7a3ec46828d8f1e5a174439d85c30b9a1d1c826924d171a1cbc90e9255209242e49168e8b2166448c5ce8c7b0d163d1c26b86731b0f1cec85c8a090e5e48b494991230e8e445c59990ad20d6260c6c34c7b9f6249345c690791c561cbc3a39279209242cc5ce92931a0a363c2e8873b211e1cf485c904d0b9a170c7969255245a487474591230c46282463d911716663a5c33086d9215a41ac4c18d87203a12fa715d1bd21ce22947d88d0524f2))) (q (q (ReplayFast.packedGroup 6 0x48c47ee8e8120ae46f42c68731093e31dc6398747220a31b49488c171b6a3a5c39e8dbf0d061a1430590051dd63fdc1ef8e4523bd40168de8c6d25220c2c1658e371b461a848028c6119212f7e61992911b921d1c7eb923117be410c72e90fb0e752f7e9488d0124961cec3958bdf1cb93d166368f451ca2441c8268f7b0e7616343178df71e15441e7a28e5118da441c3a38efd220e1d1c960915aa20f31b494891071b8e3d22883cc6d220e31b474b92910cf219d43398e4d19c63d2460e91e51b263342883d2910b1a43ec39d4f0ba5224a627a2cc6d25134a448444c6da37a31b41a290889b9330cc6e44c6d98da4a243498f44a51331b43498c6d0b161cf49448f0b0e8d4a268de830506764a22785cf0b0e62441c357924d09ba22948fb4f0ba37a30cc6d88c6d0b161cf478591ed1c723f148fb8cc9014622928fbcd63237a30cc87391f723da2e749498db118da162c2c68cb51306254c8ee873d0e7648b485c91071b5a348c7e29117243a492c67d85930b0e2ccc758873113c242740d0917d1d523c2c09d8cc9259a48d40488a09186e39ac6d58e8b1cea13e47d14eb198da16348fb8db123ba492c2c5873d0e7648b488b90b91d6235ac8f68cb512a6441c6d68d230e5648742c986af249a13746db8ea9098648d47718c3723aa0df481b9039190242bc62390f91a92472c6a78ca520e932063958c6f1902468c31a4db79ac6439c8838c6d0b1a47dc6d891dd2496162c39e873b245a445c85c8eb11ad647b45ce929319f6260c4a98dad0e562ccc4ef8db718de1a6c61f906b14124b34690830d04e619e46e64db79ac61abc9268b9d252616345998db71d81348e8738d63222e36c4925872b0e76487467d8d231bce321c8ec910117be3c2c4528cb11b6e260c8f692350e6246a473a8a0909f64a127e2cd63220e47dc6d68db124961cac636858d0e76162c39e90b9245a477467d8953166647b45ce92931f8a348c6f38c8722022f7c78588a51b6e1ab43988ec124993f166b191ed173a4a4c6d88c6d0b16163465a910724961cac39d921d0e7a42e491691dd19f6164c4a98fc50d5e493426e88a50b1a2ccc7e08ec09f8b46f4619873b1b6242e4916924b0e6206847548f0b027648d408b8fc51bf23b8c61b8d372512025c8ea91d7207613b427451f7a37a30cc636858d0e7636c42c5873d217248b48ee8eb10062441c9188e510cea38d48fb8731034204ec8138fc504e619e46e651f79ac619d45ce92930e8e163472888a50c4233ec4a98b330d5e4934760d0e713061d1c593867320d61a3476091c30f92130c2608a0913be22349665107a37a175c6369107060a0cec2c5873d1f624a268f68e36a20f175c636861b164e229431687cb1f6236c42c58eb1249647748834c6d98da175c2e885c31f621cec0188db10da619dc90e873d25121d1c8fb8c790cea34428fbcd630bae3ec43698e970e8e19fc6d886770e7a170c2e885cd209a47dc68792ed22ea3c8c33a8d23173a3fbc3398d86a51346f433a8e3898db30cc8de895318da196c33286610e764a246d88ebf114a4874925898322d242b43a381a3067638d45f98e3d1a7e19d461e8da8a15b30cc6b190e70e5633ec8568b33222e392c9188fcb213e3bfc71a87bd0cea18dc74a9075173a180430486051b6e48f42318a09252644046728c851fc6466c7125169a1ce358c9448cfb18da198432d90ad1b623afc4c191e313ae492c39588a51ada2dcc4a98c7318ee31e48b48bdf1c823af46b08edb1eca3c446b7895b208a3db495c897720de3c744ea89cf1f3a3e1c91092c31f0a49448cc8d591f1a2fcc3a38f750e62278484e912f1b963c0c67b90bf24ee357433a8b9c97e730cc8de81a3067638d471e8bf30c5e37dc6d44f75986646f49448db124961cac5ef8f751c6a19dc5f98e390e793dd69448cfb18da198432d90ad0cca36c475f898323c6275c6b68953249645a46b08d6f12ee229463c8c731c8231dc75e8f6512b641bc7888f6d257227547c38f851db648849288d59139e411478e8f9d258619dc8738d6318e631dc75e8c791c8245a44c18cfb0e76254c39e922d20d63dd47cb8f030f7a19d474a8ce3236135ae6b18c7718e61cac4c18db11ad53afe6b191bd21ce4a246d88cfb1ada31b436a86c70cca2a5439d86610cb642b44a98b331ca23afc8f3862f192e18c439e8eaf216638e49168b9d1a921d1c94986a9222e392c3028609207e3af48178d6f254625dc4eb92871e0a41ac9258a091286260c39591691c32256c6be90611db625cc4e98d47258e4aac7c3922114fa41144e78e73255e355c68b5287a37a3afc39e8e390e8e479c7288db10e623aa494392350e5637fc6539144a513358c8de8c6d0cca2a5439d86610cb642b44a98fb11efe394475f833b0cea4a2431786310e7a2b043a38b9d0e6227847578e4b0c0a4a4c84e90011d7a4a5481792a312ee250c7c7895b20de25cc4ec8e0f1f0a3efc4e3813b13a63c649288d5921ce254c75e902f1286256c67091171666487485c90bb130633d48b492ab14123b6c4e792af258e3e7c8cc8c111f1a486c95d4fbfa37a3ec47bf92891f7d31b66368f459e8a3ec2636d1bd18da325c3178f6b0e7a42cc3188db11c721d1c72586051a233a5c33f867b1a22492c3958dff22023a4c39590fd06a23ff2636cc331d2e) (ReplayFast.packedGroup 6 0x31b43998dff1daa126483a8cad0d6a33ec3a3852321223f0474a4cfb8cf21cbc8928c6d140e3cdc4ef8f7f1f6233ec3998983224e478c4eb8e0f1ce6254c8c5902f1ade25dc6be89d31e324abc8cc8db124961cac76a849920ea39fc4a1895b219a3c0c85f8ab9151219dc39e8673195a42846768e8d1fd635b47088d591f1a37fc8268ef90cea422494c8b9d1fa634bc599827b06023d7c0b3816123b233e45e68fef2462427c77f914b1c7a46148318c311ef6357c23a8f0122c6376c8bd4ed58cf244947bf8ed516661cbc63687331f6236c4925872b1bfe3cdc39888a50ce6254c63f923501fa03d473a84771b7a11fc6768cd11c8e49a48384e47a09a0c0472350718e8e148c8384c7f9bfe31fc9348edf237a41349188cf89dbf1ccc3a38edf0a464352934c73319f61bfc9348b9d209a4a4c3a385230de247bc7874f37a24a1cbc79b8499222e3e947bf8fb11b6241fc925872b0ce631b43999075195a32ac67686770e7a4964934909d2462452c8a39070a13b1cbc6368a071efe3ec467d8f371306254c84e88a522fa40b44a1895b0e66449c4b992ab139e462c66a92c7208a3c747ce8f991e06445c6d8907f09323e94925872b20ea33b468086770e7a496477c8bc7255e4a5495389d71ada25e46be89d31f0e3e147398d591bfe2ccc6c58b7323da30fc67c9049173a378c6378f5f21ca09ec6b14f37a22e3e94680872f1efe3ec46d8924b0e5619cc79b8cfd1866347c3998747220a341461f926f18ee31bc2e18d5325aa42ba88bd1170e8e413489251179f4a3404599872f213a3dfc7d88db124961cac67d88a512a6445c7b79231130647b46828b9d18da4134949873321ce30fc2918c770c0a45d434691c29edf34047b78fa51666254c397909d1efe22947d88db124961cac67d8cc9237a3f7c8828bc5173a4a4c787c733222e260c3de8dff21ce41d484886af195a3c3c7e0cfc1200d3dbe7d28d0116661cbc84e8f7f1f6236c4925872b19f622944a98499130619d46ff8745173a31b482692930e661d1c8c59075224e424488b8cad0d56309432d8f6f0cee3c3c929873b249a1cf47e0922d21723b02680d0891a0234127d2c6750e8a4a448448fa50e8e1cbc7bf8fb10cea1d1487d873b18da1ccc9488db124961cac339902b1fae1264612929aa0573e943a3872f1efe3ec433a874521f61cec63687331b62492c39592311cba31dc61f4fa58cea1d149488f7f1f6236c47d2914724623bf27bfcf7f0cea1d1287dd29121f53dfe7bf873318da1cba6afcb732526357c194902a9eff3dfc395908f209a34048f392ed0e8e39446f386791bfe47fc61f9225259e3abc63b8dcd1b32400c9569090a11f39447bf872b1bce19e48478da323fd3dfe397924b23ce36c42718f7f209a34043a38f711ca2175c7388dc50cc21cbc6368e0518e61a4c8ba4f7fa3ce36c47bf4da39b461cf28f3c72f23ce4a447288679211e1cf46d18e511f9e121c8524e718bae39c2852c7bd214a38ec958873c9c7738ec85290110e62362c33a92c1252219e46f190551bee47fc728872b242a4aa43978ebb0e7600bc69281d91cd203ec6ba50a5891638ec33a92c1252219e46f192259bee489271dc7bd1c7648d42468dff0e5603ec3974e3ba52238ec8528fd49c7738ec636872e9c77394488292910cf238ec33a8c309c774a4433c8e3b24ae42d47fc8dcf0e5538ee6fb870b1bc549be3978c6d0e6649bc71d8e54a05740ac7794c3398663f728ded1bd1866432a664cc33199133f66198cfca1cf439c7304f6fa1ce3dba6b1cd6325ad3c0e8738f02a527358c94951479866451a8a5d14b2379347e68f91bca20b44148de502b9ac640aa79bcc331e6d38f671e91bc9fd704dc8de4e8d826a46f27bdc1ab23793f7e6198fdea09b0cec8de4fd798663f5a7eacc331fa934061a291bc98db46f463692911a0241347bd8e8d0e763fac3a381a31c7a3ee48744feb986631b46808e8d1ef61cec2c68feb1f2641349488fcb0c5e48c471a91bd18da34047468f7b0e7641342c692911f263fac7e5862f22ae1cc46a28f4518e2371c6138ed71f613f2e2c68df71d5e3f2c8598e1518ae4b6a76bd1bd0cf2495c3458ef91dae452c3174c71a37a31b46808e8d1ef61cec24c8feb1f2631c42c6904d252219d433b86970e7a19e494c86830d0a38dc6d1827322ee18bc31b913d1dfe38f4300818d22ca42ec95b4d0198da4a446808f491b263d74692873b20ae1d1c24c8c710cea338c33c91e519a1415e33a90e89e9331b49488f489a0331b49488f491a02415c7408c3318da4a447eb9231233e37dc94c519fa33e489c3954e81986631b49488d011d021d1c6e48fd72462349439d8e5d1eba2f7c60b873d22521cac947830b0cea38da894d23518da4a448cf91291cf20b2c94751299bfe44a47454d01986646f482b8c6d25223a045ef8dc90e8e3f748828fd7246234047a48f4d24961cec6e38dab0e56163472e8d33246a3a5c6ff8c0f0d0a3a64638834918aa31441a6849719b6490a699cc3318da4a447eb8161014234ca82bcc3318da4a447408bdf1fba415c7a4924b02321cac0b38bed031a19e47e95057986631b49488e811fae48c43a38dc920ae397487d873aa0af30cc6368f4525223a045ef8dc921f63ec439d8f491e9a371c6c98dab237a30cc63692911fae)) (q (ReplayFast.packedGroup 2 0x40dc6a551258e5e37fc7bf8fb1224a43ec39d8c6d0e664a249488db124961cac68f8efd0e8e397463b8c3e9e6f1cbc6ff8f7f1f62449487d873b0b1a31b4399928925223cdc6d8924b0e5619cc24c929b24de32b4612865d198233143a38ff322963bf26ffcf370e621cbc7bf8fb11b62492c3958673224a) (ReplayFast.packedGroup 0 0x6731efe3ec46d88dff224a3cdc62f867509d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002200200000000100021000000000000110000000000001120100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002200200000000100021000000000000110000000000001120100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002200200000000100021000000000000110000000000001120100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 60, 112, 116, 168, 173, 188, 225, 237, 241, 256] 0x10002200200000000100021000000000000110000000000001120100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 118 ≠ false
    have hv : Q7.OrbitH7.ext p d 118 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

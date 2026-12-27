import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x7f07e)) (.fork (leaf 0x12223c46889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf55e3258)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x120890)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12163b272)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb155b2b4)) (.fork (leaf 0x1ba2844e88d) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10a60d264)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdfdb824c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x133e6027c)) (leaf 0x2023e47b879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc216428849)) (.fork (leaf 0x1b22844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xfedf625e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd4da2342)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x13c8c8)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xbc571238)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x114621440)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x15222443885) (leaf 0x140e7a284)) (leaf 0x1fe3bc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(filled h 62 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 41 3 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0xda1341680d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x122894)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x126e46274)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11b886)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10e615428)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe55c3250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x13966b280)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xdb5af24a)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12f6574ac)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc1d7c23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11ae2e26e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf05d93b0)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x148e8a288)) (leaf 0x118201))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 15 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 39 2 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 36 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 63 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2a04c02803)) (.fork (leaf 0x1a62cc4d893) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf7de825a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x121892)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x124e42274)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb4561234)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x10c611420)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe1dbc24e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x135e6427e)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1ca38c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x102dfe260)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd7da8248)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12d653278)) (leaf 0x10e1f5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbed7623a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11762726c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xed5d3254)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x15226444809) (leaf 0x144e82286)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 38 2 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc21741081d)) (.fork (leaf 0x16e27c4b817) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfc5f125c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd2d9e244)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x128e4a492)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba56d2d8)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x13583a)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe75c738c)) (leaf 0x10f1bd)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x13be704de)) (leaf 0x2023fc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023c4708d1)) (.fork (leaf 0x1422744d88d) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x132834)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdd5b3364)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13165b4b4)) (leaf 0x10d1f7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xc4d82302)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11e635270)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12c828)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14ce9228a)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 36 7 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1a626c4b893) (leaf 0x152e9e53a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12d8aa)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xcad8e240)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12363f272)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb355f2bc)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x133836)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x134e6227c)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xfa1b42e84d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x130830)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd65a5348)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x12c651278)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xbdd742e6)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x115623444)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x19226444885) (leaf 0x142e7e284)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e2644b817) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfb5ef25c)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x127e48276)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb85692d0)) (.fork (leaf 0x1422744c891) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x110619268)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13ae6e280)) (leaf 0x2023fc7d8f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4608b1)) (.fork (leaf 0x17626c4981b) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x106e06262)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1306594b0)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc3d8023c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf15db3b4)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x1458da)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 34 2 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x3a05406805)) (.fork (leaf 0x13225c49887) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf8dea25a)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xce595242)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x125e44274)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xb5d642c6)) (.fork (leaf 0x14227c4b88f) (leaf 0x158880))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x10d613424)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe3dc024e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23244c889)) (.fork (leaf 0x1762744d88b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1318b2)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xd9dac248)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13d84a)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc0d7a2f2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13783e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x12b826)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x144858)) (leaf 0x2023e4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xf21dc1c837)) (.fork (leaf 0x115197) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12f82e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd3da0246)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x129e4c496)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xbb56f238)) (leaf 0x1171a1)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11361f43c)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1298a2)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x13ee764ea)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x119802)) (.fork (leaf 0x17a2744d88d) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10960b264)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xdedb624c)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x104a07) (leaf 0x132e5e27c)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc758730c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x1921a428849) (leaf 0xf45e1258)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x14ee9628c)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 10 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 3 2 (by decide))⟩,(bitC h 15 1 5 (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 37 3 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 45 3 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622844888f) (leaf 0x1478de))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc9d8c240)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12263d272)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xb255d2b8)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10ae0e264)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13466127c)) (leaf 0x1f23dc6c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x19a32c2684b)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xffdf825e)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd5da4346)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x12be50278)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xbcd722e2)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x114e22442)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x13224444885) (leaf 0x141e7c284)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 72, 76] (by decide)),(inc h 41 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ae2644b887) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd0d9a244)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13b846)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xb7d68236)) (.fork (leaf 0x14227c4e899) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x10f617268)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe5dc4386)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x139e6c4d6)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23a4588a9)) (.fork (leaf 0x17627c4d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x106605262)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdbdb024a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12fe584ae)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xc2d7e23c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11be3026e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xf0dda3b2)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x149e8c288)) (leaf 0x4c018))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 39 3 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x9211404805)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf85e925a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xcd593242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x125643274)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb4d622c2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x10ce12422)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x136e6627e)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d638c35863)) (.fork (leaf 0x1762744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x103e00260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd8daa248)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbfd7823a)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xee5d5254)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x145e84286)) (leaf 0x2023fc788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1c628c31823)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfcdf225c)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x123816)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12964b494)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x11c888)) (leaf 0x340380600a113c27048020)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x112e1e26a)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe7dc838e)) (leaf 0x1161bd)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x13de744e6)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x2023fc788ef)) (.fork (leaf 0x1ba2844e89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x108e0a264)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12689c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x102a03) (leaf 0x13e8cc)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc6585308)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x11f637270)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xa212423845) (leaf 0xf3de0258)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x12223c4580f) (leaf 0x14685c)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 40 4 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 37 1 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 71 [72, 69, 7] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15369f53c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf75e725a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcbd90240)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13a8c4)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11a884)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10be10266)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12781e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13f84e)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x101dfc260)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x124898)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x12ce52278)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11d88a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11662526c)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xecdd2254)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15226448889) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 17 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1a624c29813)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x107151) (leaf 0xfbdf025c)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd259d244)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x128649490)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb956b2d4)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11161b268)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xe6dc638a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13b66f4dc)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17626c4581b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x107607262)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x130e5a4b2)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc458123c)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11de34270)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf1ddc3b6)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14be9028a)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 39 6 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 36 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 5 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x11e21c07807)) (.fork (leaf 0x13225c49817) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf95eb3d4)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xcf597242)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x126645274)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xb6d662ca)) (.fork (leaf 0x17e27c4d88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x10de14426)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x140850)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1c236450899)) (.fork (leaf 0x13a26c4581b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x105603262)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12589a)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12ee5627a)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x11e80c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x119e2c26e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xefdd8256)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x147e88288)) (leaf 0x2023c4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 36 2 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(inc h 43 3 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xa213424845)) (.fork (leaf 0x1b22844c897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfddf425e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd45a1340)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x108177) (leaf 0x12a64d498)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xbbd70238)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x113e2043e)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0xe95cb252)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x142854)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xb0559232)) (.fork (leaf 0x17a2744d81d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x109e0c264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdf5b724c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x13365f27c)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc8589310)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139842)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf4de2258)) (leaf 0x19231c62849)) (.fork (.fork (leaf 0x19e23c4580f) (leaf 0x14fe9828c)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 98, 36] (by decide))⟩,⟨⟨(up h 71 [69, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1422444788d) (leaf 0x14785e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf55e33c4)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc958b240)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x121e3c272)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1422744681d) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x10a60d418)) (leaf 0x3b03e0700d91ac35064058))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x133e604be)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xf21a42c849)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xff5f725e)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd55a3344)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21dc34839) (leaf 0x12b64f278)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbc5712e0)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x114e2226a)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0xeadce252)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x15226444887) (leaf 0x14167b284)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 19 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 25 6 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(inc h 35 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 41 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12223c0880f)) (.fork (leaf 0x16e2644b887) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfa5ed25c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xd0599244)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x10a175) (leaf 0x126e4648a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb7567236)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1348b8)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x139e6c280)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x105e04406)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdb5af35c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12fe5827a)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xc257d23c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11b62f26e)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xf0dda256)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14968b288)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 21 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 9 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 39 3 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 12 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x10a20c02803)) (.fork (leaf 0x1a62cc49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf7de83ce)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xccd92242)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x124e42482)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xb45612c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x10ce12266)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe25bd24e)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13666527e)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1ce38c33863)) (.fork (leaf 0x13a26c4988b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd85a9248)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12d6534a4)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbf57723a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xea19431825) (leaf 0x117e2826c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xeddd4254)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x145683286)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 20 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 8 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 33 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 38 3 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 35 6 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1422741081d)) (.fork (leaf 0x16e25c43817) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfc5f13e0)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12964b276)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11c808)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc217428821) (leaf 0x1358ba)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe7dc8250)) (leaf 0x1141bd)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x13d6734e4)) (leaf 0x2023fc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x2023e4788e9)) (.fork (leaf 0x17a2844e89b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x108609264)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12681c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13e84c)) (leaf 0x1141f7)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xc5d84306)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11ee36270)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xf35df258)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x11318d) (leaf 0x14d69328a)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 40 3 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(prev h 6 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 19 2 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(inc h 44 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf6de625a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xcb58f240)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11a804)) (.fork (leaf 0x17a2744681d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1338b6)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe0dba372)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x134e624c2)) (leaf 0x2023e47a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1015fb260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x124818)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x12c6514a0)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x11d80a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13683c)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xec5d1254)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x143856)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3a06c0a813)) (.fork (leaf 0x1ae2644b817) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd1d9c336)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x128649276)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1822844e899) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x110e1a268)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe6dc6250)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13b66f280)) (leaf 0x2023fc7d87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x106e0640a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xdc5b1360)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x130e5a27a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc3d802fe)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11d633270)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xf1ddc256)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x14b68f28a)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 5 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 44 3 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x5a09406805)) (.fork (leaf 0x16e2644b893) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf8dea3d2)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xced96242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x125e44486)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb65652c8)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x10de14266)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x104e02262)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x12581a)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x13d8ca)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xc157b2f4)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1378be)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x12b8a6)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x19626c4788b) (leaf 0x1448d8)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 20 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1422644b889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12f8ae)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd45a1246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a64d276)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbb56f2dc)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x113e2026a)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xe8dca252)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x13f6774ec)) (leaf 0x1fe3dc7787f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x119882)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10960b414)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xdedb636a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x10817b) (leaf 0x132e5e4ba)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11fe3846e)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf45e13c0)) (leaf 0x1b2324638c5)) (.fork (.fork (leaf 0x15e23c4580f) (leaf 0x14f69728c)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 3 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 13 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(prev h 37 3 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 19 4 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨⟨(up h 71 [69, 87, 7] (by decide)),(inc h 45 4 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1a22844888f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10714b) (leaf 0x12d82a)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xca58d240)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x122e3e272)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17a2844e81d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10ae0e41a)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe05b9370)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1346614c0)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc21742884d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1005f925e)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd65a5246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x12be5049e)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xbd5732e4)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11562326a)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12a824)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15226444885) (leaf 0x14267d284)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(prev h 35 3 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 3 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd159b244)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13b8c6)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb8569236)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x10fe18268)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13a66d280)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1e23b4588ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605408)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13065927a)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xc357f2fc)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11c63126e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf15db256)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x14585a)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 39 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11221404805)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf85e93d0)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcdd94242)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x125643484)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xb55632c4)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x18c711620))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x10d613266)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe35bf24e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x13766727e)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19a31446885)) (.fork (leaf 0x13a26c4981b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x131832)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd95ab248)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xc057923a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x118e2a26c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xeedd63aa)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x146685286)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x820fc1c837)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfcdf23e2)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x123896)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xbad6e238)) (leaf 0x1151a1)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11361f26a)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x129822)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x13e6754e8)) (leaf 0x1fe3ec7b87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1422744d81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x108e0a412)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xde5b524c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x10317b) (leaf 0x13265d27c)) (leaf 0x2023e47b8f5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc6d8630a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11f63746c)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xd214424847) (leaf 0xf3de03be)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x11e22c4380f) (leaf 0x1468dc)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 3 1 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 37 2 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 52] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 71 [69, 67, 7] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1201c02803)) (.fork (leaf 0x1a626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf75e73cc)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x121812)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x124641274)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb3d60234)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10c611266)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12789e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13f8ce)) (leaf 0x2023e46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1025fd260)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xd75a7248)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x12ce524a2)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbe57523a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x116e2626c)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xecdd23a2)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x144681286)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 20 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 1 1 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(prev h 35 5 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 42 3 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e25c49817) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfbdf03de)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd259d338)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb9d6c2d6)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x111e1c268)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xe75c7250)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0x12621441803) (leaf 0x13be70280)) (leaf 0x2023fc7b87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1a2334648c5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10760740c)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdcdb2362)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13165b27a)) (leaf 0x3ec3f87c0f71e43986b076)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc4581300)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11de34466)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0xf25dd3b8)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14c69128a)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 15 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [128, 123, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05402803) (leaf 0x11e22c0780b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x122814)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x126645488)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x11b806)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x10e615266)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1408d0)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x105603404)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdadae24a)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12f65727a)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x11e88c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11a62d26e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf05d9256)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x148689288)) (leaf 0x4004047f0fc1f038060080))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 66] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 33 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩,(low h 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231c24847)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfe5f525e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd4da2246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x13c848)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xbbd702de)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11462126a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x13222443885) (leaf 0x1428d4)) (leaf 0x1fe3bc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17a2844e88d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x109e0c416)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13365f4bc)) (leaf 0x2023e47b8d9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x120810)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x120e3a272)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf4de23c2)) (leaf 0x1b232462849)) (.fork (.fork (leaf 0x19e23c4380f) (leaf 0x15069928c)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 19 5 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩,⟨⟨(up h 71 [67, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38b67148e2d1c7938c67168e31128938a64908e29124d38b67148e2d125538f64a1894b12a938a67148cb3122d38a67148df9120d38a67128e2911ed389671d8e2511c938ee46e88df1c6f38dc3f383e907de1f8c02b87e89c6f014c02d87e307d61fa2719ce351c66271271ac9b71c0626e2719ce311c5a252c7198957128a24844944e339c5e38cc7128e291bf238b465989b3129626d44cc8e39130a25b471a88e511ee38dc4838917125538e64cf899d12e620cc4ba4e379c4a38a46fc8cb312da25bc4aa89431c6a239447b8907122e24844934e3592ba256c4cf899d11ba237c05084710fcd38ce7178e33133538be4c68dfb131d38ce7198e2d1c6226244c5897312ea248449489451c4e25b4715c95b105e2572713c94b12ad38c67168e31125d38b67168cb3123138b67168df9121138b67148e2d11f138ce7128e329c53389471488e69c4b38946fb88d29c4b38947118e21117a22fc45988b5114a22444458817111938ce7198e291c5a38c46598df912e2252c4ab88e711f2242448c892f128a24844944e319c6232cc48d4e319c6237e44854e319c5a38c447d4e2d9c5238b44754e299c5237dc46a4e299c4a38a44614e259c4638944534e23913e37d44504e339c66252c4ac4e339c6638b47188cb31bf237dc4a38949126e388c46a88eb11f6242c48d89211259388e7148e251182230c45a88a71a6e2282719ce33196637e47188e2d1bee38a47128e21126224cc48f891b121623ec47488eb11ba235446088c3116622a4011888b112138b66fb8e2d11ad37de4658df7119938ce6598e33123932ce4878e01122138ce6fc8e33121937e647f8df9120138ce7188e3311f938c67188e2d11da23bc46e88d7119632cc4664e339c6638c44784e339c66388c46d4e339c66389c4644e339c6638ac4584e339c6638bc44e4e339952329c4444e319c4638b446c4e239c4e388c4634e279c56389c4574e2b9c5e38ac44d4e2f994e32944434e2d9c4638a44624e239c4e388c4564e279c56389c44c4e2b994a328c4424e299c4638944554e239c4e388c44b4e27994632844414e259c46388444a4e239942327c4404e21993e327443f4e1d9c3a319a70fcc651c3b1fe46314e119c222c2270dce11160d38667088b049c2f38445814e159c222c02709caff1c231fc457e4e0f801221540054e0d8012214c0054e0b801221440054e09800a213c0034e07800a21340034e05800a212c0034e03801220d40054e01800a20b40034dff800220a40014dfd8002209c0014dfb800220940014df98002208c0014df78002207c0014df5800220740014df38ff61fcc4064df18ff21fc44054def8fe61fec4044ded8fe21fe44034deb8e22002a6f4c70f0015379e386800a9bcb1c2c0054de38e12002a6f0c7070015377e382800a9bbb1c0c0054ddb8dd2002a6ecc6e70015375e372800a9bab1b8c0054dd38dbe002a6e8c6dd0015373e36d800a9b9b002c36c80089b97002c36b80089b93002c36a80089b8f002c36980089b8b002c36880089b871a640034dc18d2e001a6dfc695000d36f634980069b771a440034db98d1e001a6dbc68d000d36d634580069b671a240034db18d0e001a6d7c663000d36b633080069b57197c0034da98cba001a6d3c65b000d369632c80069b47195c0034da18caa001a6cfc651000d367632780069b3719340034d998c96001a6cbc649000d365632380069b27001c32280049b23001c32180049b1f001c32080049b1b001c31f80049b17001c31e80049b13001c31d80049b0f18a40014d858a4a000a6c1c5230005360629080029aff147c0014d7d8a3a000a6bdc4c5001535e6261800a9aef13040054d75897e002a6b9c4bd001535c625d800a9adf12840014d6d893e000a6b5c49d000535a624d80029acf12640014d658826001a6b1c411000d358620780069abf10340034d5d8816001a6adc409000d356620380029aaf10140014d558806000a6a9c4010005354600183ff0001353e00183fd0001353600183fb0001352e00183f90001352600183f70001351e00183f5000135161ed80029a870f640014d4187ae000a69fc3d5000534f61e980029a770ef40014d398776000a69bc3b9000534d617c80089a670bdc0044d3185ea0022697c2f3001134b617880089a570bbc0044d2985ce0022693c2e50011349617180089a470b840044d2185be002268fc2dd0011347616d80089a370b640044d1985ae002268bc2d30011345616880089a270b3c0044d11859a0022687c0090596002a686c0090592002a685c2670009342613280049a0f098c0024d0584c20012681c25f0009340612e800499ff09240024cfd848e001267dc245000933e6121800499ef09040024cf5847e0012679c23b000933c611c800499df08dc0024ced846a0012675c233000933a60028231000d339e002822f000d339610c800099c7085c0004ce1842a000266fc1350001337606a800899b7034c0044cd981a2002266bc0cf00113356066800899a7032c0044cd181920022667c0bd0001333605d8000999702e40004cc9816e0002663c0b5000133160368004998701ac0024cc180d2001265fc067000932f60328004997700040318002997300040308002996f010c0004cb580820002659c03f000132c601b8000995f00d40004cad8066) (ReplayFast.packedGroup 6 0x3ff67fe8800a0331fa406f901780a204ca80ac935085224da809c399100140463178742a01f04cc4108130a01b01ec11e500b93b2138c4ed500989be20127e5c7e91f9604c27f1c0591fc540162429004a00f05ec3fe5003a0061fda802c7f708fe400e310886f0c3d3f861488fe0a0030ec43f14fff8342066c0d188010fd63ff63ad8fee9ff720047cc8fee9ff309643fe4ff782f61bec3fe4ff58f4e16c27f9c1fd102a3aa27f8cdf71c753f6e3f380511fb53fbe3e588009fdb096415e4feb878e0ec27f4cb0b0be22c327f3cb25164e07a40f988029fcb1c047734fe38fee38dc02886230bc21f8a7f0c24d057d3f567ea8fce9fbf106c2138dee9fbb21943a14fdb80ea3db27ecc7cd10013f5e09d85350fdd3f563fb88570c4d3f4e28781070fd93f4640087c710da1f327e7c6210fed3ede3ff838707320b027ddcfbb1f6d3f363ff826907093f2e3f4881b025d3f26143828d1bd93f1e2c287ea9f8b133c2b14fc3810e02346f64cc38fda064466181949f830e1c3ff4fbf827a052c2b54fbd8c1618544024fbb836a16ec3f64fb9836206dc3f78fb78b7a1faa7dac05901513ece3f781a903913ec633486751bdd3ebe3f780c1038d3eb604a8f091bd93e667cc876b0fd53eae181852b0fd13ea60778df09f4f125c3f34fa58fca0f3c33e84429def0c440ec8ef69e833d043f54fa39f460dc44004fa38f461ffc1b687ec9f431ff437d8ecd0f313e7e10587f69f3b3e5c40a8e529f371e643fe4f999d9a0ccc3fe4f978fc632f4660802c9f2b02c43f34f9388921f927c8c7eb1f0e151c0a587ec9f1f1e443fe4f8d851a3ad27c5cf611e923aea7c4c6350fed3e1e0b887ea9f0b0d4c3fe4f838a7615047c0c1930fd93b9677287fe9eff09e41c24f7d862e1d243fe4f7b8fd21f9c056817f025d3de606384ab038d3dde3fb82211eeb074c1044f7399ae37c27b8c7f70416211c1074f6f8cda19946f74f6d81521f9a7b5c7eb0a76170c2c24f6983f61fd27b3c7e70926216c24b4f658b5a16a43f487ed0ffe0dac1368f6386060e1a7b0c7230e3a37ca7afc315062e158a7aec72f0e6237ca7adc44d08b220127acc1a1039d3b3e26c8ece9eaf1ffc18a83889eab1ffc18a838a9ea71f8c1f38f518bc20ec27a7c7ff06c63d361c5884907113d2e0d081cc9e931c9c3908df29e8f1ffc134836107113d163f587ed0a763b44281859e9e8706c40d08f111e8314ec3f64ed18fd63b442c24f3f899e15aa79ec7fd0fa2390279dc38d0ffd395e3fb87f50bc6395a797cf2f17a53ce67978bce9e6f3cbc5e84f2d9e5a30d279acf2f17a93cce7978bd69e633cb461b4f2f9796381c5e64f2d986238346194f2b8ffe0dac1c44f299bde14fc2b54eeb8a063baa793c7ff04d20e2468282c29e4b0a1c13482c29e4706a43f581a9034206c43f6853b0b053be677c8bee9e433be45f54f1f9df22fb278ecef917e13c6e77c8bf29e33300c14c8c049e2f09cc11e4f158342072a789ce0b05a93c462ce87ec9e1f05d43f54f0d8d521ffc14187f69e173814189823c9e13118404d87ec9e0f1d24782c3850ffd3c0e1b183869e0307fc3fa4eff87121ffa77ec4e301d21faa77dc10505fa04b277ccbe71c122fa275cc50b1d713bde17682d49deb1e5c3fe4ef38d421a9c6f74ef19b5e109c6d48eef8fd606a4776c7c910013bae27f8df29dd314ec3f681a11c9d3b9e3ca88770f213b9618983849dbf382c38b8ede9dc720043e28dbb0f953b861f3861c9dbf17bc3704edd818612bc3f34edb9b5237ba76cc53d1aee161276bc6ab1bdd3b563f586770cd63b4e6f7853f0836160a768ceb31d9f13846f94ecd8eca1d743f5833910013b2e1b183889d9309e413a87e707da1fda763c7e901ca04aa762c3650f462002761c7e902623b0607e81051be13afe3f480a302fe04ca75ec7e50836111a75dc3a910013ae628781011be638346f84eb784aa093c6f64eb5874e2002759c7eb09b214f42c24eb1860a1c6c3f44eaf899e158a756c7db01821fba755c7fd0f2e21cc3ca4ea984021fd2753cc9b1955389e7138b9a9d4b389c5cc4ea39c4e2e5a750ce2717293a7e7138b929d3b389c5c84dfd9bfa291a74dcdfd14893a666fe8a429d2f37f45204e959bfa28fa749cdfd147938ce71989d69c6b38d44e14e919c6a2702747ce35137d3a3671a89bc9d1738d44dd4e2f9c5e2662744ce2f132d3a1e71789949d0b38bc4c94e839c5e2642718ce31130d3a0671889849c5b38b44b54e7f9c5a25a2714ce29128139f6714893e9cf724844924e799242248a659ccb3122939de65989129bf337e44824e759bf2240a712ce2511e938ee71d88e29ce738ec4704df79bee2342738cdf7119d388e71188a49cdf388c4514e219c42224a736ce21112139ae64e887c9cd31fec3b74e678ff61db2732c7fb0e9d398e3f985f29cc31fec2a54e5f8ff20dca72ec7f90675396e3fc83209cb31fc41024e578fe2078a72ac7e30056203c0164e5380621f8a728c3290fd5393e3f6836301fa053c0ca4e4d8b5a13342b14e4b835206843f587ed0a7616a42b34e498fca0f3c2214e4790021ffc1c482a7074d39160cd81729c871bdc3cc4e418ffa1d6c3c94cf5857a33d41604e3f89b613946f94e3d8fea074c11081fa9c4f2e346ff8b8e9bfb28e46fe8a3a9c6338b44b78e311c4d)) (q (ReplayFast.packedGroup 6 0x430479a5055a0aa3cba86dd0db1e6d437686e8f38a17f2eec85f50c19772430282acbb720a9436e5da90daa1bb43745d08bb29d3b2ddc74e4e1395d6384a863d0c72161432686490c2a197432c86250e5a1ca4382873d0e720ad437e86f8ab521c543a654690e89bfb37f48594e9b9d36434a74cce9921a93a5e74b90ee9d2b3a548784fbb9f76288c7494e8b93423a2a741c9771d0538967128e7a9ceb39d473c4e259c4a32ca73ace751ced38967128df89ceb39d44798e73116e39c2737ce6f1cd6223a8c5c25b212e1fd28c4cf7d0ffd461e64b8c991d4d427684e87e6a08341043f450658b524192724c0c71c9143ee87d87e8a01b381480650838342420a77bce0b1ded3dfe7bf87fea30b071c3f74f599eb21fba78bce051e2d3bee77d87e8a30738dc1f851819c6e0172823d0470ff945fe7a587eea2fb37d401c517b832e1fb28bcc1910fd945de70180d6a2eb16843f651738a361fa26fdcdfb094545c62cb87eca2df16643f6516d8b361fb28b5c12d0fd145a60fe87f4a2cf0d443fe51658f8a20028b1c7c31001458624987e6a2bf00bc3f1515d805a1f8a8adc57f0fd545663c987fca2af167c3f651558b0e1faa8a9c5850fd545462c087eaa29f12443f34e5d9d9a39728a6cdff0c55452e31287f6a293382434d51478c3e1fda8a2ce0f0e25450e70184c6a283380420a513f8c0e1fd289ece07049544ee1d28800a273063c3f651378756200289ac6230fed44ce31387f6a263382c3704e679d9a399a734cecd1cd144be09887e8a25b04cc3f4512b82561fa2894c1cf0fdd449e1ad87fca24b0d543fe512386b21ff2773cee70ff944863ca87fca23f071c3f7511d839a1fba88dc38b0ffd446624787e6a22f12543f35115876a1f8a889c0ad0fcd444622187e4a21f02bc3f3510d841a1fda885ce050479442610987f6a20f08443fb510581561f9a881c4470fc9440601587e2a1ff18143fa50fd8c061fd26ebcde51bad3ae60858eb8a1f7037c0954ec58c3a1fda7d1cfa31d8a1fb287cce050ca53e66394872b100935de3fe83292131375e6eb8d769d9b3b347cc50f7891e3e9c6ca8db7210d43d670682e89f2314ec7c84e239c4622ea879ce2311713eee7dd8a4aa1e33eec52650ef9f76293a876caa3154d43ae5518aa8a1d32a8c55250e795962b3a872cacb15a1438e5658acca0af415c56f50e1a0ae2b8286fd05715b9415682a8bc4a1bb41545e050dba0aa2f0a829d05317f943668298bf8a1af414c5fd5051a0a230b2827d04f187941368268c44a05740ac636502da05a31d281bd037190d43567dd8a50a1a73eec52950d195462aaa867caa3155943365518aaea1972b2c56950c995962b52863cacb15ad431682b8ae2a187415c57250c1a0aa2f1a85fd055179142f68298bfea177414c60050b9a0a230ba85bd04f187d42d68268c46a1673eec52a50b1a0ae2b9a857d037191138d671a89d4a15b40ac63750aba05a31da719ce3313dd42a628385011be5429e7f782990f9d3b361958ecd0ff94296183830d1be13406680829f1bd9428e3f48059060604aa850cf7d062a1e4284fc4cf099a1f8c3f480511d8d427605780ad103215ac26787e2a13720046d08da50f9142661ab87fca12f19fc3f250958eb63e6a849c3cd07862012848c75b1001423e71b8051092142367678df3099613f2722ce450fd5422e09787e8a1130cb41ae50879ac637ba842c1770336073a841c19b034620043f5875b0f9135de6bb8df2a10314fc2b5507f899e133426987e30fd20144096507d9ec2418483dc53d0ad541e611488650e8541de6f28df2a0eb14f42b250738a7e159a838c393100241647fd506f9ab6357c788506d80e237b2835c53b0ad541a622a845f1bdd419e26a8edea0cb134429d856ca0c7036c0968cdb005d3dde3fb80551eed418626884c91ec1417e29c8533039d41761d987e2a0b738dc1f283ed1eee1f8a82cc1ab0b961faa740c361074d38c63f1802b102200ba736c4450fc938863f28443089219ac33b8d5b1bdd37de0488dec9c773b3c2c24e2f9296254a719ce331c6b38d47178e291cf632cc6fc8e251c7637dc71188b9116a22cc1e887e49c5f38bc716894b12a538be71789b11d1226bc71c89809c47388c7108e6b10f621e4736888b10262232717ce2f1c6239fc4ae895b1d0225cc41789749f773eec3f4852d14913eee7eb8a48a0af415c3f68fbb0fde2b6c0d18ad8a0af415c4008adb0b8a2b627ddcadb1f762b6282bcadb1f722b6282acbbd1c0a2efa829d0530fce2fdc13d8bf4a0a72fdc7868bf4a0a330a47058c2aa09f30ec37f8c38a09b31047078c42a06f40dc3f687ff190a3b146415037990a3e8c641502ba0561ffa816cc7118e640b47cccf99100140b681690370ff9409602c902499df3df41c24cf58fce02b4054882b057a0b0467a8cef1a0e37b2825cb0b0bc62c32824c7ef018e072a823c35b10720d42822c5830fd5410e7ef87e4a08314a4296903f83961fba81ec7f70c4e1204311503b9c1237ba81cc54102961faa81bcc71065631ca81ac4cd0ad540ce23884751f9d40c66498c94a05f14ec3f5502d98e23b34639502b98d23df46355029832a1fb2813c4450fc94096181812ea04707bc40150218912120c7e74f89844a3e2280fc8650e8540761808df0a0371fac3bd843d0b05) (ReplayFast.packedGroup 6 0x2ccc5978b51169a2d248698b6d16d2475a902cfed0fe9480e6f68eb705220b0a900c2c30722449a8ffc2c319f6449a8fec2c310820b028fdc62f0fed47e60ec8f12a3ef47446f951a3a34606ea8e2c7f50cfa1fd42f086f9079247128fac6ed23e71d8489051f183ae37b28f7c6b51bdd3f4e7e99144a3db1fb475c9156a3d734146f651e9883237ba8f3c2950536200a8f2cb5b0c262d628eccb39166a465c8ec51e39d7244b28f0cfc90585477e3fb84231fbe20146e08db70c5a3f3a8eec6eb0eae1e6a8edce37222547665a88b4d16d62d9c8ebd0b32337438c5d58ba9233639e460e90eea3ab3d8440051d381ea37c28e8cfbd2289473e0938cf4a39b38dc28c916aa397146489551c99d8a44d46ca8db31bdd471e1b188011ec23fba8e2c62f21f9470e03780771bd9470619890989bbb3f2475b82c2a297452c6ee8ec4a37f0f8c4024e9d9d3a2e8a712cb4516c946765a28b5ea09b2c445954e759cea2cc2709cb1116613c867908e12a1bf437c70950eb94ea43aa874ca7521d13eee7dd8a5c9e5b3cb4531504fa09e283286cc9f514193cde8278a12a18727d45095057939a277a747c9cd13c940b68168e8e9d073a0c7474e8ba05a3a2a86ace831d15436e86d90d520ae431686290c3216342c473ace751e6e3c867908f1b9e36436486bd0d71e5b3cb4798cf31209f413c85bd0b7209a40ae815902d9c5e40b2842d0850fdd388e711919ca1e743cc7124e7da1e639f2714d0f31c5146f6879919ca1b743cc86d50d5a1e6435282bd0f320ad431687990c4a18743cc86150b1a1e642c273ad0f31ce93cde8798f369e4343cc7904f1ba1e63c6a86cd0f321b1435e87990d69e5b43cc7964f31a1e63cc2827d0f3209d42de87990b6a09b43cc826502ba1e640aa816d0f320593fc68798ff09c5f43cc717519fa1e6467a8ddc5cd0fc146e635f85f4a36f1afc25b51b58d7e10e28d9c7330a2546c639984eca35f1ccc1f951ad8542027a8d5c30f045946a61878206a34f0c3c08951a5861e017a8d1c37906ed46863d287709c5b0dd40794e299c5238b28cece2912c9467e714919e9cfb39f48ce4ff19fe22582712ce2512c1467e7f88966a33b38944b34e2f9c4a38ba857d0af191d3a4e7498c8e9c3b315c70e50f198b243c273bcc5721e142e685c8c4ea1df43bc62750bfa17e39da86ed0dd1ced466e85f8c12a33343746094e2796e2389a869cb7121a5465e5b790d2a32b2cf45aa519396762d528c8cb3d16ad38467088b22a18f38445904f399e722c82866d0cd218d3c7e78f90c69e5f4334797518f9e3e3cba8c6ca6f150939ae5368a84a15b29bc5434e8994da2a1a6feca1d1bf9414e50e90529c6738cc5024e7f9cfe3a22716ce2d215939c673f90ac9fe33fc44a84e259c4a2542739cc91192939be4458e6e9bf3223473750ab911642aa870c88d215541468288c4ca18343048704e77a182305273cd0c1181d415682a8e789967415460550e1a0aa304286dd0db21c139e686d8c0c9cf7436c6034e259c4a24ea714ce251c513fc67128ff0a15f32048574e9398fe42ba81bcc7d206d38766308e1ca1e3317c70e4e1f98ba387a85ccc23217143be61090b8a1c3438460450bf976242fa86ecbaf217d438687090dca1ab43845d24e279716389a869cb891c4d3a965c38ea4a1672e147524ea397063a8a871cb811d453a865bf8ea09d3f2df47505057a0ae3a7a74ecb791d3d43868708e9ca0af43845bd50c5a18a2d82870d0c516b9430e8618b46a18b430c5a150b1a1622cb2861d0b1165139d673a8b12a16339d45874e1195f6384279ccaf91c21386e57b8e1a9c2b2bd470d4e1995e6386270bcaf11c2d3cde79b8e149c272bb470a4e759cea384a79bce7515dd431e56490c69e5f2b1c86350c9958a432279acac32191432e56090ca9e672afc86550e5957a4392873cabb21c93c8679090e6a1bf2adc8734e759cea437a790ce751571433655090cc9e3f2a7c86650cf953a433a77cca9b219d434654c90d09e3b2a5c86850eb952a43aa876ca9321d53c6e78d90eca1d32a3c8764e759cea43a278dca911ceb39d453950d994ee39d673a8a5aa1af39d452f4dfd946a37f2829ca371bf93a6e5198e9aa17b28c474d4e99945e3a6285dca2d1d313a5e5158e969d2b28a474b4f2d9e5a3a527ddca251d2939d673a8fba9e5b289c73ace7514153cc65078e759cea27ca827c9f71ceb39d44ee50b793c239d673a89caa09b39d44e74e91935a3a4285ac9ab1d213a3e4d48e8e9d1b269c747502ba0563a32745c9a31d1939d673a8e8aa05739d44d24e8993063a22856c9811d113a1e4bf8e869d0b25f4743502da05a3a12741c9791d0939d673a8e82a05b25ec73ace7512bd38be73a89629c5338a47174e7d9cfa38ba73ac94f1cea24e27f8ce751279388e7118ff0a1e743cc7f84ea799323a9a737c8791cdd42ae43d8e6e9c3b38748554e1f9c3e40b270ece1d2159387e70f902aa17342e485a5051a0a2413285cd0b9216d4146828904ea17342e47985051a0a23cb285ccc27217141466129050a17f42fc85d50c1a18242f282ad05520a5436e86d90d6a1bb437486c50bfa17e3c6a860d0c11e39415682a8ef8a1b7436c78f50dda1ba3c8285fd0bf17c943068608be2a0ab41545f050dba1b62f7a86ed0dd17b942fe85f8f32a183))) (q (q (ReplayFast.packedGroup 6 0x4c1c4e94e359c6a27b299cce3513d54cde6968cd91be14cd618187fea667356c6db8deea43314ec79f4d2f9a5e4862998c5310fd14cbe7be8fa31dfd4cb63f5875b1d654b763fa85e125b94cae82c8f6b22aa3c446d79068a6531f9c8349160a6034c043ff51a3999e34148d181b8a64f3f54992c6110c122012991c361071d4c86400875b22c94c7e3d08800a63b1334763531b899e15b298cc7e7222e217c88c53178fca0f1c88853159c6e0fb489553139fbe37bc3b18f22a623076c2f187f4a3a703e48e94cb596b6185c5ac4e55a2ba395465a8802a61f1f941e384429cff177487c4ce59d3e3a848ced30d233932be6578ce5100538ae7d18fc09c7338a474890b51c723a12719ce3513e238ca714d29f1c5225d44b98e2b1cfd4c365b992ab16e94c2e5ec918b17b54c266259285189138d671a9307938e134c4e4529f8fca22d41e888b29cff46f473f524da49a4a7c3fa53059b364002981c3cf22214c0618a8f04a563492c95887eca5ff1d648ac52eb90ce4bac7eb87e8a247210c89152fd8ffe3e8c1408fc0a5f7430485c8c1d183e305c93c8cb2a5f324d490f8936a5ef1ffc7d1911aa5eb03740b152f39616076c58652f18ffe0a0478252e9869a3e3a850cd9f1dad467e4a5919ea5df0f441e3910d8fc6074c8804f9f9f3e20f488652eba50a1ffc975831525dd4bae3f287fd0ffe4a1497592ef0e764282977c7ff04f23c12942ceb10ffd4bae97587fd0cf61a0433e87f525da1fdc38c87150e2e4a143ff8f7f0fc63df49778ff702ee3e6c3f583c71d9e1d8497484fca5df14cc88f52ed844209dc15e52eb8ffe0c547bf52e989a6132c8518df30e2a1fda973d2d122e14b964ae846912b535966b08d651e214b8e7ef9026a5c31fb47759156a5bf4a5c8b650719f4641c282ccfb920b14b761e590fc9f6b0a047da51738fd221848b952db8ffa1d848ac52d98a8a159a956ce3725594b5e3f480fd01b244b296ac7e900aa43ea969c7e707ca4462968cd3d10094b3e6cc8da720d142968528ebaa59b31ec74952cb8bde44c2831c7e320c61fa2964d0231e014b1e3f585c1258b14ec7684f2d85d63cb292cc7ed02924962961c77d22a54b068118ff2a4c33dac93052bf964e20fc59252bd9616078458652bb8b22282295cc1a922394ade0cd911ca56b13242b55125865e4492959c95d08c2256a92bd0e71422495c876528393b64a0c4ec5257a4ae29e2958ca091d72281a77dd16b1df603f46f852af9806301414f829d1bd944961759124a55b041c89652ab96b621145ac52a985da37c2833c6f520cd4a9e27e84cf09a64a963f1805522554a8e4008df31ec21d9c7f752a18206012484550aba1560ebc737529f9616179c586529d8de617948984e3f93b638fc4ec529b964e07b45925299965e2d2294bcf6d105e02ca94ac86509f94a4e3578dfaa52313442648df2a51f17043ad9152a51b24d42178936a517380c852527f88c649fa944c62f1d894a1e3ad8f9aa50b1fa402890faa50738fc707921aa50329e458a90ed21ce385a8cdce13169e2db4859904d16962da48cd527f9f5a115c93ece071bdd49ee024804f100549e660186b1180949de3779158a4eb41a48b652739d9e1d848a95059a0b22002933c4e924cd49c630085ff1d8949be75c916aa4db357c6d38deea4d71d7c6f94edb9b7a3b6a934cc03180a0a2c1488deca4cf139c6f952658eb23bb2931cc53214a3142930c1a10fd9497e23184571bdd497671b9116a4b71fb40a0925981fa40a2924c44b2491495e74a8a60a4ab408c8b452539cee3a4a928c7f707be3b12927c44f08b62012926cb0b03aa2c32925ca09020e281a924c4531009491e7dc911ca48b14f42648568a48741a43f681451ac63e042318deea0131374804524189ba137c7ad523f9fae1fa291ec7eb1fbe37bc2a49154a477143c2858df29fe73fcc3fa52398e8e1a8c2f590f8a46f38dc05287e71e1a446291ac7e707be445c229845b1bdd48ce1e89110a15328248548a06a4631f9c3508dbd222d48be52b903914b1488e5d58b6921c62ea491190bf21de307473c8c030d7a3012916cb5b16b248ac3098417084237ba915cb5b16b2484c3068804a453314c7a48c50a44f0a4c10f82c4a047079c8115225973e3e245ce5223975a2ea485f90ef183a39e48608c03180a2e9c35d8e9f100a484c5b14ed78d5a3b5a910d103243f020403e8deca43b3df4782521b9dfa3ea290ccd1f1be13dd63fb80551ee9485e3fe87450dee3e3a90ac95d011e256a909cb5b0c322d62908cb2703e22c926b9cf871a4e3c3a7bacf750fed35d66ba8d7322ad35c66ba8d7122a53b6e6ad8edaa347468c72f51158df23cf282ec7e320ba215c88a520f8eb64112906cfdf0ec641128e5ce37239547fe12791fea417300c35d8c04a413177c89852079ec21d0a8ebc7250e3e37ca796c32f1f09435e38a8df2a31b300c8f78c049ebb314c7ae8c509ce338dc02c80511ce13d467a887e29ce340042f087f69ea30f247a851ef8d7247ba815cc530e5a3142711d0b71c463a1474689d120563a3c4fc90c31d2a39c485a89d313ce27fc71a8e3313da28046fe8a19217a463486b8a15217629ac5338f2d150229f453c8f2f219e43448758f391e6a3ccc873919323ad3b7e3a286f11dbd475e70a8e191c2e2c7458c8b15166e) (ReplayFast.packedGroup 6 0x4f1c3f5853d0a72417c43284f31eb24164400915b1d9a1d9c7c290d705d644c46f88e0f1be54f1e3f687ef033644a408a902906d23cb46f84f799b32134c06f85650ac616a43f287ef26a23e4c7eb8f789adb4d6c86b9146a6a3134c94a87ed0fde15cc3f5819b20bd4e9687193a49edf1f8c1f39000a7a34f4433887e4a7a33d243fb84d327a21f8c1f385eb20020f1c3f253d18fee1fbc3ff93d10fea09647b784d301be038c06d935105d637c470782fb1ada1fb42d493cf278e15ac7af87eb0e96150c88d8f0502f235dc6f982b7223a426440087230faa41c26b6c2fb06d23f0488d82b7068e3f5c8c2535181be1fdc3ff93d10fea09647b784d31a464d443f64d238b524f3c7af90470fd54d463fb87ff26a21f5469153518fea1fbc35393d11ede4d4401e80db01c6096440081a106c635b47be90f9279217b488e82bb1ed135b6893911b064a0bec6f84d238fee1ffc3f786a727a23dbc3fa87e5095a440c9a883cd1a46036c07182590c6238143678d6d27aa1d346cf9167224e34047158eb11d8a0f7c7cc901e9c573c1488d82b506d23fcc6928df0a7ab134c3f786a727a21fd406f87e5095a440c9a8803d04b243e42b285e90bda3da415d82b527aa05e49e487eb0a7a15c47b0853920f240fc18287151c9638ac95153d59fae46127b7c6a727a2134c33787470fb243e491c8f6f278e17b43f187f50b52037c07180db0fda159437d879b27aa1f942569358a7ab0d241758df105f64f4e1b4911aa6b31fd412c87ef26a2440c01e85771ed21fac15d9358a7a31ff433787470df61f647c74d019002134c0ac81790fd64c5c3f180e301b64f3c3f681a106c6446c94f82fb023a37c466183251a023ad29e7c5a920d54f362d487eca7971bec77353c98fda20041b181a10d4e3dbc26981590aca1f9481c8e4f0ce212b481490f9262e444408e81050bda1f8c1e8911b01c60d1c19f834b1be23aec6908f009edf362c6c68f6f1cfd435e38b90d6a78f134c2b180df0fc60f9c2f59001078e1f929e2c5eb1fd54eb65a48b4b275a2d029e1cc7919163a4a9e0cf0d229d4efe29987ee9dc318bc7704fb38fde05e47d953bd9b4a3e6a962d2c50fd54eee3f28fb126054ee63f183cb1ea544de89d883b226d4ede29987eea76b0f9c88c504ba57a412c3fb53b3895644629d8ced70d9d4ebe6598c1e9e931f941e79350a5174a2c7a453ad967e4afc82653ab9f923ad29d4c293100543fe3f58fdf22a144fe89f886f21fd4e9e7ed87e2a74b2ea49b653a3811237da9d0d3071ced4e7e752936d17524e768718ea3261a2d8a77ac7590cd63bd29cdcecf27333f7c8ad539785224e5a907d20f0fd54e5e14591ef272b38046f64ee18fee17847704cbf997e37b29c9d1531b5e4552691c7e5095a440c69b91109a4f349c6918ebaa7231ffc1378f2aa71f1f9c7b68f9504fe3f0a9c6c7e3010a330404188030076394a9c5d19716d642cc5d58b6721c62ea485f8b631d3e2e9c86090b9183e3c6465953899bf2003487053878632095413881dd20194c2e5d48ba7217e4c2a9c2c95d12b64acc7d687ec9e132574784895aa70730649c0d05118a94dfe3f18df9002643829bece8d26794dee559859515614de64f189f8a6ef28242828a06a6db2eac85f8e7926d94dce9b98b26a6eb218427e53738bee2c92926c67d0fc94af695e924d0fc54dc60398deca6df42fc860936d983a43ba933c9db24ce2762917ca5714b248bc2a387eca6d71fac8aa886d22a14da61cc8efea6cf493c35a861122914d961818f049f5f4d3c29987ff018218bc3fb93531f5e05640de852b21453ebe29c8faea6c730748789361983241429afc7f720124d6c1ef9002a6bb13f42b9856aa6b7137426f8fbd1d9d4d660bc92b6a6ab1fac29d9154a12f486c4ec53518fca12b4888534f8ffe4d3c3f28f8901824d4413c83cf057a425c9aa9357890e44429aacf8904f203049a887e5269614ac3f453538a7240fa9a8c7e5079e19e43659110a69f1ffc13c934f1efa3c148fd852b0fd147ee18191faa69f1ffc060934f1c9a158c269862f0fee14e4851534f84f21f947c483cf269e19e43659110a69f4d2c29587e8a69b15f4813503b883a40ea9a5c7e7079e39c467a534989c645da738c0510fc6133c7385347884e1faa9a2c5730ad94d0e13a8303260140ee215903b243d4d063fe87010cfa3e3a80ec2fb20394cfe88c93331f4d37f618f8f169d231fdc31790031d8a37042ee8dee9c4718e431b82bca53f0e243ff4f3b8ffe0d7c17d8f3aa66f44b499b912aa5f70a1c16153099f1218c415e530ba6164c2497d519ba6124c2c8cd51d9a6124c2c8ec5223a6124c2c9115307a60e4c2c94f93091c45436e9859307253e436a860d30b2181415698590549cf74c2c73d50c5a53e4c1c86250b1a60e4a7c8584f1ba60e4a7c78d4f31a53e4c1c79850b7a60e4a7c85b4e299c523a42719ce331bf9414e7199052a1e74a7c8794e7da53e39f27f8d29f1fe138be94f8e2ea33f4a7c8cf4f37a53e4c1c79b502da53e40b2747d3071d1d3a2e94f8e8aa16b38a485a51bda53e46f286ed30b21b939d6983929f1ce942fe98590bea1734c2485c5057a60e415a877d30921dd41469849050a3334c2c8cc4e79a61639e2659d30b1965413e94f9307209d3c8694f93071e414cf698389d0a677)) (q (ReplayFast.packedGroup 6 0x4f447228f7921f134a63fb84d31a524f1c9e287e49c8b1d343a39166a78f038c06d93c69a530f3c3f24d0189a61fdc07080df01b21f8c1f385eb20020f2c9e3d3c71be2340406f87e3078e1f92680c7f504b21f943ff82fb0fee134c9e2881b1a461fb41b4810522363df47268fd721154f1e3fa82590ffe134c3fb93c70fda1f949e280df1a47348c2d487470ac54f1e3fa825927a21fdc9e387e527a21ffc3f787f70d4e134c1e893c501be3de4680874721f215942b185ed207216a478093c91a4a34a44008e2b1c8934068b38f851efa349487c85ed1e014f1e3f784d3023a045408180f7223e44a43f281811f8234bc9e253d18ffe1fbc3fb86a709a62dcc0bd817913e21fac54487e512964f4480593cf202a305c3f68ab324964f1407180db278e0f3c1e383d10fea09646809359023a045408f810301ee04149ea8a211be200841758df91c721d1c758c67721f138e69128b4115d229c491793391402286473e8e392676279c4fe8a151d3629a45408ef91e6a38545868b1d0fea484459b8b512176299453e8f1d1e66386458c8b33169a2db48598bab20a639ac8c78e11232a434c7178e8719163a9c3f78c7b1d623df487c8441133e3a3499e89e313f2284474a8a6114f243b48738e17162a2cbc5a48b6921c62ea485f93a11f8209e44b990d520ae43647dd90e921be41347128e9f174e430460e90ef1a5e40fc725817f100239cc4ad902b1d26431470e8e9d18aa41549b04d2f8fea02fc06282b325814e863fa9211244a2d047538ae90fde0d8c0c0818b100239cc81f895b20563a4c05f80c1018a408c4b99169055a316c60193a09d63446c78291270302349481f82b322d14d663fb87ff0fde05ec9e884d302f21fac3f293c501c6036c40d93c71a022c341e787f5244a09641e883c7279e1fb49258ab3182e322c80a900b129627c45388e0515d22dcc9ac90390ad615942d6874d0e8e366463d8eb12116446c0e18369133a37c41758d2f224d3ac663d85ad14422c343f283cf16821fd41e883c70fee134c9e280db01c61fac80a900b12963a9c3538e0516e60bec7588df118b6484417591271a4a0cb41928d1f22d23c049c288011ce6314431a80211d263b146fc8e7707be11fc245899f220625cc2939307083e482c8494d2f94421fd491282591682492c6458ea715d2487488d8fcd1efe0da41b181891a5e25cc62d8df11ce6256c62892111a4a0cb474991691bda39dc152937f18064c1a9acc7ef02f6134c0bc87eb278e13ec9ac52818fd63d847cc853d083e4daa9acc7ef02f64f443ff87e509a605e43f587f7278a038c06d881b278e0f3c3fa93cf279220048158ea71ce63404586922516820f441e387ed24962acc60b8c8b202a402c4a589f114e21a9c7028ae916e64d6443a928121f2158c7268441087e28844cf853909e61d0439e902d2116332c76292cd05f60df40108479091637c48148df912ba25cc9089059260e456c9ebc7ad18094a063f787ff09a605ec0bc87eb27a21f943fb93c501c6036c40d93c71a024d643a6902d8fde1ffc269817b02f21fac9e793c910024f443f287f7278a038c06d881b278e0f3c3fa88751c5640ac7538e7316822acc5448a71245e1fb492589f120164ce45008a191296405473e8e392676279c4fe8a151d3629a45408ef91e6a414c735918f15d238547088d01161a2c748ca922504b20f0c1e883cd078e305c6458e0516e614e429585270e821cf4510908b19964b3485d82fb004229946f88df914fa48441758e2f1e3a2cdc8938e871e662d441968e1921a64e1458c902d16664cf45a689e316da27e48598a1124463a545a48a6125022cba9acc17b02f21fac3f283cf0fea4f3c9e488011c5609641e887f7278a1a9c9ac874d0e963f5c9eb852b0a4e422c17d8eb11be238341758df3224e14f469291690c6a41e4762872907be3b3476885c921254f5e3fa82591c1e1c5438e8df120f20bac7f98d25224d4d660bd81790fd61f941e787f5279e4f244008e2b278a1a9c87c85651c9a10fc29e935927ae3f5c7e553d7a79220043fa825905f63ac46f8913105d63d8483c8ff309e634948ad912720b20df4814535982f21fac29e93c910020964766876721ae14e4898908b1ec20bec83c8df105d6449c1c1837d057a06fc8144e2b8e8e19dc3e886fb0eb61e6a680c7ef0fca0f3c1e884d302f64f1406d80e302f21fac9e787ed1c0a367c2f485ed0aca39342a0853d27aa4f244008f611a023f5c7e54d018fea096417d8df105d63da4758863519974f2440087f504b21fb417d8df1203e0bac3e88f691e02087c1138d2503de07ac893837d227240a4665819d1006025c0498deca7ab1fd412c87ef022a040c07b81051be20bac7b48f01044e408c05f819f207d4b3662d901f1cee1f4496653c98fda06841b19028a78f4f1c6cf8d970aca409c838c57325294f1e9e392951ada366481391110ae611fc2b54d6d8aca158c2b9847f1f254f1e3f287f70d4e4a5426c84e121ae3b1431993c70aca15cc7c984a51ada1bd489853c78fee4a5426c84e121ae3b143198d990e96409c8888d671adb1fdc94a84d909c235b29e2c7e307ce4f127bccd9709a61fdc3f28f790fc63dbe1e38f6e9ef31f9433b87ef0fea1ffc8c58d991b2e1fdc26980df01c6036c2b285630b521fb481c8f79087e) (q (ReplayFast.packedGroup 6 0x16a49944d2d8fde34b42d685a90fda503e3f487fd1fae1beca074d2d8ffa50646ca924d0fea030476e87f71a5a505471b92ef099a0f942b687e3221a00f47c9857325294bbe3fb87e9060648fc8955415a1ee4cfc2b6931b099a1f8c3f481d300aa440401e8f929a5b1ff4a0c80c11dba1fdc69690f70ada4c6c26687e30fd20154a0a4d2d9b2a3c3492687f51c6e14ac3f58edd0fee1fa4181916b225634b40e092ef1ae63dcc78752ef8fee1f94977903b1f2550563fb87e9060648fc89554198cd61f92a03d4070a661fbc060923f283147763f791dd0ec25054400541982ba14cc88f4eb18fda4f241b181191f81507617d83691f81410e3f78f592252421440090590fd6410c9075407a80e16a43f68533062a1ff40ae8f7d0df648fca07c7fd1eb2421440087eb212b1f4484a54078a661fbc18a87fd02aa057c0b08f7d280e3d9c7d287f5281e2004a0e93b5283e3ac422f846328313ac63f191191c6e1f94710803d2202076c758941aa83f1f943fe866b220636bc755541ba652506c6f7541d8ffa1f9435386a11c4213eca08866b1de641a4a0dc45728331fb40d0941786c63e02a07c3150ffa501c3f28f670a661fbc0ae8f7d0df61f44a07905ea82b4ae43f55413a0b24552a08d103224236bc999540f8ffa3e3c7cd866b0cee41a43f690918336068484887eaa81b1ff43ec940b8cf63e3aa04c7ed1b86420aa03cedd02ba379aa02cde51bc2455aa01c7ed24fe44e2a00cef31cfd4ffe0808df0a3eb47d43fe53fd86c209a47e0505b8fce19f433587f50ada4e8482d90f6a7f737a48ba53f98d4e41a29fbce53102a45729facedf0fc54fce9428fc0a7e31bec7cd53ef9e1a3f0265fd2d50fed33f66838cfd197d4fb611082bca7d748fc89653e9824244e29f3c28d05854f960da8fb90fd6172c40053e38fd648847c353e19f1218c431792049f3f33d467082c29a6b1ffc1b082691dfd44fe89f87f4a4a72004739902b24a534b63fb8d2d1a6a3e7a9efc2590fea0f3c3f251bf87be46fa9a1d3430ffd4f764008eed10ea458a680cf5f0ffd3c367868d010fcd4f6e81687eaa7b33e6440051eb99f647aa665c4290fd540b63f28fdf2205482e7799118a6c338dc78680a722314156760912ca7433c34764cec904f2446285fcb41257e2cfa746d21b1e1d4bae97587fd0a661fbc0bd8edd247e447a722ce450ffd38e671c87fe9c8b0c0c71cc2751e094cae3ff932f10924bda80dcedd0b9e4d6682c911ca3831ff412791c0a5c31fbc0bd911ea4833d847714d598be21f8a819c16326e301ec9b84de7a47e14cc88f4edd9dba1f92975d2eb0a661fba923c3631ff93b463b08ed0a6a320043f5920f0eb63b6c7764eeb9bc23bb291fc531247d4bae9758eeb0eee17649a887450ab21f44400924702ee3b4429c8d83a0b240fa923d24725723b42975c5d926a24d4c9758eeb0eee1ffc2ac855f2312360c6f4932f25ee379c42487f720b21f444008279034206a43f387ed22ea1fac8a990331ab218b49204d83a0b2372c9758eeb0f121e1c3ff93510e8a15642af91891b063bfc78387d90fa2200497081a107321fa48ab8f1123fa0b041818deb1f121fdc81992dd274d360e9758eeb0eee1ffc2ac855f20b21f44400827904ea06840d48f230fce1fdc3f691571e22454c69d8d831bd640cc6ac862d1eb54bae39e8eeaa5b705dc95c4eeb9dd61fac9a892db250a1ffc8c492eb0fce446c97b85d90e8e1d142ac855f26b21fdc80d880106c61fb438a8ecf265614e4824501b8fd61d6c38a8ed120b214e48244eeba6a217640bb8539223d4b6e2ec85610ab24b6c775817b02ee1f943f58fd72092416480d8e3922e610ec7225173a04e13cc8aa53c19e224cbc13c93c10fcd3bae9a885d925b63f5c88f52db8bb24d443a285590abe46243f48531223e05ec0bb87e50fd61fa43ff85392092416480d8e391c824b6c40092e103423b243f68eeb22e54b863ff932f1dfe0d8c9704e398ef213d48a953d586061fda9acc7ff04ea3c1a9e3c2791dfd4cee3f38f0d265143c63f2866b084e440a8efc41f23bd4d9e35093669a5f0ac4697538d997a4e32828d05121e138d671a8a02a67b38d45005339a6722802741ce83267938a6714933aa16b42d499d53519dba1f92680c2850ffd3b762598edd0fdd468e1cc91a29df73bec3f451ffa3fe1ff287bd0f70fcd4ed69da87e6a7674ecc3f34f4b9e961fba77acef50ff94a3e94787eaa5434a843f452398cde48e28eec7d123b93bc682c8ef0a39b134c8e651cb89a6472a76fc4d71dbd39168ac857d09f93dbe7b787e2a78b1d1c87c4d238fca348c3fe87ff0fee1fbc2698677278a1d1c2b185650b521fb481c86fb1dce44844008ecd03420d8c9e48eb5023a04547e082a7207d4f1626980df27894f461b3838e9a471f9469187eb27a21ffc3fb84d31c8a4f143fa80df01c6036c40d8259279e34043f682eb1be20bec082836922363df47268fd72115348e3fb84d30fde1f943ff93d1278a206c06d80e31c8a1fd47eb8259225214ac680819b05d61fb46f885a905f63d7c8458d3322353de681c90289a5317a48984d0584d23f0468282c29c8b1fbc33a8e491fae4612680c7ff27a2340472284d31a523de46cb8d230aca4d448134f79a7a239143fb86a71b16363487c8f791f621f927bcc7f70d4e) (ReplayFast.packedGroup 6 0x1fa437e8e450fee435c9ad900509de4d726e7d1890dfa13446e88dcf1c8a4d743fb847f090a4a22734c1790fd6427426e87e50846107c20d8427231214ac3f493bb1cd235cc6e88dcf1c8a1fdc3178ec5226618248df4e699de639143fb4d7382f21fac84e8ecf0fca0f3c0bd91110cea3e942bc857309b2137429586fd1ae639a46f49017279a3c42734c1790fd642743f2841b27760f3c888841f1d9e136427091890a561fa472287f70a6e18bc9ad90d726be44cc38f8e690bf636ec8a650178fd246240838ddf1bd6405c2d48e451cca1fdc801875307be46cc28850178fd23cfc9ae91610fc6134c80b4d738fca0f3c888867508364eec2bc857d0a561fa49678dc31db6118c3f693dd034235cc083917906c61ffa6b9c7e5079e444496787ed08364eec6e185790afa19d476d93dd1d9e108c6b951a1864a3b026b9cdc11b8613748c48537249e39a49428f4b0ffd42760bc87eb0fca108c20f841b084e462429587e90dfa0f3c27e923f0a66149c26984c909a2156c84e90591c221f9c72287ff0fee3bcc81f90491c9244648b093bb1c6e472c8df92cf1b8637048969285060235cc3f6509d8fca0f3c37e84fd0aaa149c299923f02f21fac211841f0836109c29592c322a642748d04e11818240fa6b9c1071d8238346f98e698e3e45128d0c55b09a2134c8c487e90fca0f3c3ff903f1dba444433a8fb1018239943f3933f1c8a1d4471b91cb0fee4684896928523f60c047798f67237e4ca476d8dc10fda44cc76085fb1c1a45348308e68a13b05e40bd87e5079e1bf427e855522a6133c3f1855b09a2132429b85270a6648fc3f58423083e106c21391890a561fa40df87ff213a35cc39e87391c22391471b87f71de638d2708c7ff09a648fc3f48ec7225a0c0c18087f71c2220043b387a91be63ef47e94f498fca19e47a44d73899e1f8c2ad855509a2132426985370a4e48fc3f28423083e106c21387e90dfa35cc40081a1221a3b1c896928523f60c043a191ed1baa37846f9510d899e1f8c2ad85330fca109c3f48e3700a2355c21e910c9ae71fa43b38d2d1be638dc02a87f70c5e3bcc86b93c19f7a3f3a84ec7ff099e1f8c2ad855509a2134c3f487e700a244b484e93c10ffd42763f3817f04f24272977c4fd0aaa4552a0ac41b1f6141b603c906ca14b4294400530ba486384c5d58b4f275a2d9c5b190e31d3e4c2a921cb9f1f122e72883c52b0fd1416e3ff85a70b5a1fb43f38363278d42b6766875b1f093ece2b98564a0fb4a1497b522587ce4f543f453998fd61d8c6c78d8927314fe63f3911927f23d9a6abd1191b3a4cfa711c62f1c4609d43fb53c1a3123dfc13c8301265e47b2708d03f223e392c8c48e450fee1ffc0d087ed0b5220dc3f5853b099e1f8c26884cd09a61f9482c84ef26aa4e4c20d8ef31c224b3c8ba91e3a11e478a708c4f7207e06843f685a9223e392c41b87eb0a76133482c91111c22120c23b93c09c2348fc88f903f106e2a24538922f133a42d44f8933d0fd6402c4f389fd1436288485e8a6915023be40d08ab11e6a414c73590cd15d2385470884f7204e13bc9308ecd0fda3c643f284231ace13442648d571296405473e8ea70fce25cc2568e4b256616a47428c1723121df4879937d1916391463d90d513c61fdc5b9905713f2430c50b8e991d2a29945308a7d14f23c748768f3321ce386470b8b1f16362ce48c892250a4e48a4886922b0fea2d0412c912705da4ac462d90d91f7643a486f8b1723b239dc749903120fa0e8c3b387af057e435c83c510d8fce392c8c484ef24c206843f685a91c8a1fdc26884c90c5e44347d94e359d22423a886d07d0ece1ebc86b901e9f671f941e7902722223b7491f88011f661fac3f385271ace14dc211922b20163a9c81884ad182e25cc2958a210fd2443426484d109de48a44f88ae92096267485a89e71c6a252c3f28fb30fd6405473e8e8526fa278c4ff8a1b217a48bc53489f9142e42ec5328a831c6642b45448ef9219a3ce478c922518b640fc97081a11c96498453887ed15621df453e92b31e6a31ec78e90f31c2a3ccc86a8b1d1c32415c58c90c316723a548c88a6114f243b48738e17162a2cd45a98b6b1c4e322c7228e9316e639dc8ec90b3167e4db495f8ba925a72cbc8718b4f16cd44367d987eb207e4b840d093cf0fd93d2e1b1911aa56f4adc3f752618352498292bc7ed15624ddc92b51dd8ace218c2b24f41834e067c7a04d2d8fd244ac94291fb240d501ea0387e70a661fbc0608d2ca62706a498987ea9da31fac6e58ed09efb0dac7e04d2da47e14cc0ae911ea80f0c543fe94070fee34b47be87e527db19ec8c5867d0fea09d49f64f7d9a5a501c3fb85330fde0c543fe815d02aa057c7be852b0fd20c0c75586fb23ba09d4773911f223a2004758905903423f047a585a91f464c6c8ab87e300aa15b48b584d124753d2e3f78f4b25723d02696d4070fee0c543fe815f02c23b7469687e5262e48cc3f18fa50fea443402a852b0fd1503e7d183631e2134b63f294070fee14cc3f783150ffa49343fa8f7d063a058418f815f02aa05746968edd0182503c2d692d30fc6074c26694190cf6462c33b911922c215b49948e3704ea02fc062905b04421fb4883837d058a338ca019243033a3952a07cd2d0fde1ff4a0c80c11dba1f9433b940f0fda))))) (q (q (q (ReplayFast.packedGroup 6 0x402c99c852b144238cc73587e91296405473e83cf1d4e2a248258f490ace158c60b853b09a613443f68ab32452492c8c78a19217a29a45408ef91e6a431c29b93351c92409c888899d084e107c21185710aee12ac85a8ae913ce48fc2938e1513fa412458e8a151c9642ec4008e7314ca418453e8f1d1e66386458c8b3923224f1c4b98e8526fa278c4fc8a111d2a298453c90ed21ce385c58a91ab0fee2dcc317922b1cfe3f7c8c68ee30e7a322c65c92cd237e476430486b3167e44cc2fe914ca3571fa402a912b06061ffa9e3c17b213a1f942b1852b0fd205e43f585670a761fb41e791110956409c91f9049084e134c8398e71225a06049e38fdf28021fdc85187fea78f05ec84e81790fd6362ca0b834b278e1ffa99ac1790fd61f941e7817b213a14dc2b184d1248a41cc8c586751f624cd49a794171f2612948d587f71d0613849ad90d720413a0e3fb87e5079e3e4c255934f09a21fac91f8e11213e4164725928522b6200481087670c1e37caa0bc7e50a561fa41e78e711e9203042b3853b0fda158c26884d3248a41cc2b88577247e14cc708909f225a392c40087ff04f20c041618ec123de38349ee879d1be54cd60bd909d02f24cd492187e50fd641cc7d887f723ca2dcc82585670a762acc5448a71245e14ac51089f120164ce43f487ed2496286485e8a6915023be479a894b202a39f44b98e851c52279c4fe8a152176299453e8f1d1e66386c58e867d18f638cc735918f218e49142b184d124523d2460b87ff1916505c6dd8dc3180a25748b090f31dba12ac741899d15d2316c4f190d51c3227e482b8b191422436459c8e951f76464453090e9232e29e486f90ed21ce385c58a8b351c262d4c5a793ad16d62d9c5b190b321c63a7c5d58ba9174e4db473c8cb31cee307460c8e9327034e048c38e1f26bf40dc64654178fca1fac8398fb10cea19a429585670a761fb41e79417087a12ac252923f0fee1fa42b184d109a61fac922904920b2392c400906126be1d9c6f990d70c1e32e49569144a6bf20043fb87eb22b64f7427086b321ae4d7aa0bc5670a761fb42a08f9322c215c42bb8edb08c64f747259416a66b05ec84e852b0fd2158c2698eaf0fc6015491f9335225546ae0bd852b0fd2427475787e300aa158c26987ff060648fc8954e698aea15bc9ee509d8a561fa48c48e4502f205ec84e8e6923121f941e791ab207a4a7c8138f9323163b7429982c31a56155469f4d2b94e234ac8d5903d0fca0f3c9778f931dba409c8c582c30ffe462429986750cd23c14942932f253e1fdc31787eb252a3ca42b593530aea15bc840839927ba36e481052ef8fca14ac3f49189253e1bf41e787eb0fce03047388533222648fc81f9059030a4bbc3f684ef20d546ae3f283cf0cf2409a81ec7e50ffe0f3c13c8f931dba14cc9a990818fca0f3c7c990270fee29c469586fd0fd6416497784dd09c2136426f90d709de1f9c25286750cd21fdc3179081279e3ca43f681a1100232e48df86090d661ca481e92238bf6453265cce91229d34ae8c487e50a5628843f4922f0fd6402c80a83cf129627c42a8855b0ffe4a547c99027247e14cc293853709c2136426f8edd231619e433e903f15d23c9c7118c7b20b2391482287f71d9a435c8938d2b04f21f9c252847f200a4d6c6e88ec49a57490c82593391dba267485a89e713fa286c85e8a69150238cc7358a891df2433479c8b730fee305c3ff8e231916462473e8ea7253e3c1499782c3057a34ac1cc81f918b620049298b3f1972492c0c38185142a2acc4ad90bb1e6a43cc5328e151d0e29f458e937d1e3a46544f18f3313f238645088b191d2a2ce45308b5114f2434c87690e71c2e2c5459a8b4d16da42cc9118b49165e2c9c2fd8ec51c6e11fc8894cb98732338472f91a306f632e48d54e6982f205ec84e8e691e1a462429593650fd139a678691890fca0f3c3f587f71cd21f9c7a490270d423e4c8c5929f1f623b7424284ab058614fc8408d3f9b9e20041cc923f2091373e277936a9cd31f9429587e9079e03043fb862f0dfa1fac299923f207e39a482c92ef23123c340608533253e13bc78687e5079e40fc738856b1f2614ec24487ed030a444a734c7ff1e1a4624782929f1a564cbc3f283cf091a15447388f93204e384476e918b0cf219f482c911319ea3c9c7cf82c3208a06141cc91a31d9a397c65c912706f607e48d5d1ab045542768c4817b0fca14ac3f481790fd6109c84e84e109b215f42b985791cd21f9c9a78dcf1e1a36749998fdf1c1236d46d98db127ba34fc3fb869d21ae1ffc94f8f3b1fc60d8ca0780c10fda3db488985a5197a4d4c75b81ad23460b0a69fcdcf1e1a14ac3f4918926cb4d943ff4dcf82f639a43f3934f0a561fa484e918902f21fac3ff8dcf25e30c0c9784dcf8fce136427087e50fee435c6e7878b1a7e14dc9ae4d3f8a6e3b3c3f38dcf09c213643fb90d70fca14ac20f918926b63f5489990030bba39943a991af230634fc39c87ff228a09e49974dcf89c213643fb90d70fca15e42b98423083e48fc29985371c22373c9aec7f7083e37443a591331fbe184430490089b9f138426c87f721ae137437e8ecf26b61d0c8018dd71ec21c7c6f08801100a068469e91709cd348fc0bd87e5213a05e43f5841f231214ac3f483cf1cd212a46e784d909c2) (ReplayFast.packedGroup 6 0x41cc3f486fd079e13f491f85330a4e14dc26984cf099213442a78e11213e1f8c73881bf20b24a148968fc7263e444495387ed0ffe428c18087f71d7234f480f87810d9a12d425c91bb0fbe1d9c3d491f69a7b1fdc3f68dd51be61c7c7de8de1100a45c42358d3d1bde3a446cd9134a54f05fc88982790ffd4c7e82c918b0cf23ec498f817f222609e43ff531f8fda1ffc13c830105863db48898eb9197a01dc23791711f924c7a9abd24302f64c2c839909d245e29c44f881790fd6402c99c87e50a5628847198e6b0fd2252c80a8e7d079e3a9c544904b1e9212349ab85ab08fa16a4243848b182e19f433a8ae912ba1fb45598c8b133e3e4c63d8fdf21e6492c8c790b508364a9c9118e8714323ce44f387f716e64df485e89fd23ca316c4f18a69142a27e454090bb14223be45328e951e6a29f45308e151e3a29e458e8f3321da38648738b191c2e2ce458a9191247e384484f8e4b250a20049299271231a2cfc8ec530ba0e642740bd87e50a5628843f486fd245e05e43f583cf14e22a244f887e712e63d242d585a9182e2ba43f68ab30ffe4c2c7148e01083614fc8138f930aca462c76e84a9094a388ca09935b1c8a09d47b283131bba373c4004e29a48627c40bc87eb151205ec538922f0fca14ac3f48a2120e61f9c4b98f49182e16ac57485a90fda2acc985904b20164ce47198e6b231e3ce49258a19217a29a45408ef91e6a385458e894b202a39f47428e2913ce27f450a90bb14ca29f478e8f331c322c6459c919119161ffc37e83cf1d4e36ec8138f93231619f433a8edd095212942398c7b133a388c4ae937d21e6278c86a89f920ae284486c8e951f7629848748a7921be43b48738e17162a2cd47098b53169e4eb45b68b691c4e3a94a09935b04ea0c0c7e08c5b06c62004929918d26da2ea48718ea316ea4aac5b1535b89b2138423f87f721ae401476285df26b5504e27e923f0a9e504c81f4dbb93e205e43f58a8902f629c491787e50a561fa451090730fce25cc7a48c170b562ba42d487ed15664c2c3ff909d084e107c21192a70fee50046dd81a12446134c8eb829906c61f9c3f4923f0a4e41249188e37237e4c5489686b30602468475a5223879e3ecc94a51d78fce16a43f681a10fee1ffc2d5852b09a6132426891d7250a435c7a58e0d062248fc76151d79b161fdc31787e70fca0f3c91f85270a6e412491a88050c12475c9114dbb8fca1f9c21387f7280218bc211841f0ffe16a43f685ab0a561bf41e788011f6613f4293853709a6132426890611b764a8c99292238fee40147e791332222488c8df52a3a47e4a1486b873d1c1a3f44761831125ed36ee91f88010fee1f9c6dd86b31b7236f48df91172006412438a873d20b24a8aa00cfb1280237ba953c17b0ffe1f9484e852b0fd21bf41e781790fd60c0c3f4923f254e3ece2778fb2a617490c825900b267238cc735918f1e72492c50c90bd14d22a0477c8f351c2a2c744a587e5202a39f47428e2913ce27f450a90bb14ca29f478e8f331c322c6459c919119161ffc1e78ea71e1a121423d899f1f263e94888895d26fa109c20d8c7b1f6243cc4f18ef31b6636c486a89f90fee2dd45ad8c0520ae2844181919721b23a547e08fbb14c20d8c8748a79100239cc86f90ed20563a4c8738e17162a2cd47098b53169e4eb45b58b6716c642cc8718e9f17564c2c5d48ba71c3a4e0e73c8cb3183a4e0a839d09d02f61f9429587e9079e05e43f58eaf20e61f8c99a87ff248a1f9c2b184d3282e409c3348ef30fee0154181923f2255505e2138ef30fee48fc9e3c05506064c72922c17b0fca05e43f5909d266a41cc1e7924509124f1c7c993bb231619d4a0b5245a66a3c340bd87e50a561fa40bc87eb213a1ffc060899d1d5e1f8c9178a7113e2402c99c8a211c6639ac4a590151cfa2a2482589751d0a38a44f389fd143642f45348a811df24334922856726fa14ec2a089e30fda2acc4fc924b242a3cd450b8a1121e6431c85d8e9514ca298453e8a791e3a43b47998e1b163a3adc8a681a11d621f74708524582f6427475787e30a561fa402881790fd61ffc9228e830ac634b49d58800a29b1f9c028914ca35702347e48ded19730c9c75a533582f605e43f5909d266a2a2465c91ab1d5e1f8c29587e927563a0e3f6853b0acd4eae3ff836303421f9c02880c104f23db4889929f197a01dc19f93aaa3573abc3f1852b0fd21f9c02887ff23561f540608279229b3db48898567197a01dc29d8ddd011a1fb265cc80114e248bc3f2852b144227c480593391296405473e89751d0a38a44f389fd143642f45348a811c6639ac77c90cd0fd21f9c75787e320961ffc8d587d715d2030479c899d0ace4df429d89e30fda2acc4fc924b242a3cd450b8a1121e6385485d8e95163a29945308a7d14f23c748768f331d6d46ae75787e30a561fa402892450ac634b637e84d309a248fc6964eb7a486492c64587ff10021f9c0288975245e402c7538a710faa1f443eb8c1718f62ba406082791c3226747b691130ace2c6486a8cbd00ee023429d8b3920ae3adc6f692691566464486c82c319f2316c8738fbb164a494c70b90e916662c5486f8b53165e2d3c9d68b6d16d2389c752919b26da2dd45b98ba925562d8c7515335a48605ec84e87e51d5e1f8c0bc87eb248a41cc9178a7113e2)) (q (ReplayFast.packedGroup 6 0x2ccc5048a0724224ffa7f4cfe925e61f8a8e8c7ff1f463d043fa91d10ffa096490184d3099e13443f18ef71caa20043ea90630fce427c0608f7f04f2014483f813702723414189834723fa3db48898f9f1a66470c0c58ccd19fa32dc4018cf90fda397c01d8f011d720dec00e91a722fa335c0885063a3a21ff40bc87eb227a1fb43ff8f410fea395440087d50fae480c26984cf0fc63bdc266825918f6418c98392c102f21fac89e87ed099e35043f15307899e1f8c40087d70fda0ab46a0506382f21fac3f2913d0fda305c57487ff09a63d043fa84cf0fc63bdc4a59015201627c46458b411d4e300c8318221043e089c62d8b7324a64c1c060897327114c1e89e8d410fd94e269218ab30fda134495884cf0fc64bcc2668a2109a629c476e81c3017e267c98e8fcb1d8601140c580f72422256c4019389260d418e26787e3099a134c3fa8259057e0b140e1931d1f963b0c02280f705d634ba960c1c3018a02fc98e8fcb1d86011407b82eb258144f629d913c9cab480c8e887fd02f21fac3ff8f410fea0d8c1b0835f0fda14ec72a913d8b52159a72ac4d3099e1f8c77b84cd02f21fac3f282590fce427c0608f7f04f2014409b8139067e3db472a91c323fa0b1c36686c92222440c01e8429227a07ac0fa90631be1480e8e887fd02f21fac3ff920306c61fb429d8564a407490c7a087f524061f8c97991d10ffa27c40bc87eb20164ce44a587e5202a39f454482590ffe31ec6458b41245e29c475388010fae2ba47af8edd0386030406280bf133e1f9c4b990b51c9a3a144f38a211f964f3c9be89fd1c6634cc3f68ab313c6286c735924b020603f40c580f7231e27e485e8a151fce256c79c930b142229a48c990f314ca3a5454090d514fa298477c90571e3a29e479a90d91e6643b470a8fbb1c32439c58e90e91632385c59b90df16662c545a8904d1c262d345a48b6d16d238947138ea51d462ea46b68c03180a0ab415391e71e0a0c441a38df103de3fca6b6d24310021f5460b936d18b6494a7afc7ff23a21ff440087d724061f8c0bc87eb1ebe09e43f393cf1a821fb27afc7ff23a21ff440087d724061f8c7828f5f0aca21ac3f68d41a47e14ac7bd4d559b2a365c8e491331aaa35048045203a3a21ff40bc87eb0fca3d043fa82590ffe3e8c1e38eaf252a15942eb84d909c221ac29f85750ade15cc83887ed1f261b241b1836b1dba20049ee8da124061f9c7268d6d090a36e46cb9001247e3dea6dcd1ef1bde47f415f8db904ea3e247e790d70fed480e6d08edd04b23dfc13c92ed090e0c4c8fe82bd24061fdc8f78f89010e435c2f591131c6e47228e8d23f23a139561468293052e134c267907f0fc6045c8e18e552306075c9c68fc8a4d7479465a926b1bdd47463ed87ff0df6474481f9049018239c43f683630fa22002738c7e70fca16a42b38fc50ac614ec2a287e3239639c43f5931d00aa3e9c0bc87f71de61a9c3359410a3a31ffc3ec91d10fa220028e8c1bf1e821fd41cc91fd04f2392c3f34e71a396427c88c51f583d63c02838d071204d39b63fa81d305d6408c7f98f01043600ec4014f418fca3d043f6909d0ffa19f491f8e6d23ea1fac41b93410bb6392481f51f58a761592736d23f0ffe3e8c84e87fd0cfa3d043f687011dce20041b08e6d213a4d043fe867d1c92360c1e785db207e20dc3f5935523ea14ec211841f0ace13242688df3099a1fa426985a90fce39c484f90a3225a4a143fb923b0a4e14dc39c91d09cdb42743fe867d0e0213343f48e49099e1f8c8908ee709a213241e787ed1bb637cc73685a5207e20dc9a687ea9cdb376c3f68e6d0fce159c29d85450fd6444481384a51a7636bc73387730eea46c48da843702ce487c2758e051b0a142493a4e6d9bb61fb402882790ace14ec2a287eb1cda44446b38d3b1b5e399c3b98775236246d421b8167010213ac8e18d850a124b7a7a0cf410ffd4a76060903e9e831f9484e87fd0cfa0d8c40087011dcd460e13c80b29a97462488d53a59dba12c481f4d1da486383468e8df3164a32d45998b6b169a42cc5b393a4a36f32d46f951afa0b216dc81f52e39b12363c971507b899241ea7bdcfcb030240fa9dcc7e3099e4ee29a9c7ed0a7641a42d48f10a2934c948a4534f8a7a4daa9afd35f230d504e9928fce9f6b183c7ef4e119bf20054870535788de1fb2904c4fd24123b3a985d0bb1d3241ce50f924b14214afe59c8b5116a62cfc95f8b32a5c71f947d892e29b0717446c1509d82f205ec84e907326164d5c7088fb50e7a1f941e787eb01823ed42eb90271f261bf4a09934f09de19e48c5852b0fd20f3c73885d70aca4d4c91f85370a7614fc2ba856f0fda3ec479188010ffe16bc13c85b30b6a0b0c7bd91af236e1ad418184b527ba352c6da8dbf1faa460c8014fb58fca0f3c060852b0fd21bf43f58e71204e3e4c8c586790baa504c7da84ef09c6136433c918b0a561fa41e78e710dfa15949a9923f0a7614fc2ba856f1e821fb47d88f23033a382477188011ec244c494e85df0fc61fdc13b8f6d22264d2c1618f9f00ee470c67e8ebf0116088c4018cf9003600948be4fb589b213843f4928521ae3dfc3ff87f706260a046828fb525fa444c65e8ddd24061cd47e84e1182f642740bc87eb1f6605e43f587e50846107c20d842702f614ac9ab930b269e) (ReplayFast.packedGroup 6 0x300c9cb8c04a5df19ec8884f5f8fca339488886711fbd34ae69592bca66b28448618a0920ae162c99a52bf96a24afc5a04e979d2e3d7a843cedb1b7a421c8a853219d3e387c81b4eeb90021d6c77593209ccf3ccc8768e6699af1bec33d8f3ca4ef1d5c93b4f5d9eba37cc66b8e76a7071fdc5b98cb51d3d42ce8598cf89c2b38548be522da3d248b299bd12b06024cda9cfcb49273d42ae85587e299cb409c42e8f92a73b4e7467293829a7f10ac6f74d2b9c0a40f649a89371ce210746f74ddd9dba440a972c95b25ca3772956d3a321b13fc64a58ff09ffb20043cf8ffca61b129c20f91029ffb20042e08ffca3b347648be4e27899a158a8dcd1b90ea9434e8698e27261a2daa9d5cdd70b454a369468def126a10d449b51158ffa19f488a4d2d9422361274fce13275a2d3c5b48b63273a3a7c9c1d1a727124e0a8f4c42523d14ce634e86a31bdd385e9318e0324513a568ca8db8a5ff1ff433592fea3b33cd470a4e85a37a3a1488089e31d1e276486a816723b1505ea0b90e699af32d49b64e19a67a42f49838a8120a63be48668f3919fa46f4742910113c627fc50a90bb258229f478e8f331c32335c59c919113f2284474a8f5f14f243b48738e1726722cd49b68b53254e437c8748fbb21b2415c86a90f3126a24dc21884332455475e87991d69d07402427e514d9d8237c41b79028a55743549554e418ffa20043e88e410b821cdc9905357a5ca4d5a831d0572536418c86a4eb79d0a440294cd29924854dbe6728b6d16d24e749c490b3234e33e49b75063a0c643caa08d41120ad505e87692459422361453c5025a04a1fa299ad0d52547257487951a18ed237ba8ebd0d523ad33166628deca5f709ac97d4dbb9b76437a8ebd0df2557415c6ddce6b21d1373e8808e851d0e25d47b2d2b321e5438e87191a6a747435482b527d88de49f49d1535ba1be4e2a7bccf790fd9388e91f8533207d32e64008363197144168658d66a07724d481d89369e633f241624f37941204045034d099a122d628c3cc8d230d4d8e73c8cb326c533668bc8cd91f014c2e67e89fd1a8239f4742910113c627e450b8e9b260e2a0477c930b258229f478e90c91c2a45f479b8f311d2e3d7c53c90ed2196386466b8b3916a2439c70b9339166a2d345b690b319f2414c8668f39232a434c7dd90e921be466c70993ad16d2438c8d38e79183a414460c8cb32712339482690b1164e2c940f991049c5338dc7e752719c2e4ce459a92a6a4473d7c74a8e97143e492c86c4d9b84f24bca8fbc7eb0a76483a8ddcded1f9209341624d3d8fc643846fc800d001e200a953ce13169e4eb49cfcb6d273d384670887e2a41b1fac9068deea73f389c9cf531f862646aa9abc95b20c64d5c93e4ddda6ae37ba97ecb6326973a7c9c44ddba08a376c9aa52df9e66359e70c8cd6a4eb282491d8a06a0c725749d1895aa7530a5c9d451839c2e460a8cdd19b1c2642fc5a79062a20b2824503810f2209361674a8f5ea36b3ccc733d0e7269b386470b8cd72305504687990d49ce324d42158936a71b385c99c5105821a200a7cacf95106244128c1d33926d940069ab895a9b73430c74a8f5f14f243b48658e1919ae4db499c8e171adb439c8728ab121d2492c735d0d91f754fde9fb87e2a717384c5a793ad16ce4e745b191a71d3e39e49c48c1d196630649becc5b20a1495e29587e8a7ff1ff437d940ca097412c9ff522fa45e495a9d6d04b27594406880937ca487490c9c5519ba096490c8cd50dba09648bc880924321b54316825922f22024312858d22f2202412c8584f1ba45e440478d4f31a2023cc285bd101216d3cde8808f369d3b490c74e4e8ba2023a2a86ad10121a9431e82590c6a09b412c82650dda486437273ad22f220239d2709d04b1c2546669219198a09f44048274f21a45e44047904f39a0963ce27ddd22f1f75414e829922f1cd53a2691790531d113d7e9178a60a673412c58a5389a4862e9a99ed33d143142d685a89e89a834cf450d52c1a45e2992983d22f14d1335e8258b18a2fb412c58e51a7a4862ea267cd243175533f685a89e6999b316c9294f9f969a2cbc831cb6d20c5341676e853322393c2e12b8f0aa247448c84c535792ba48549ab507f864a0bac8934f1386220bb40ec830101c63c4a732d1891cc94b4e8c48efe9f3b1f8c6608f9c9e17075c78551ab9002021c8d551d9926a43ca669ceff1a263f02668ccd119a640a29b6d24316722cd45a98b6b2166389c9b691d9175242fc9695097a12e276a831cb49273f490c9cf4ce59c4a3392854d24b21521fa27f4d0b5220248bc825924313ce27f450a90bb14ca29f478e8e7d1d0a4df44f189f914223a545308a7921da432c70c8b190fda2acc90a90e721e6385c86a8b1520ae2cd486c8b4d1f762db48748e2721be384c5a4939f96d24e7a719c6c322214af680a92f90fd538ee71d87ea9bef38bc8798e6f12ba256c9c28cc11bee1f9a829d33d20a64af43f68e3326ee288295ed33d20a638cc9258a1ea67b42d44f8933ca097412c3fa92bd1fd21fda829ca1920a539563a285629def3f248fe52039b9a37247679294a5e73c0c3ff50b5a16a44064cf8edd133947c68f89100a7ff490c5a08b3916a21fd49178a71232e476458a8b6b1c2e42cc873936d21da2ea453c90e314c22d9c74a8b4d1422))) (q (q (ReplayFast.packedGroup 6 0x4afc86990ab08ae257473a54699a4a3fca765cecb0ffd519e84091d69ec709d47b154658fee09d47ba546398b639dc1809262a3af39f475b8e8f142a42ec53e8f1d1e66359c4f189f91422361453c90ed21ce4e3459a933d15023be479a8e1520a63cbc79c8b3923224afc869935d254e4e148eb54619b164794840936ca7431ffc1b193a11dfd517e93f895a997309cc13488011f9232e46f6545da64a44caa2dc669084e409a982d119260a3e9a83bc7e70fc60f9c83b93051ecd51660bd9166a6673e4c8888d9526654c167c99111260a4cce6d39332a75f438c7128ea12696305c8609279275d515e8738d6d15663d949d153d184d24f42a2ac01122ed39ee5b390e31d4a2d8c9348e7aa01f403c3f450778fce0f9c88c51ad9b1a364499452bf96724afa9b9d3731fce1fd28b5cec100aa45aa72dc2691e553d563ff82fb06d23d52844c2eb21113b8677087f69ae320046b88ed2a1fb14cc3f74d719ae2490265bc279035e06a43f684d3213e133c266830306021f8c3fb8051225a1f9489e8f6d222633d40378077196e3e2477b87f51e820f3c77f902721fa396c2be85dd064648f48d68e0908de02728b9d09f250a0e049f087ed0a761d843c187850fca1d0c84f84cf252237946c0871f22e614dc1c087e322e2108c20f8051100a11b48894d758ab61de48ab8d7520ee1d0a74acf391d2947be8f78ed70585514e6d48db19bde36c49944da99b4236a48815451a0d23b6c6d09102a28315148a053f5a7ea3d82a27cecd27b948069008efea89b1d1c3cd544b878e00f43f15449a312501c8ee5075899241d297ac14725e94e2e8f2938aa88f34847f9544582063f9aa21d189280e158a923cfa3248d47263fb86bb23de46fc6cb91c8a883498c9c0543f820644b2a1ec7ff06223c128f4d1e91f793aa6a038566a82349a49ae50eb92961f9487690eb15163eec80a941121b132be1108fec9c7b0f1c1e787e30fea00f471e4f699ed232bc754543b94224e8c4fd4f0b80ee3c2a9f4d3e9222546ae8d58f82a703316c60b87f5168248445a68b2f16ce2d248718b632696430460e90dd199a39dc78c8e9319664e02955d42d20a944362168dee9fd73fac3f153038fca19e498152ada1da43ac5458fbb20164ab2806c1d720194a3667e905715023be479a8e1520a6433479c8a15217629f478e8f331ace2ce48c891bd1fe23a1c4f189f91422361453c90ed21ce4e3459a936d16a64a9c8f290df251a4432933d33d15023be479a8e8f142a42ec53e8f1d1e66386c829918f218e359c59c919121aa27e45088d8514f243b4873938d166a4db45a992a7196a437c93392aaa873414c8c78f39237a3a1475b90b513f2415c50b8a8121763be453e8f351e3a38547998d67167246447f88a111b0a29e487690e7271a2cd45a992a721be43a47dd90d9274642dc4ec8167126950de65a8db89f2b444c7ca826b238550d66018c05268f1ad435c8ed2a05f40bc9a352b58a864ad2a19d18b27be4442a18ce031ec150be7068ec0a85b036c0718df0a85713c48a85055a0aa1fa29a3cecd065241149a38ed2a84b50943f250119ec240428f3cc0323ce3012a14d38916ce30748718e78a84f46348cd4ed39da61faaa12d10310b23e4aa11c4df07824a52787c7f50dfa016402887f71e1e1f8a81cd0390fd947c67ce91f0a84314ec2b35183a13247ac161522fa45e460a856d0ad22b5506e8b38d1b21313c3e31792dca70330649c04f9d9f3a02ca74ace151d293a9e7499030999b33347535253a4a63a9a818d0311d4d39ce7398ea6a3e71bbc8f95397a72e0afa7b9c71d0e464232886d0e91d1639aa73ad0b11cea3f4e5a58b691d4138d650a8d40a367278c85a53cd884648aa965c3c7259642327cfcb371e66439c5a88d67271a434c5998f9ea02f09bc1b08efea4130f3c9044ea19c4a3a82939c7eb1b9649ca6f4c46924194f4617d93d0a113094484453678fde05dc95b52dba5b61fba831ccfd142a35045408ef91e6a385474c8a7d1e3a3ccc6b38b3916a22dac85990531e5e3ce48ca919726da4e249c68c1d21ce39e487690e314f22d9c74b8b4d21b2418c599510188ce11b484952c19d6a347c89d53079e1a0a047e753ada486384e70993aca2fb14ac80c53278fee18c499351a78fea2d0494d904d1c4933e63078fd4a7831fdc31893c0a817502c3fe50bd8b92171c8494ea19d4643bc60e90c1233b4d2c8ce8ea0a1731fdc5b9922b21713a6e2798f92a173438c5b18e7b9cf24d2c9d7d3af23313a7674e8e7aa1bb437485c5199a33242e2877d0dd21dd4e268cc90ee9d433a849c44d419a823a6a99ed33d2179415e6a090bca16b42d44ff4e8fa16a27f267eccfd13f9435686a8e8e9d173a2c82b4ea59d4a33e2751cea3234d386e70d917c9d373a6c98350bda17a4c1a74cce99258142ee85d92c09d0f3a1c8804d4d9a9a4d9a8a6d14d0fd94b3662992cca5df4bbc3f24d73a7961ff2986d30d0fc94b8e6c892e2a0ff41fc3fe53fda7fa1ffa768cdc51da15076a0e87fea5734ae43f752339dba48ca91bcedd246d339667287e49b37366c3ff4f959f2a1f9a891d1230ff93e7665e8f9ca26f44dc400532ba3124caa677cf0d19dd396e8c48e5aa5134a1497b535d8fea2d0494d8f9e9a5b29e44fc8d2ca81f199c7f1c6711bdd48b68f2922ca103) (ReplayFast.packedGroup 6 0x359c8ca92bf21a652d48c48313280e51ec89e8a7921da439c9c68b351aea305c06082791eda444c7ce91fd00de494c683926926ba470a6bac4f70d9a1b2488854b5a1fa03042778b410a662ba45448ab114421fac3f6894b0fca40546e794b320ae3a248c78f390a761fa43ff90fd0fea52ec3fe89f12016278c4fc8a1721762a0c77c8f351c2a465426884cf0fc63c4c9588a111b0a29fc78e8f331ace132463d8c8b18b652d40bd8a7114f243b4873938d1aea200473985c10faa3a4c8a98c170ece1eb47228c050fee2dcc7ae4d758fda1fac3f487ff0fea52ec3fe84cf0fc613dc02884d31aea3e763f18f9d04b220548f84d758d921b3488854b5a23a52d489154bb8fea52ec6ba4ffd90023d847fe52398fee1f946729239084e106c7ef933919f152ee87e87e90ffe1fb43f584d3099e52ec3f1880100a220543f280c11f3a1f6433d8ddc9f3b1f8c13c91fd050e0a348e18f6d1f3a3bdc1298f171bfa462489e4d758fea43f43f487ff0fda134c26787e300a235d4a5d88011bba3ab43ec91f104f2094c420824d1dee520c8e74ddd8fd2133c3f1805109a243f43ff87ed09a648fc851931d225a1fdc1808eb9018213bc88387ff0df6133c3f18051214e1cd429b85331b0248fc3f687eb0a76388c8d7911f1ed6522c8aa8ddd280a37846f1871f1f1e16a48b99171069e35a43f28eff08464b4498350a7899e1f8c3a1923f250a4c72a5dc7eb0a7613bc9474d75899e1f8c02887eb0a76134c8c580c11aea522ca5d827923fa47c440090610eb61f443cf90a6a97719ec3f24d758182416471151f18fc64bec13c93e7238647c26eec7eb0ec2441c3f6853b0e8a1ddc6ee8d7504f24cba6eec57b1bba46ba883d0fd0ffe030413c910729763dd43fe5107899a1fac3f68f89220e1fdc31893e10e7e14cc79e88011f6e0b0467a929f073248fc81f51cfa3863e7267ac7e90c621fac7c487ed2312057489e8cf500a2133c3f14fb7858214ec88f911d1f6e0e6477f9189280e512489e91cf0fd1441e3f587ed1f1214ec8838871099a1fa4181805919ea16a47ba87fd1e0e51fc2b351078e7e441c7bad4b71f12133426787e90fc63dd47d787f4a20f3e3c8c49365220d472635e91c89d633ac43ff4d499a92353a800cd8b200135363f584e301e139863f587ed02963982731c7e30fea076c731534d9eca4d328e4cda12391525ea4b87f49acb36346b24d4f9a9e35329c7d38f0fcd3e567ca87e6a66f4cdc3f44e338d8238caa2cd4590ff93a0674088009ec73d8c3ff5095a12a1ff28f9d1f30ff9405e80b87fea4e737149395277a4ee1ff2a60d18b0d0549f6234927ca66711d499954bfa3124bda7a5cf4b0ffd52f629987ee9b9f39f46e750019b1e4002a5dd18b29721fdc9f687e4a97309e498454b784f24f82a5acecd1ed5375626892911baa4b12a59d00b236552c682c85b9225152be5a0939ea5fb4bf486054ad8fd61fb429d87e526a6109c9c9904509e236948134fe9a01629c44f88fe90a562882a55c7f716e647949a65001a00251e43f3549b9cfa3adc743949b12e952a681f81832259529e26792aca94b108c20f91be99631f8c3fa803b22be32c478054a385d60bb476054a1899e05ec0bc87eb0fca0f1c95685650ae63392a1dcf1d21a22a2c53c900b28763612a4fc11922f15276a038564a71f4e3c03b91c31f8609bc88952ad878e4a529f8c7fd0eb64fc2696d0d51a5a4ab2a4dd47921e55266a3a8b4124964cf47448a811e5e3ce48ca87f5291e4e7c9d18fe721e6257404c895aa7171fdc5b9938aa92f0c2c8118d191fe53dd63fb83031ee93dbe3f185eb1edd52565b3933d150233f450a90bb14fa433c79a8e151e3a3ccc6b392bf16da42cc7448f2f1e722ce48c890d31cf64ebc674938521613cb679687fca9271f8c26a85ef1edd52463f394811dc6445c1ee83e11f3150fe3f48045287d4d8e3f781a902ee44a2751c5a9256938967128ea3233a4d8aa47d475254e4e7c86f90e91f7643645048a07021203ec7f3548d9dba4c5a9fdd3fb1e21522e7689290998b1ffc782816304fa3312a44d0df1e424acc5595487a746430aa42d1892241482e3f383ed2415520e143826905813b6676c87eaa90336f46e18eeca8bf517c4ae547f8ffe501c9b2522587ca4892a3ed00b13e2475a9f8d3f10ff951eea038a70a8f3257492f895a9ecb39f475b89e313f22844861924b27463d943f652459e66432c55890ed249649129cfcb37165e2d449cf534d99fa39f475b89e313f2285c6a08a811df23a6453e8f1d219238546c28a7921da432ca2b934c9ceb33f473e8eb713c627e450b8d4115023be45088e9914fa3c748648e151b0a29e487690cb1ace4afc59a947516da42cc82990cd1e72465486990ab1cea256c79090b128ef384c5b493aea8eb2d3c5a690bf165d4f569ea8fc0a1033c6484088009a07340c8bc54739e1a3e8c77f5141a6da33326b2c7ed1aca41bc83491409d030a1c74054718fce37bc34f93289cff1d1c73f52718fda36449fc4dbb8fda2acc9258dbaa1cb437c8729270a8df1ffc18f82731d9551963fb822128c951b633d8677182e40eca33546b8ffe0c0488d4e759cfa3adc7478a15217629f478e8f331ace278c4fc8a111b0a29e487690e7271a2cd45a6933d15023be479a8e1520a6463c79c8b392322)) (q (ReplayFast.packedGroup 6 0x14cc3f787ed0fd645bc3fe94bb247e46bc711920323124bc43fb929509c2435c5748ab115121f9480a894b1b9e52cc4f8900b13c627e450b8d410abe29c45408ef91e6a3854744918f1e72169c51090bb14fa3c747998d6716724644a5b8b7318f6322c60b8f7f04f2096417d932f1dfe47f47f68f2719c20e648d18801199a397c65d837b235239645ac904b180a50d43d687b9203d4bf63ff853322de1ff4a5d87eb1c4614dc901947f23124bc43fb929509c2435c26f84dd16822ba45588a890fda1f9480a894b1b9e52cc4f8900b13c627e450b8d410abe29c45408ef91e6a3854744918f1e72169c51090bb14fa3c747998d671672464495f90d3296e2dcc63d8c8b1b8e32d493a8b6b142242cc6c28a7921da439c9c6910716ce438c73191271faa305c13c8eff23fa3fb41cc81f7199a2c948778b2f183a2d2497e4fd59b8e1f943fb8fd519c9398e12c87fc9fab106c20f842726723ef47ea91331b3e398c8dc8e64a74f14cc91f911ea8ff52ec3f587ed0a7615948b787fd0a6648fc970516fa9761fac3f6916f28fe1fdc9d385c110023ee4711547f8ffe0a0429d856d0aca169ca3f87e8a74f1fac3f6853b29761ffc8b793a70fca15b42b285a70b52501c3f482791fb63bfc7d19171221e056c6f3510f8fc63db48878e371fd617ac6f4516f8a661ffc13c87e50ffe1fac3f694bb274e462485187ef247e46bc81f92f10fee45bc2d487470a763c1c9978eff250a45c46f4911300a21f8c7a88dbd1b8236dc7ea8f89297252dc31882c123160e647204f5195d22ac454487eb29761ffc9d391890fda428c97887f722de157c538852b144228244a587e5202a373ca598a15217629f478e8f331ace3c1c180900b13c616a44ba853b0e8e1fbc91f91af265e45c46f4895b21e64e8c4fd8a111b0a29e487690e7271a441c88980511c6e3d445a087f50fc6011c0268c5b250a4cf45408ef91e6a3854744918f1e722ce48c892bf207e2dcc3a28fdf241a411490784651ac21de43bb877d100240c482e90a70e8606b470b81af27860f141df8d811fce39dc91592989bd311bc6f4516f8fda428c29d856b0fde09e43f6853b1e0e4cbc8ab916f235e4d64093815b252d428e29587e8a74f1faca5d87ed0a764e9c85187e90b4e15aa978d2f10ffd428e3f587ed21464e9c91f87ff15122ac45389053231e14ec4f8900b0df633f42958a2120ae2a0477c8f35218e37343e887db0fb2200481887ef15d240fc60b91af1c2a09e478c8ed124ea48ec50a902521761fdc5b98a7d1e3a3ccc6b38b39257e4644869915523121d1c78387890f164cbc3bb8eff202e3cec18093c31db2454c8228399072e0e4c62d8e1709c647f416182c11cee2cfc7878f89225a4b7427987e3227e50b46d68d1d26a643d47b68cf7238545563f594bb0fda14ec2b24dcd8ffe09e43f587ff0fda52ec85193a7247e388c295853b0a661fbc82c8ed1247640946e68df3265a20047679155240634dc8188e3b0ec635ec5588a8914e227c48058cfd1442415c5408ef91e6a2ba470a9053231e431c93a8a15217629f478e8f331ace2ce48c892bf0a6e35f46ef91890e8e3c1c99792c31dfe4b94180935327860e6462d91bd1c2e25d46018e771d6e278c4fc8a111b0a29e487690e7271a441c8868e1321be43a47dd90d927463fc487094a70fc944365b98b6d2166434c3fb8b69248642e48f2910c9bbf1fac3f6853b297615926e6d23f0df614ac3ff90250fee388c6e68ddf1bca3ff480f90a78ffe3e2413c94b9296e18c4160918b07324b4c7c753a7a1461ffc3f693a7214e14ac91f80df00a2406489583011d71429e3f18533274e145c91f90a70fee1ffca0390a30fd652ec3f6853b0fde447c81f91af02b23fdc76887e524760f1c956912d225e480c8468dd71c6e4a146f591c51f121d04318827905824da47fe51c5a14e1fdc3f291c50ffe0f1ca038fdd24724c1c3e88eff202647f29d3c52b0fd1428e3f594bb0fda428c3a2853b274e45f43f485a70ad945f685387f71dbe1f8c91f917ca14f1ffc140947ea74f1d1429d8564a1471d143f594bb0fda14ec28285330aca1ffc3f49407214604647bf50a38fd21d1488f8159214641943fb8edf04f24e9a6eac7ef213a030488f54bb899a52eaa02c7eb0fda14eca028dd4a85750ac7c94e3f93b23bf44ed4dcb9b8a372c71f5107966a51d2a5dc7e5297643f48838533214e030429987e90ffe1fb43f5853b09a648fc85191af223e42743fe948b0fee13bc39e85370a4e48fc1e787eb25c614cc26787e30dfa1ffc3f687fd222a3e94060867d0fb2200471191af223e409c7b5841f084609e43bb8fbd196e40847ed50a7a9761fa426787e300a21bf487e91070fda1fac29d80c1214e48fc8d7911f1baa501484e855b268152ee3f687eb0a761fa43ff90fd0fea52ec3fe9107296a1f9426787e31e26014426884d3247e149c29b886509ee428c84f912d214e1fdc9428eb920c220046ba8427083e108c20d80c1235e3e746ea933927821c7c6f092e69aeb33947c98edd1f394d662db9358a96b43f43ff94bb0ffa31ec5a087f50fd2322c51087ed0fd6316c5588a8909a61f944a58533202a2ba46e794b320ae3a248c78f3913e2133c80584d10fc6278c0288f1313f24ac450b8a11217636145418a7f1df23c7479a8f331c2a) (q (ReplayFast.packedGroup 6 0x4c3c76e8de6a33b037c3f1919d1dba4934987519da33a14cc3f7817b1bcd49368ce918b0a661fbc07080d90ffe3d546f891e102f60c5476e80c1249a1fd4175835d065e0c943f584d301be1f8ca1187e70f0a1f443ff83150fca0f1c33b92ad1f263f7c2bc841f1c8a524435087f6a6cf28842d38ab2a33b14cc3ff919d0fce157ca03815926ce20047a581251eb14d9e3f787d127e21fac0609366a33b14cc3f7919d0fa24c340cd87eb0abe4fc2986c1590a66417c3f7519d9002469c8ce87ff06c6037c3f185330fde3d2c7658125023a48947868f59207e03040a88edd263240a28cec5330fde055c82f51a783424efa957c7ff06c6446a728c9fb20164e8a7c8cf910a76394280bc5e9202d482e3f385ad2415405e3a590f8a96f15cc26c857d0af215943a591c69a6315f42bc93dc9a174d943fb541182f2448a693ce2310020c943ff83631d76348468c91e120be20043ff836302f6427475a8e4723120d2c75787e3055a3fca8f0c7ff1a1e34344009263064a47843f681a106c63aec6938d191a422764a088df7a47e174c89454118ffe20043f68363034250441a78e471c45366e6618cb8a823316c40087ed03421ffc1b18eb5191640c463d8e931cee504429587e8a35716b43f3880106c6416c18991ab289150464a587e502f21fac80a8e7d213a1fd454489f102f629c43ff87ed06c60684559924b1e323d8c12c828d0fee2dcc89383131f92330ca088fc11b360a9415487e712e63fcc60b85ad0b563adca498df714422ba493354119296048c08c8a21253a1f9c4b985ab15d240fc8eb82af182d4a76299929ca3c320048f081a1282216a43f354118182388a8f0c5a510024784851817901824ae28f0c5a90fcd439699e91bd1d6e43cc86a90b5142a42ec54190b713f628446c28a7f219e3cd470a8e891e5e3ce486c8fbb14f643447998d671672464495f8d2d21ca3c9e85b90d91f7643a478d93dfa0162a2a755cecd06523aaaa44ce2f274643647dd90e92911505688894151f25516ea2d87e4a5e348fc0e853bda77a3e3a705d18905663c1299ad11921ee33bc2b34dcf99863f22a3fc19b1da53aa68c48ea8a74f3b347404dd59dba4442764cf0d1d913d6e3f38f5b1ece453c25291bea5d3462497450398a8e40e28e3cfa3238d45aea16916a9e9b3d343ff54bba59e44428b7c71f0e4a4a42954d08925514ba68c592e8a97b06a40d090a29c871d14721538f80a24e3aa4ed1892939428e85180c12979428e851916f0ffa52ec3f587ed0a661fbc6ea87f5274e41ac0bd8de69bab48fc6ea53a78a661fbc8b787fd274e42742998ae915622a24a3f855f14e21fac3f687e5202a252c6e794b30ffe45bc3fe89f12016278c4fc8a170b4e288485d8a7d1e3a3ccc6b385a912ea4cd46c28a7921da439c9c68b351a822a0477c8f351c2a3a248c78f391672464495f90d3231231ec6458e0b078e1f8c0288f0b25e2305c13c93df1eda3c9c03791c323c25042978c7ff15121fb4558916f28fe252c3f587e5202a14cc57489f1201616a42d38a210abe29c46e794b313c627e450b8d4115023be479a8e151d12463c79c90bb14fa3c747998d671672464495f90d312ea4cd46c28a7921da439c9c6910723124bc45b98b6d2166382c1e38d0b16b234c4a5b82790ffe316c8c490170ffa1f8c7858f1300a22d044ba92f116e631ec6458eff1eda01bc8e192af25360944597907f169237c45b48f371c22438c7178e79274643647dd90e921be41348d3919d1966307c86e930d20623a4c73b90511c2e306c3a58e9d26ae4312986c39b1c4552dea3f918925e21fdc3f2894b0a66382c68592130ffe45bc3fe83c70fc63c2c02883cd07861fac3f685a9296e20042e087d51efe4a1480f8f99083e129c986929304f219c493e91129a631ffc17d8d312235342e3ff91891a160bec7bf4d0b95d22ac454487eb0fda40546e794b30ffe45bc4f8900b13c627e450b8d410abe29c45408ef91e6a38542d38a21217629f478e8f331ace3a248c78f391672464413c8d0aa66b373c4f189f92669342e1e387e300a22d042af8a710b5225d42d38a211b9e278c4fc87fd0ffe462497887f7296e487488992851a16200481587d51cc6407c9c687290e56439c88090ed12ba29e487994871b09342e8c492f116e62d043ff8eff0fc601448898d0b0ffa3c2c7b6806f1bda4a6c5998b4d16ce438c1288c5b257e2dac8598f1312ea28846e78c7b19164abc83f8e791be23cdc7088e2f274634b486c90e71f764e348748e63165e437c8158e171692469c818874b24864d2c86d8e929e1709fc78550db92ea09e478c8f6d196601dc8e18c1f26ae4a6c82890db1835398e9788b73220e2d9c87192bf16d642cc3ff87e300a2434c63d8c8b04f23bfc7b6911318b601dc0378d0b1bda49a494d8e79165e2d245b1934b1966307c86e92531cee3a4c818839b1c455046a088ccc9c174e9c3ff85330fde45bc3fe87e528fe462497887f7296e52ec3f587ed0a76480c94a84e109ba137c86b923f0a6e46bc7058ecf1cc63f5497e8ecd068609e48229201265e47f420f880127ba3ef438e86bb228a14348044e0b8ffe45bc3fe94bb0fd614dc901947f23124bc43fb929509c2435c26f84dd0fca52dc6e8874b1c16339420d841f084e3f7c99c945c9c1751fc3a58e0b0ffe) (ReplayFast.packedGroup 6 0xf1ca1184dd09b2138467290d7083e109c20d88650a6e481c99c93270e963f7a8d5c17b02f21fac3f690a30fce4f3c2d4913d09ee1f943f384ad29763d7c34f91609ba720040bd8dd30fda48fc0d0929d0fce46ac8c48e4d0fd2349c98f51aba356374c91f87ed1002068494e87e719721fa40d090411dba4e8265cc8011ba61fb41b181a11a4e3bfc7a58cb906023b0466151ab9002374c3f68363034205e43f591ab23c21fa498f929f268632e407e8cc2a63f20043f6836306220c4c19f8ec11b9f373c75a4dd3900205e46e985a70b521fa43f38279018252f485192f3253a0d8c0938eff263e444a6e9c1790fd605ec29d88010fca42743fa8ea90ad6416c26984cf0fd21f8c789923f1ba606841b18d27253a3bfc76087e71e1a44b471b9361276641226e9d23f213a05e43f587e502f6200429d8ea920b61fa42b584d10fea133c3f194651e26134c85187e71ba648147b38edd0a6641248d78f4322ea51cc8f1505ba0b640d2a32c7f706065192902c5a9240a0c0c3fb928508be115429d81791e7e367423a8ef31fbe40b46d2942a9e7f05e4851845f0b52481479f8edd095211c48d784ef247b1fdc29d939326aa48f42118d9f1d8a149c3168f5a9e7f16a490284f72975374e2d4906b240a374c29d8ea91e7e1f8c97b8f051e9648fc897c4cd0fd2134c29d931d225e48dc8d791ec9a1f06847114d3582f22a240bd8a7124960c0417d87eb201627c467e8e3515023be450a894b0fca405473e87f7278a1fd412c8c8b16821a9c7028c171e320d8c0d08c5b18f62dcc77f8d3520fe09e4760901d12e6343c7748f651d6e33a494d8e9913c632e453e89f920563c748648e23038a070c5748d231c2a2cdc5a8852b144244b46c292451c6e29e46b3931921da2ccc559902928ae2d348eb8cdd271a2db473b8b2f21663a4c5a4918716d240dc70f939d209a52246fc930f099e36642b253c59b123634779909d0bba1ff433993c49a1f343c6c48d8d0fee3bcc7028ded029a330c0cc8cbd1f5a33042d4914f1c6e0fb41f387e3285a3e5c729917727ee44b472b8cad19be353471681e4a6e71f9475e842728e152eea5d8f92a40b14ec2b34faf81823e247d79204a7134afc86987f716e647949b68b6b271a42cc873938921da307453c8e791b0a438c5088b671412281c8548b4d021a043c9b98b32a0e742ec8398e98a24b44943fe4d3f883a34fa981cecd06524562673c7ef034244a293dd0bb1d3228849bb8a10a2134b646f74f718fee3dc4884821d24f549b66ea926d1f254d0e3ff880123c2407495753e5a4b64072926c5330fde1ffc926819b03421fac40093e523120c5484a93f110e61ff29f2c5330fde49340cd87eb034220049f287fd0df6157c84a53e58a6649349f287ef0336068440093430aa61fbc0bd87eb247e4b846ea8e4909e61fd47e38ecd0eb6448a7acc7d10f354d0e29987ef02f61f94926819b23163d540d093e52686396c7ac8e0719ce1b1c360867b10ba19c498186c52132459c3fa8ecd25524f74769852b251236fc91f8e2925ad339e29987ef0ffe1f94926819b0fd6396c7ac8ce919ce381c9a187f70aba154c844918b1eaa05ec9f2919d182e33fc9808eff250a40740c0817d02c6483c84c91831d9a3b740e080c122a641143f384dd09c6106c2d691771de64b5c77080190fc5483e7d1918b034220040cd87eb27ca1f9433b878f0f0a3b5490792472106364c21e87290e5647bc06087e7294a48c267fc7ff0a661fbc3f2924d03361fac9a187f70aa6068440093e51e1a09e43f38cff0f1e1e1476a920f1dc6520421e87290e56529488b4cff8a662ba43ff82790fce16a455987ef249a066c544924b0b5a288499e87eb12961f9480a8e7d12e63adca598a1521762a0c77c8f351c2a3a248c78f392016278c7868e5b1eb233a467392691c0e4d0c5b987f70aba154c0bd918b1eaa06849f2919d191631ec84c8ecd19fe3acc8a99045164a137427184e1087a10fc59b90d723223b843f193eb0fea2cfc33a941516a251e48f290d316d643cc8598e511422361453f8f1d1e66359c5998b4d16ce438c73c8c1d21de33329f5c17b22ce4aa4a51814122ee058c00c93ea9dc305ec8b387e71c0e1fdc1f38ee1222e1fd495494a3028245dc0b1801f0a6e3dbc91a91de9cb7396c3ff4f59a33a14cc3f7817b249a1f940cd87eb1eb2058c9a187f70abe1574844918b1eaa06849f2937120da1f8c3f383c720ce16b49dc905d0fea4fd484c91671bce529c72e94a305da48fc06284e3067a37c496b91a522ee005c8c053f590021e3c3c2932d24823b52844d18b0a661fbc0bd87e5249a066c0d0880127ca4674a0d867d0f1e1e143fa908926861fdc7ac8163265a3b547048ee326e24fd27acc7ff028605f47ab827304d237b2926c5330fde49340bd905ea49b49343fe86fb1eb220042af90949eb31ffc1b1946f1eb23b2c13c87e728d64c347e485a919854c363ff8f591d9609e43f38f4b06c64c34960901d0b52496a986d24d0ffa1bec2af9094a6cf439c9b38d6ca8d714cc92687ff0ffa3d64765836328d63d2c37d8ec1023240fc15392c10abe42527acd4070ffd52461538eb4a49b1fac29987ef02ee417a8cec0d901c214cc3f787ff233a1ff418a817b1eaa37c4926918b283549368ce87fd0a661fbc0bd80df0fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0477c8f651d3229f478e90c91c2a49146b392bf1b0a29e48769457271a441c5b690b30fda2cd45a09053219a3ce48ca90d3191640ac76e81bf1a6a32c463d925306c639b477f4cb1a056402c3f28e2b196134d61818b7306021fb41a7949d06fa31ec7bc93811d8140de6e991ab213a40ac62d81790fd62a243f2894b02f629c460b853315d21f9c9e782fb06062dcc2958a21268e4d2473b87ed191642bc739918706c639b481b8eff069e31ea9a3c30316e60c0417d81790fd605ec3f387e5279e1fb49258ab3235642743fa853315d22a2453889f12016252c80a8e7d12e63adc4f189f91eca33f450b8e9914fa3c742958a21248a359c6c28a7921da515c9c691070a6e149c91f8b411a822a048298ef9219a3ce48648e15232a322c12c8c171ba6381418982731dfe3e8c1b193471a6a3b7405f80c51dda3a6ca55939f1c3240b45938da328f13a6e3f287eb180630148c686b50a7e106c74d90fe9ddb402c67e894b0fca405473e89731d6e278c4fc8a171a822a0477c87e71eca3a6453e8f1d219238549228d67257e361453c90ed28ae4e348838b6d21661fb49258ab31d9a1d6c3b4912728f20bac70c8df118064634776841b1c220f1c7c94d35a50a2acc3f691ab213a1fd42998ae902f22a240bd8a7113e21fac805894b0fca405473e89731d6e278c4fc87e71eca33f450b8e9914fa3c742958a21248a359c6c28a7921da515c9c68b351a822a0477c90c91c2a4afc432923f04b2305c6e982bd27c240fc1139059033e0674a4c8c05286a1ee43d68742a68f39cc62d87eb0fca4f3c3f68ae92056305c5448e77199a42bc63d8e1f0eb61f446588edd20920b0c82c9347210532c65388cfd12961f9480a8e7d1d6e278c4fc8a171a822a0477c8f651d3229f478e90c91c2a49146b392bf1b0a29e48769457271a441c5b690b3279e2cd4878947921e64e8c6dd8cb1231a37bc83fd1e51d3d32c629f8ebd0f1a159276fd1ab213a1fd42998ae902f22a240bd8a710fd6402c4f88cfd12961f9480a8e7d12e63adc4f189f9142e35045408ef90fce3d9474c8a7d1e3a432470a852b144249146b392bf1b0a29e48769457271a441c5b6830316e642cc18082fb250a4f3c3f688651916096460b8dd316824d2476f81a11c4602fc0628e6d06c6489c77f9189068e527483a8f790206047409080f71d82200c7068df32596524c89881db196139b68d5923f213a1fd429981790fd605ec3f393cf0fda06848248e2306020bec18192850a5609646e98f0d07060e041538e6d20fe34d47608df1279245e4668933724fe4972736c5370a4e21943f287eb068a38ac3ad87d121e20eb491a872d0e8618b473684f32012107c7c94e6d8fd64a5485e9093083e456a76fd02b18b639dc3f6924b156627c480590151cfa3adc4f189f91eca33f450b8e9914fa3c749228d671b0a29e48769457271a441c7398ccd215e31ec70f8e2b28be420487993a31b76384c5b4939d209a42c49088df11c22529c76f8ece9f5733341b493498fda492c55989730fce402c80a89f1269138ce7199294a693475c6018b41201627c467e90151cfa25cc75b89e313f2285c6a08a8120a63be48668f390fce3d9474c8a7d1e3a432470a919515663ccc6b392bf21a61fb492587f51b0a475ca338a79180a49a47b790ed05223c4c8739385271a43cc88393a316da36ec8598e1316d23a8482690b124224dfc7608df1285a529c008814d26913bb63f389731eca33f473e8eb713c627e450b8e9914fa3c745598f331ace1fb471793a3244629e487690e7271a2cd48838d411502414c77c90cd1e72432470a9195257e434c9259489291e384c6028b691d421ae4a3c90b0a92b441c67e8e7d1d6e278c4fc8a171a822a048298ef9219a3ce48ca936d24d24dfca4494949dcb09cc77254959c265252719c5731f25444e5388f33248a2acc8898a20a94314fc9b5529da1064a72889c5a720d54d3e3f584d9269d46ae6e9817b0fca05e43f591ab22261f8ca5384cf078e528467285730aca52742be85790faa3d3c9958e331dd9444e889909d0fea09648d5923f0a6614ac3f48fab1e263d8c9508fcb1ef603dc76080bf018a39b2889d09d0fea09648d58dd30faa05ec3f281790fd61fdc3189113095a1a9484f90a11b92380c26c84c920f6480c83a853d0b5a0f0c1e6944b23124dac3f4841b087e3c4c3678ed71c56367c92892851e0a446c15a83691be20bac8938d2522d1494680f9251250142863fb86a50fca12b431887d50fd648fc29588650a6e1fa4789942f203e3db483087290b921ef436786710cce48d485e8e82a85f1fa494290d7285e3f2a84fc7f70fca09e40608533213e428491f852b1c4641647b692851ef64fca7b6c7f70faa14dc29388650d4a1f9425686310fd6407c90387291eda3d7c672841f08465294a094f6d8d4a1f9425687eb078613cc7b6936b2206456c29f86710cce1b043da8def249e4a4c8a44f6d883610fc36790171dad42863fb86a5095a18c43ea87eb09b241ec90190750a7a122c90e936b250a106c21f8ec521421b3a889d09d0fea09648d587e704f203049c7c7e70fea48fc2958e230fd20144a0e938f22263db40c28ebf0052009477f942d068e47d284fc6310faa418480f923f250a427aa50c7f70c621f543f281790fd61f8ca5094a7099e) (ReplayFast.packedGroup 6 0x41c42b28ff5083615e42be93dd23de0a447028d9f1f86476c7f54ff5a35642743fa853315d205ec26787e502f21fac6e982592596030413c92ed05863ebca5383c715122d044f88a71182e322c85187f716e632bc9f48eff1f460d8c838856b0aca409c3c68d990a56388c82c8187208a16bc7fa87690d0a5302838c7f709b2138486b853f20e215cc7348f931b4247bc35e86bb1aa94fa63f283c7099e492c805894b202a39f490a90f31d0e278c4fc8a1104f24624189834f288652741be906718f614ec81c85731d9e2acc7c98cb5090e25d49f4808724d23f248318ccc995f136426782791efe3f048c4949d23a2419c2b78575238d4b2e8d5909d0fea05ec3f281790fd64b2c3fb9465060638e465787e323123b7426783c71f654b2e91f92cb099e1f8c9e3817b2596134484e87f5099e1f8c78992b1099246ac2998ae9129605e43f5900b14e214ac51089f10fca40543f38a8912e63d946c28a7921da515c9c68e7d1d6e278c4fc8cfd142e3a6453e8f1d248a359c91f8d4115023be48648e15191609646e98b73259e40fc97b905923120c4c89e8e4b0fda2acca1793cca59f46ac84e87f50a662ba40bc8a8902f629c43f5900b13e233f44a587e5202a39f44b98eb713c627e450b8d4115023be43f38f651d3229f478e90c91c2a14ac51092451ace4afc6c28a7921da515c9c6910716da2dcc85992cb099e1f8c78984f71ba6418426484d3166a2d0482990cd1e72465486985370a4e48fc6458edd017e03146ea8f93083e108c91592cf0fda50bca1f92351c6e408c896523588361f9c2138ef30846107c88b9235100a477c3168d971d8948d688b92351a8a365c8a35023a0561fd412c94a31d8203dc9c0902318f63fcc3e89078a59f1f9c2d4913d259e3d9a97bcb7302f64b2c268909d0fea133c3f18f13256213bc8d5853315d2252c0bc87eb201629c42958a2113e21f9480a87e7151225cc7b28d8514f243b4a2b938d1cfa3adc4f189f919fa285c74c8a7d1e3a49146b3923f1a822a0477c90c91c2a322c6e98259207e416497b928527c23bfc786827329521fb455885a91ed64f343db8f3f1e8552a691f903f20b22dcc26787e309de134c57487eb201629c42958a2113e240543f38a8912e63d946c28a7921da515c9c68e7d1d6e278c4fc8cfd142e3a6453e8f1d248a359c29b8d4115023be48648e150fea09640d093cd156616a489e94a9211e38dc22f923ca79b39cc62d84ef20c21344267852b144214dc2938c170fea1fac9e69079057e52549298c7b1c561d6c9cc8d70a92b133c3f5900b202a2d0454491d7292a301465a86bd252248ac3b38ccf8846456a9e6c52b144214dc29387eb201640545a08a890e824b348eb9495180630143d686bd279a456a9f0d285235642743fa8533247e40fc5748179151205ec53887eb201627c467e894b0fca405473e89731d6e278c4fc8a171a822a0477c87e71eca3a6453e8f1d219238542958a21248a359c95f8d8514f243b4a2b938d220e2db485992cb09a2133c3f18f13256213bc6e9906109a62d0482990cd1e72465486985370a4e322c12c8c1707020e6c15e93e1058639cc113821f20f24b3466793d7287e06740c281871fce34f44ad8ab3165e42c47e953d795121fac3f68ab125663dac9eb8e18a5ef133c3f184d11e0a446c97b8f7b0fda16a489752cba35642743fa92cb268e32be13a8caea68f05ec0bc87eb0fca46ac84e8533247e4b2c9a387e7279e1fb46878f7318f63b942958ae91916305c6e98a7112962a245b98ccd0fda492c5598a2112e61f9c805901513e2519c9a48f6f196304147e552cba68e05e43f5817b0fce1f949e787ed213a1fd412c8edd037e02fc06292cb19623eac8c48311068e52748e88fb31f823de4a2582b3020603dc92a8ec09f573dcc63d91ab213a4d1c77281790fd605ec3f387e5279e1fb42958a210a662ba46458c171ba629c44a58a891f554b2e8d580c5017e3b747b98c7b213a1fd49a38ee502f21fac0bd87e70fca4f3c3f6852b144214cc5748c8b04b2305c6e98a7112962a249658fab9c8a3d2c88d8b731f554b2e39a871d0e462194295923f0fca1fd48c48311068e41d47d992cb1ec2512c3f191311f96076c08180f725923b02658c0c5017e3b749a381790fd605ec3f387e5279e1fb484e87f50a5648fc12c8cb123120c441a390751f660f1ca2587e31f9650bc08180f71d8241e492a4fb3a52a3ecc7c94cb19ee631ec8d5909d268e3b940bc87eb02f61f9c3f293cf0fda14ac510853315d2322c60b8dd314e2252c5448e451e96446c5b98369269233327b9d1ab213a4d1c77281790fd605ec3f387e5279e1fb49258ab30a562884432923f12e614cc5748c8b1ba640ac60b900b202a29c44f8894b15120d3c7158e451e96446c97b946716e639cc7b98edd196238748578c5b1c3d3dce3e88f7b207e1f8ca498fff078e3dca9a3c1790fd605ec3f387e5279e1fb48d5909d0fea14ac510923f0a662ba46458259182e374c538894b15124a1418182fb16e64d1c9a48edf0e3a40dc81f9059034239cc66692cd18f63e243a08e2b272e3baa81bcc5b206e387c9a38edf196a42740bc87eb15121f944a5817b14e2374c8d58c170a662ba43f393cf05f60c0c5b9852b14424d2480589f119fa405473e89731d6e278c4fc8a171a82)) (q (ReplayFast.packedGroup 6 0x450c7b04f9f99fa415c50a90bb150629fc8678f351c2a3a247978f39232629e486890eb1f3d42b68c5843f2159487e90f8cca9b97435c90350fd8ffe09e487e4e959d1e415c7448a811e5e3ce486a89f9142e49ec53e90cf1e6a38548ca8f1d1e663a546b393a326da372c9c692751a5a439aa5ec33f0ff943f687e80c1297934fe7028d3ea97b379ca5e8e229cab134472a54bd8ffe52f441b880125da428a8e3c19b25e14bb682c92ed0ffa1f440cd87eb265a1d6c9f88e43238e4b4a976c0c125d93f8e3f28ce52222357c7f151db9a4e3b02976c5331ba648fc88f4cd799ae1ff2965d2cb28853abe8c484cf1d5e4b2e435949c9ba7495c84e87f5235609646e9817b02f21fac96590a3018209e497682c30fee476c7858051238647749a78f2527223ebc942871727e63d847d18fd0a7234b2c13c932f27213ebe7d781790fd605ec8d5909d2596428c06091db0a662ba44a587e5151232bc82a4fafa35642743fa8259259605e485180c123b63c2c0288f251ce6374c8ee934f04f2316c7d78c8b24a64b3463d8f610e8a32ba792c2791e4a4f9c7e1505584f250743fa8f1320aa09641618f0b00a2470c60292ed16e61fdc60b87f51e2629c480589f119fa492c71a8a811df2285480a8e7d242a43cc74389e313f241cc53e8f1d21923854a0e852b271e288489e92451fd132be65791dd23564b2c0bc90a3018209e484e87f504b20b0c8ed8f0b00a2470c97687f71f5e374c0bd87e50fd61bd426885650ac634a42938537271e388c29f848d090e11f42459059297a3ecc6fd8fcf27ba0f0c99291a0995f05e43f5817b1ba646ac84e87f52596428c13c941d0182476c789905523ba4d3c12c82c31e1601448e18c05195e2a24538900b13e233f49258a1512961f9480a8e7d242a43cc74389e313f241cc53e8f1d057a087c11392ed16e61fdc2998ae91916305c7d18eff069e31ec82586f509a25274694852b1c4614ec51094bd033e06745598ccd1a7a4a32825ca71201627c467e8e3515023be48648e1520961fd27f4cd671fd147768d592cb02f2428c0608279213a1fd412c82c323b63c2c02891c3180a3c4c2998ae9151205ec53887eb201627c467e924b1c6a2a0477c8a1512961f9480a8e7d242a43cc74389e313f241cc53e8f1d219238549768b730fee3ebc15e941d1916305c6e991dd1f464cbc9f98eff20ea41541a78c7b2826412e7b08df320f21e7c5598f331ace1eac7f48ccca827108c20f87f70dea13442b18d290a4e14dc9c7848d0916504c7ef4fe9a57e2acc83a8b4114e2402c4f88cfd1c6a2a048298ef9219a3ce48ca8df31fd232d44ba904b1c9a28827e8d1d11fa147769c88caf213a1fd496591db1e163c4c5a091ab0a662ba40bd8a7102f21fac80589f119fa428c9258e351502414c5448ef9219a3ce450a894b0fca405473e921521e63a1c4f189f920e629f478e90c91c2a465412c80c104f20af410f822725da2dcc3fb941d1ba641548ee80c1058601448e192151916305c80a8fc325f60a247458e22a3bb05e43f5817b1ba646ac84e87f52596428c13c941d0182476c78990550fca4e4412c82c31e1601448e18caf168214cc5748a71201627c467e924b1c6a2a048298a891df2433479c8a151296405473e921521e63a1c4f189f920e629f478e90c91c2a465415e821f044e4bb45b987f71916305c146828f1c463a2e6028a71201633f49258e3515023be450a8e7d21e63a1c4f189f920e629f478e90c91c2a41640ce93dd1a7a1d6c2bb8e8b18f615948ee8ccd25222884a1b5391a3564b2c0bc90a3018209e484e87f504b20b0c8ed8f0b00a2470c6028caf1e263ebca0e853315d2322c6e9817b13e22d044a587e515121fac8c493911efe3bfc1b18e731f8633ec82a93e91c06407417591270fa23f5c94e505580a23834a16852b247e41529f4ca71201633f49258e351502414c77c90cd1e72285480a8e7d242a43cc74389e313f241cc53e8f1d219238548ca929b166e2d44869928523123c2c789825925da2dcc3fb827927d250a48898d66a8534624028825925da2dcc3fb8c1725362ccc5a68b6d216650a46f9874523fe48fc29582eb255550a638e8cb528524b329f4d2851cfa43cc74389e313f2096415e8c17099a41849488a2120f24b3465a8db90fa23a2c9bf8e111bda407417591fea3870a2c1488fc39f86470c0594cafa596476c028909d0fea3c2c8d5825901824bb45b987f704f23ebc1618179214614cc5748c8b182e374c0bd87e514e227c45a08a890fd6529c26783c709ba32bc9f48eff1f460d8c83885651fea106c69891ef05221aec6ce874b1b3e3f0c7ca94a522963b3a7fac17b099e1f940bc87eb1ba642743fa91ab04b24b2c060827925da0b0c7d794a7078e2a245a089f114e2305c645853315d2428c3fb8b73195e4fa477f8fa306c641c42b58f93090e3fd28edd09d0fea46ac12c92cb01824bb45b987f704f23ebc1618179214614cc5748c8b182e374c0bd87e514e227c45a08a890fd61f8ca5384cf078e136427090d7195e4fa477f8fa306c641c42b591db29263dbc1f3848d090e3b3c7e78fb51f25476e0bd87e50fc6133c0bc87eb1ba642743fa91ab04b24b2c060827925da0b0c7d794a7078e2a245a089f114e2305c645853315d2428c3fb8b73195e4fa477f8fa306c6) (ReplayFast.packedGroup 6 0x1fdc181932b27423d547cf87fd02f6157c2ac93310a2a455a992d189231636647d7909920d20e546d09162a6634cc4a584f4d9d963d547cf87fd02f6157c975911919de3d34a58812926613d367a68ecd23124bac2af8f9f0ffa05ec76591191b3a3d547d38f0d1dfe4c94a39945127b93d368c492eb1f3e1ff40bd943321314c963fe839528664262765cf9f0ffa05ec2af92eb2312200476587e9264a0c941938f4d22323c3477f8393247e4dda7a6ce371cd23ed43fb87e31e9a0d7c1b09371198a37c497a93871bd933163f1937101ce0bfc0ef8cc522b94c967cf87fd02f6462484c92eb28653b2e4008f9f0ffa05ec97591891d964c94a199098a64b462488d8f9f0ffa05ec1c9923f25993b2e7aa92b3237a3adc7cf87fd13e23a3c2998ae9191631ec8188e9310024e84558817b0abe4bac1818c5b0fee2dcc7b393e91d9606a43f58a892016278c4fc8a1724f635045418e891e5e3be479c8f351c2a4c947ab8f0d22324ed473492f71442355c7668325073e0e84930901d18a2300c26f84dd1e6e384473b922b14223fc46c293a314fe436478e8fbb1e6629ec6b390ed1672439c8c8938d26da305c15b8de69aaf4bac7cf87fd02f64624a199098a64b20047cf87fd25d646241c9943321313b2e7cf87fd02f6417a9d0cf9f0ffa4baca19923f1eaa4bac2af93a10fd2462472287f71ece163c7cf87fd02f614cc2ac92cd19ce42147658183264a362469192151aad4e867cf87fd02f64624975855f1eaa3b2477f81870a6648fc8944f558abe4bac8c48f55274245847b38f0d0fee4d9429587e89eab3e7c3fe92eb28663d52675c7ed100206841b18f4b1a4e4f927aad2eb0abe367488c8e371b32362c6c687ed1f3e1ff40bd918922ce506c29587e91eaa4c5c9dd87e30fea50b4a51923f22594e868c492eb0abe3e7c9d087ed0ffa48fca198ecb9f3e1ff40bd92cd20b2462484c8ecd0a6642142ac90451db61fac3f28fdf1b864f729d0c7ed0ffa05ec9d081a11d960d8c7a587e9259a496c80e8119283645e4675927e9f3f157c975855923121d1c3c487ff1f3e14ac3f485331c8a1fdc7b393db0fda51bc84287e522061fac20d84271de6355c9da8e370fc632bc96b901d0fa220040d08ecb06c640fc15392c0a8df1fb43ff87d110020684a3783631e9649fca4f53dba5d6157c7cf852b0fd2462472287f71ece1e243a3941325f64f6c91f92cd0fca4c4c3e88800a7b705dc9ed4f9f8fb61fba851d0a31f3d3a568518e94a913428ca4492eca97752ec9764f6d9eda4bb2872d0a321c93c9e8518f26a1fb43f499a53c5a78a4bb2a3ed2ed214651f2728d0a31ca1494692892eca41743f49054f5ba1fa3d6a9b9d0fd26e534b68518d2ca94b52949765225a44a4bb27b7cf6f25d9517ea2f92ec9d473a8c9765493a9264bb2a56d4ad25d950ee851943aa933428ca4c54aba5da428ca55525fa4be4bb28d6d0fd235941de87e9076a7434e849765467a5da428ca334e75a14639d49765271a1fa49c26b2cd6525d94d3697690a326994c1687e9304a6674ccc9765457a5da428ca2b4f65a5da428c7b24db1a1fa36c2a38d0fd28e1514e87e9452a8a35144976546da5da428ca3651d7a5da428c8eb5479a8f24bb28e4d1c925d943ae85190eaa873428ca1c5267a146499a9d1d0a32745435685190d49d6f428c75b4e85a1463a1270cd0a31c314c2e851930aa74b4e949764f499e924bb29dcd3b925d944f689e92eca6a74d4c9765401a8024bb26abd0fd1aad46fe8df92eca7f343f49fc5403a8064bb29b0d36125d94ece87e93b29a47348c976533ba1fa4cea9dad0fd27694f3e9e792ec9a9335249764f099e124bb29c2d38525d94c5698a92eca65343f49945319a1fa4c62959d2b325d949fe93f92eca46343f49185249a4924bb2858d0a321613c6e8518f1aa16f428c85b504fa146413a790d0a31e4143de87e90f69c9b39349765065a0ca4bb2834d06925d9401680292ec9ecf43f47b34f539ea64bb297bc3e325d94b3e1ef92eca78f1a9c9765161a1fa4582779cef325d9453e87e914ea0c71a849764d5590b64bb2734c3ed25d9530635292ec9fd70f9c9764fb587ca4bb2725ce4b25d9452e25492ec9f2b129497651ef8b524bb27fac4ad25d941c624292eca55712ac97651ff8b5a4bb2889c45125d950a622b92eca53b116497653e9889a4bb27bfc46325d950de22e92ec9d1711cc97652fb88be4bb2a09c45525d94a3623d92eca097217c9764fa7a1fa3e9a88cd0fd2231445e87e91169c4b42cc71251a18fca3f7c7c954158fca0f3ca0a5325a2063ebc8224fe9a82a1f929c7d02d0fd53a1e97687e5079e4cca685d2ed1e1a1a946855215a5da38dc1f6912c9f8743f498c911927cf49343f653d5a5da36246c68f0d1de64f52966c5332251415629987eea6ef14bc8944e979b0a3a5c510937721b152461bf9490a05f1ff46bb902e995f43ec8e5856a9fa34bb4269912b26c23c1299fd0fd1f26369c99f8d9522314fce87e93290fd93ebe8c591891d9a1dec84c5391a1fa44648e585629e4b43f49768f6708be38828eec7e3283650b28edc8010342476aa18c32f06524074a188800a3871bec7cd4f0b8b564bb2969c7ff06c6446a6cdc7ed10020d8c6cd4dcf9b9e2002898c5df0e2e44c2851d0fd12e54bb687e87e6a287))) (q (q (ReplayFast.packedGroup 6 0x373a6bbc5330fdd42fe84e86fb0ff950ce7cf856ca13b14cc3f782590fea4274a198edd1bcd46567bb87f49cd728843f48f3321962ac4876924b1cd629ea8c8d191232a42fc59b50ffa2c2164c2b354af964e52ba9bac3cf26e94eb688393aca01b3b348ad4d59a73a387a81ed03d0fc94b5618192d4a6234c446ac54739de6479465a8def202e37ca73fd3c71cfd395695a8e5524513cae2c691d720b628827d4c9db13b238fc7d44d038fda0dac6818f2a9b63402c6d852bba10227c495d94669d0f19dc88852cf8fca3fd49774db78a763e7c2b64d9d8fca468433b9110a3ef170497591f6999701fc6654d9b8ffe1fb44008db325a6366c07e901ca23341bc07e912ca76f366c6d94fa7a1664e72777cc050516300a8c6cf19231a2002a13cf6519fa39f475b89e313f2285c74c8a7d1e3a49146b38d8514f243b4a2b938d166a35045408ef92192385495f9053219a3ce459c919121a61fb45598dbb249639d4a1352bba8fa36c694187eaa45f3fac3fb53b59e1a09d49da87f69d2f430c74b4db386c64a7a8c3ce13230d4fce2a294709f6b3ed487b931aa4cf43cc93354038fda04141b494029b5b43cc9d190d91f7643a486990df1c264a9c5b48ea124d24dfc858532185224e128c3cb632696430460e90dd1cee3a4c73991871e324c82778ce0d2521511e68c9446a0df50b480e912a9ea70f2c7a94fa39f461ffa66accd51be13c4691f8d6598b61d1c6b287db0eee1f4440087d91e221e2c81893c31e322ba460b87ed256646f475b8ab10ffe1d147cf8a7120a61f944a5910320de36d40d48e8513e240fc85a89f91c9252347518a1724f61fd45a087e3245235045418a7d1cee3cbc8678f391e6a38548ca8ef115163c747998d671b5a4fcc7798def16ea51946d987e9143e2d6c9174dad9e321fb495991bd1d6e2ac43ff87451f3e29c48c48dad1ce22c9c8798b33169a4e7c9c690e71b6214ac95991bd1d6e1fa451094651a5a4aec7b34db194e215ac82d87e914423f4418092b11a593bc687893529b6b1fb43f5853b1b693c4689481a91e461f943f5842726a535963ff87471aca374c3be853322521fb43f291031e223bc4837853b1b623bba6b2c6fb0fda1d1c8c491591eaa41a49f98d6522da3bcc3fb8fa71c8a14543f44f559b5e440a7cfc52b1f3d3c463f68f111de241a2975c7ed1fbe109c3d093529b6b1fb43f590451fbe109c9a98db526513e7e7cf855f25d615648c487e91eaa1fdc7b393b70fca1ffc88c8cef1a163c346ce8db726664a1494f92cf02f63a1c1e683c3078e50cc3fa87e301be51cc84c941b1d9a407480684f321fd403684c900d1aee470409f880102c601cc9b891eb1cb60b143f69079253a4fa47cc5473a3124bac2af8f550fee3d9c88c93b7259e3e7c3ff817b1aaa3674a39855922a2514482f52cf9eaa1fdc88c92eb1f3e4edc3f287ff23123c3494f855f1ece36dc6aa8d9d28e615643fe92cf20b251449a8920d06c649c2a28d0591ece06a40cd88010fda4fe4a289264a59f1ff48a8817720bd454699987e51b6e36743f5902d1fbe1dec2799150a2334bac7cf8f550fee4edc3f287ff0a662ba44a587e90abe3d9c5b98a210ab2158488c93b51c6e4b3c97b87e301be43ec6e9817702b6054c3fe89f10fd62a2464587450e8e3e9480590f1202a1fd45a08cfd293651e4994925f1eca4fdc82b89e321e61fb45598d851d1227e49d1924b231e285c83990d91e722a0c53f8fbb1df23c7453d8f351e6643b470a8d6721ce465495f938d21a6441c59a8b6d21663fdc8bd8f8119b6041c6b5901d247e44aa7fbd2eb0abe1ffc9db8f9f1eaa1fdc3f290fb1ba61ff43a381770fd643c499487ed1fee3d9c82c8d5b03421deca408ed49ad71fac63c87fd1f460d8c400935120561d6c2e38cd71ad64dac9c08d51245543ee3f492eb0abe3d543fb93b50fc6037c88c8e3721f64a1491f912aa1f71fa4975855f1eaa1fdc9da87e301be446497b92cf1c6e1ffc3f293b71ece3e7c8c4923f10ca417c90a90fb20b20c047d78d391d9a3b6ca18918b1b32506c76087ed25f64fa4a2894bb205e45941e193d8a863149c3f29111220613cc6b49261212620043168729203d3b6e76693b720b21ffc975855f1eaa1fdc7b387e91f3e15643a287470f1a444488184f31db64b0c930943122c93ebe9db90591f3e14cc975855f1eaa1fdc7b385590ffa1d1c6ad94191f5e4ca43f68ce72902410a6adc7fd220645646ad8edb1b5e4ca4a048dee9a734edc82f90590a4e3d543fb92eb0abe446496787e51ece3e7c8c490870e8e1df43c69111220613cc6b48edb24c2424c8b287291001421ea199098a6d735ac40087eb0b8e4024402936b210e34e48a18fd89eab1fa48c48e449f3f3e7c43487ee9f3f1ffc7cf87fd02f6157c975855923123d547658f4d0fd221d472294330fee3d9c3f294bb22ce0f1c3f180df22a609a477f932f264a416482f51679f3e1ff48c4817b1e9a1fa49758ecb0abe50cc8b38f551c8a1fdc7b3941325f6156484c93bb0fea0bb4a5d87e527d24a74766941b27424c3c98b87e322a63d1c9e882691be24cbc91f85272962424c8ab93dd0d6e040490a93f8a2a71ff40bd909920be3b343fe817b20b240cc2799152a06747040b59032a61f037c98787e29e9b46247a68e690fee38e47658f4d1cd2) (ReplayFast.packedGroup 6 0x388a6a0cd41054e3b7497091630fd609d4a0393e71f3e4e9c84a880120ca1fb40d083632582496c80e911aa0cb1fdc3f587fd1b6e13dc7924d41a2c61fac3f28c5b25c21ff413a8b730fee31e42998f9f274e4ffc84a8c17100240c478c923f15d21fac3f29015129639f475b94b313e2402c4f189f9142e35047b28e9915063a245448ef9219a3ce49f38f9f207e41640d08c8b0fda2ac474992b31b6e14ec8328f3521e61334264948b1da248a493a8e152746288465a8e7721b2464474b8fbb14fe29ec78e8e66a2c71f948b1819b0fda3e7c97087fd1b4e20043e88ef502ee3c349f38d730cee4ca476e8de6a2c705dc299923f2251369e299923f26c54b869d3853327ce3e7c91f92e10fca3b746d387e322c651643fb946525aa1fd42669375268a5092a2cd163247e14cc0bd912920b24b8476e93a727ce3d9ca2c915b09ee13bc8888e210f0a1e3c9309480a2b71f9482c940727ce3e7c2b68db71c661fb427990910336456c675843f1eb1516691f8da70fc6037c29987e525c23b748b1817b2252416484e940727ce3e7ca2c90991d9a05bc7e3856d1b6e38cc29f87ed079e13cc3fa915b2946109c90a8ef31f853f1e2ab84ef1f8d458e91f8da70fc6037c299817b225241649708edd213a501c9f387eb210a1fb429592d50fee3d9ca0992fb27761fd4789916309a2155c27b9111267e3c9490a9099206647b41348fa31dfd458e2998ae9247e1fac8428ab1151614ac51089f10fda4acc8de8eb71d1e415c744918f1e724b8476e93e70fca369c3f192d50fee3d9c9f4929d16e614dc2939363100205ec89481a501be416406280bf274e4274a038f9f0ada40e42a185930b22058c504807b00e6285493490bb15063be479a8e152322458c1e184f321263e6491589db1bfe18b44f18d3d13f23fc450893a31b0a436453f8fbb1e3a29ec79990ed1ace439c9c69141203e3fec7f790d70eae42628a0c8010fa21f5463d8c8b182e45028b1cedd0fee3d9c2c993e925f64a744008f9309fa444499f8f25266649b469d9315237e42646cb8f99250a18b476691631b0e44ca6d3c5330fca4b8476e93a727ce3e7c267948d078e3e4c27e8da726364cfc7da85731fd6489465f9304a7cf47bc9f353058a661f941e392e1099e3b74a0387eb210a1fb48f7930520ee489471c87f6a5d314ac3f453a78dfe427437d940728b13b9e77393a722414dc681f8837223d42fe4f88e18a13b427429587e8a13b48fc8e04d77a20e4db49cf91e5196a2c9c5928def0bf237ca8e0d1c123de1ffc6bb918b213a42fc29987fd26e21fdc1818e4504ea3d8c8c4940725d247447e2911f0fc639248ca5371a6e22ac48a88f1923824acc8de8eb723de1ffc6bb8c8b2316427485f853315d231e43fe94511b1238143a38e7f278e405c87c8f8f1dce44843fa85eb26221f648188ecd049a305c74987e51296510c5b98d23290a41640d48e4b0fd62a24a03900b296647cc80a8db71e8e278c93a929121e61334a028ded142a38d465a8e511442314c9bf90bb1d1228448278a83231e36147dd8ef91e7229fc53d8f351e3a43b470a8f3321ce46446b3938d26da316c73b54858fca21048c5903f20923a04158923327f246ec718ce371c61510ea28909d0ffa1d1c8c593c721f217ac3f191c123de1ffc1818e4500aa4c74a215451a8a24dc68a887ff1aee462c84e90bf0a664dc40d08363207e0aac1588eb51b663b34a425451a2a247048f78d772316427485f853328a244849a987eb035241249a891eaa6a742748c590bf224247bc6bb85330ffa14ec8f9876320d215b494893fb20b215ec8249102a8a347048f78d77213a14cc3fe8f9f0e8a5144a5f8f070562447c81f883720b21fac9a9853b24321d8c76891570fc63d1491d8fcaa8a33e7c538909d0ffa1d148c48c79191642fc6bb918b0a6647048a8945120623a4c5588f1923de1ffc5748301256236c462d8e171cee49c48ac87d9182e4b140d49079207e41244a592fb0562392481e9265265e1fd44f88a8b1aca094c79552c5a31642746bb85330ffa1fac962941325f6499498987e4a4cb412481652c5a3de35dc29992c520b241247b352c58fd614ec8f793fb258949c684e8d770a6647048a887ff0ffa3e7c8f792710fd614ec3b0876320d2499482c93fb252241aa932c76320d241247b35271a3de462c0d4907920924d467aa9068a8a347bc3ff87fd23163b9c3e891590eb21d6c83490790fd5454640093711aee1ffc84e918b217e3b9c8c48e450fee1ff43a391c123de14cc3e891590eb21d6c83487eb247e41e68c591eb20b220dc88f8edd05624cbc6b251eba0923d9a9b8cd77213a462c85f8ee7231239143fb87fd0e8e47048f785330fa24564848875920d248fc8248f66a38335dc84e90bf0a661ff43f691c126e247ac78382b1247e20048c5909d217e35dc29987fd207e42443e89158a3d74dc44008d770ffe427485f918b0a6647048c48e450fee3e7c53887ed1cb61ff43a2924b1566322c5748c79060236c466687d122b242443ac875b0fd62a2c4a5923f209240fc7d282b905561fd44f88c17180609341298ded25f2475c700920b14414dc66bb87ff0fda427485f8533238246240d08db30562388a8e0c7ed0ffe1ff48c58ee722422004766909106c63ad415182ab25e636cc81f811919da)) (q (ReplayFast.packedGroup 6 0x1fb29d9c52b0fd23c2c3fb87ff060621a43f793b30ffa1f4440081a904ea4ba47b18f0723a248fc96653b390d21fbc29587e90ffe3c2c3fb93b30352066c82c88010fda1e8497d91ef22da4ba4722943d1a02134c8f787e906063abc68087e309a2015493753b390d21fbc0bc905e9cd33cdc70890e4a6033c2c3fb8edd1fea09d4110909d057950f63ff827505fe50f299dcd8b1b1e4cec9804fe58ffa19f47f2505582ee4152733c533033644a2785cf0b0fde363c6c98ef31cce39a49d987ed0336482c91f9048a7674bec2d3914e9e17363c6c98ef31e16399c73493b30fc9399e73385330fdd399e3ff853315d21fa473393bf16e628848f28d93200246f475b8d8b231a38249748a711bee1fb4559819b24964cf44a58a81210a3b7405f80c5247e4b340bc8e850ffa31e44f890b513f23e9484e8a1520e628443fa8b4114fa36148678a791e6a43449ef8e151e66439c6b3938d257e2cd48838b6b16ce42cc8718e791916496c3ec87d1182e20048188c1d06c63a4c92c938b26fa437c60c8cb326962d8c5a48b2f2536484480e92d325e633c415382b329224be46f6913702ca3c9c8378f81198239ba92dc7ff0fd237dc3f6819b1cce48fc9668d8f1b263bcc3f2900123ca28849df8b73210a3b740bc8c790ffa3e94645853315d22acc9748a7124964cf454091bd1d6e252c74290b5142a27c44fc907314fa433c79a8e151422361453c90d11e66359c95f8b6b21664f7c873938d166a414c7978f392322465c37d909d018a02fc6c58ccd06c6496492d8d0d203a4b4c9798d4b054e0acc7d083ad20de1f8c7f584cf222e527492f814b1f0141be3f4901d0fea32c48378df1008a3f2c0ec8d1101ee3da2686cd0d2881496e76e925b260532c63f482fb19614216299923f26e137de2998d8f1b263bcc6fb923f26e137de8f78d8b1b1e3b7499453bfa77e14cc3f753bf8ffe1fa418182751cce4efc72291ef0fda066c9798c8b199a31e463d834f1bed4efe9df87ed033642129dfc5331b1e364c7798ed11dba48fc9b84e679cce4efc0cd85330fdd4efe9df87ed1cce20dc6c78d931de63b4476e8de69ccf1f946c78d931de6399c97d8fbf23de3b4495587e91dba3f5c81f4e679cce42143ff91ff0fd20c0c3f690eb10023c2c3f78ae915664f2c13a8e451ec6252c90e941d1bee399c13a909514e2414c51087e924964cf45408f2f1e720c0c80091bd1d6e364c6c5918d02f23a148e88f410ffa27c485a89f927e21fd45a0925b213a35cc50a907314222a2c1108c17058a4fb453e8d851df23c7492294391992070c0628a791e6a386c6b392a121da4644873938d220e4e7c9088fe701ee403c7e58d1719aa39ba9e5cf0b0fde1ffc76e92b702f209d43fe921d27da4f2a842d257247e1fb46c78d931de614cc3f79085225240fc0bc8edd0ffa1ffc18182751e0e4e42875c5330ffe43ac3f68d8f1b263bcc6c58363274e1fa4734920b229e3b7492f92db1f02052ca24905aa74f1fb4181827525e543ae3f687ff23fe0d8c7b187e89ccf363c6c98ef30a561fa43ff90951cce200487587fd0fca4e9c97887ed06c649647548f0b0fde05e48e391e11dba407495791890622476c7bc91790aca3dfc8e691169d53200429987fd274e4bc43f683630652363c6c587ef02f2471c76e8f6724be3e040a58ea9210d4bc66c78d931de64bec8f78ed125563b743f7817925e14e9e0d481b30fde1fb478592fb255543ae8758e67100214ac3ff909514e2414c3f493a716e6479480091bd1d6e364c6c5918d0a661fbc57481a91b4e47bc3f68ab324960d8c99e8a811e5e3ce491f92cd0fca252c74289f1216a27e450a9073142229f46c290cf14f23cd48688e151e6646446b393df21ce4e349b68c170df64c0e40087d9055e19ec9818eb49b4f14cc875923f0ffe399c40087ef03523b746c78d931de6362c9668f671da2497c3f683631f02052c0b28ea91c8d43ae2998e6710021fbc0d4923f207d399e295909514e2414c3f493a716e640048de8eb70a661fbc574894b1cce3a140bc8837216a1ff44f8905713f22a0450b90bb14fa433c8668f3921d63b7471150eb8fca47946c78d931de6362c8c6900124b63b4460b87ed1566492c79a8a111c2a36148c88a7921a23ccc6b3936d271a439c9efd0ed27be43aa733cde71b1e364c7798edd1da21fb429987ef0336417a768cd8b1b1e522e8f79328a12b14cc97487eea4b71f446c78d931de6362c3188ed70cf61b3a7c6c80103523e32955d2ab1ecd35064f88d2ca2f727c44fc4fbf9cd2363c6c98ef30b4e453a9d3ca210a5e28848ff8e69143e363c6c98ef31b161fbc9d387ed03361334905914f1f7e45ea9d3d1ff1cd2363c6c98ef325f6453a8bdd25f22f6046c8245163862a1ff29add0d9217629f478e90c9248a38546b392bf16d642cc6968d6d1f764e348748b3526b54f3e76e92ab223d50ce29d9433279d333e5ad8b592426183466752e19f3e29c2667c7eb2012333c4024e83a1263a0a9c7d0592122066c76a938ea5d34ba43ff87e525c23e7c3fe91631dba507c9d38d41280e14cc9f38e450fee3d9c91f925b0fd642544008db30fda36dc27b8f24a4b71ff49b1908510021fb46b9867720d141964fc8a16a2c73e7c9d392e10fca503484e8d41280e0b0c6f381771dfe1fac84a88010732) (q (ReplayFast.packedGroup 6 0x13e4a0653638a6650cc3f5923f26c53c8e8ed87fd0fb23c1a743d1db1ba646ac8918ecd06521fac74391db0fca3fd40d08f2324c21fb4213841b23de50cca3884f10ce24442743d1db235648fc96650ad8a662ba28edc5330fdd3a9e7858d2b0fc9505e3f68ab32496505a9bec6b928f13e0e2b3916124be3e0a86ecb35220e2db485994759e32384c5b1934b28ea2da48718cb31832316c73c9187183a40ac86e937d1d4d44268f790691ecd45c63ec87fc9f4f2da47d353d3a7a61ffaa55cf65295543268648e14a0cb3a3c82b8a811df2433c5458a7d201642ec4f19064a84347bca1053e78aca4f9c2b6504ba09645c2789c7e50cf63fd498b4dd38fca14ac3f487ff0a661fbc6e98f1323120d2418a910923b642b46ea87851d0e20047258fd725993a1e76e8f931d0e375482f90591c964e3c3f692eb1f2250629c7ce8720b24e3c0cd8ee30fd641847d950ada3121bec91f905f09ee13cc82c8e4b259620043f68e6721221fac856879aa3b714cc3f791091dba1ffc29587e91e260c541888313068246246e987d11002392c8ed91ef283d476e40087ed23b60d8c6e74eb1a312159496590391d6144263ff85330fde374c6f34f138ffe14cc3f78dd31e261fd433e83cf1baa379a789c52b0fd239143fb8f130fc644243f58de71fd614cc3f783c71dba523474391a10f1e418c9189319222e1fb46e1908320bd442629987ef1e261f8c1e38f0b247e379c9e78e67291a442491091d50fd9442629992e90fdd3c4e29987ef1e2644249748f0b0f1a14cc3f791d50fda48fc73351098a5628843f485330fde27c4789866b0cee51e48de8eb71d1e415c744867b182e1e143c6894b1c8a2dcc3fb8c8b2212316c3f58a89202a402c8798f6513c64e8c7288d85142e42ec5418a7f1df23c7486690c91cd63ce470a8d6723224afc8698d2720565134538913d14f236ec8769457271a2cd48838e1316da2da485990e31da62d8c9a590c1183a437473b94351d3e387c8578e731c96417aa1ac7eb231a50d429f841b203650ac2b24ed38fd62d6c5ac921323ca18347698fdf203642f47c9544da5d21fba693c7e90fd64ba44008e4b227a349c3f64f139e263b746f34f139e2651346f34f138a561fa43ff8f1325d2440c88886fb1b361fac78593e30f364ef427b8ecd0ac615948f790391abe1fb46f78e5b033645929f1c7d11002392c91f92cc9a7f34fc9f14d9b8ffe14ac3f4913d0fda366c3cd87d11002476c72593b69b371fb429587e921221d6c693cd271b35513629587e92222512c1e183cd1f4a1bec3ff8f1304b239143fb878b25d21d14a268e0d05d60d7419783251a4a1fac4008ff31e0243c475e8f891c16076c7798dcb250a1364928544d8efa1bec3c5944d2222440c29587e90ffe39143fb8ee70fd643c475e902d1de63b443f68ec12792417c279905925854f262a890390ae23d9c9e494809dcf1df437d878b289a1d1488191110a561fa472287f71e1613dc77385511abe3d9c6f78ee51c064c4c82f4ee5a07215443ff852b0fd240746f894bf22363b94a0183690b1a3c42773c56b23de1fb491f8e66a4431e348884f919e161faa884c53315d146ee12991baa64709a49914f159e2a1fba8ead1ef23a950668f7941922121f92a0fc7d110e644f43f58567283e1e3c19483131f223a04910541f8fca44f43f58f0b0ace40e496c941f221237bc7738eab22cb38149f151d58cd64422989d0591b2236246c7866b1b524c4c7aa91d522c94bbe33587590df61e6a884c67722113c1e2998f07247e4dc2783d23f1e0d4ef63358f550f3543f68f792d89e0f3b7429981a92252322c0bc87fd13e24d8c7838f0b21fa4ef427b92eea77b2ba49b18a71099a28843f484d106024ac499e8a8120a636c467e8a15217629f486790cd1e721ff426787e30fea519463c894b1e164ef49e3903d1eca361453c90d1219238548c890cb23de4a34559895d1e664f7c6b392bf21a64c72865cf0b1ece13dc71053bd95d24d8c53884cd0fd21ff426787e30fea519437d91291e164ef42ad8f6709ee38829dec4cd14421fa4268830125624cf454090531b6233f450a90bb14fa433c8668f390ffa31e43f2894b1e164ef47c78677207a51e4a4d8e8521e634b4a1d90cb2192386c6b39191257e434ca45931d899a1fa41818b730fda2acc1b190e724b24e3480e9107166a38345b69291216632d468650fd899a1fa43fe86fb1dba472c87e911709ee388287ecf0d19de4bcc9de8f8f0fda47bc87e4f078352388c0d48edd1f4a1ff40bc905e9e173c2c3fb852b0fd21ffc1818f07099e1f8c02a923f26393c1e78385330fde05e47bb8edd247e46127bbcf770fda47bc783852b0fd21ffc78587f706063b4499d8cef0ac53dde78385330fde05e491f8e66a2d745ac3f44f079e0e14cc3f75329a3de3fd49944f078ffe14ac3f48f0b0fee0c0c3fe82751e0e3ddc40093b30fc651943fa8fe50fc94ece29587e927661ff43ff8f0b0fee0c0c13a8f0723863ddc40087570eb642749748d93099e3f142b28e4523de1fb4a0e87e526820f1c3fa92cf1fae088498086fb057a0b149508f93018a02fc27e8d7f1af234ec730854d236213ac90d80ed01d634544018ce31ee13dde3fe87ff0a561fa478587f7060609d478392e927661f949a087f51eee1f8c7e292f323de) (ReplayFast.packedGroup 6 0x51e474d8f0b1d4e37bc8798d9d274642dc4ed8db1215613cc07183011c4233bc98a91169b3b42b468591db1b3a2a2c8c48dd30fd243c45b98ffd1566288497087ff28161d1c9d586fb0fa23ffc3f292ff28f246f475b87ed247e3a6c4f890651e6a3854925894b1cce3a1472d8ea721e63a3c50a89f920e629f4a1d8f331ace4afc69690e7271a441c5b690b320a64cf45408f2f1e7246448698b351e1637bc76e8fa516821fd42938537018a02fc3fb8c172056316c6458dbb1c262da4871918716b62d64909922d0c1a3e4c1e19093249235bc6fd86bd1806523c6668f4b1b661efc78d4d6fa15a342c8ed87e90ffe374ca058537191646248788b731ffa2acc51092e10e8e4eac37d87d11ffe1f9497f9479237a3adc3f6923f1d3627c48328f351c2a492c4a58e671d0a396c75390f31d1e28544fc907314fa50ec7998d67257e34b4873938d220e2db48598c1718b640ac6ce8a8b1b762cd4829933d15023cbc79c919121a6384c5b490e3230e2d6c3fb8b590c1a149c7858def1dba48b47c983c32492484c8498fa516821fd406280bf1ade3014a478ccd1e9636cc3e08f1ba50a3c3480f861b222d36768ed8d0b215a46246e987e921e22dcc7fe8ab314424b843ff940b0e8e4eac37d87d11ffe1f9497f9479237a3adc3f6923f1d3627c48328f351c2a492c4a58e671d0a396c75390f31d1e28544fc907314fa50ec7998d67257e34b4873938d220e2db48599053267a2a047978f392322434c59a8f0b1bde149c29b8edd1f4a1fdc60b902b18b6322c3ad900b1b3a3f7c29f84f3078e0f0c2c487e30b9248ac5b3938121c644648c38e3721be3c6c70890e1203a358467791169d37476c68590ad0e8e4eac3f48dd328161bec3e88fff0fca4bfca3c91bd1d6e3b747d28b4125c2414c7fe8ab30fda492c510933d15023cbc79c894b018a02fc8c490f116e61fdc60b8c8b0e8a1fac544875b20164054a598ef91d36278c8798a151e6a39449d190bb1c2a505c53e9191271a3c749228d67257e441c59a90d316da42cca50938923ca3334a3a89f11b7552863f587e51b3a37bc7ef84f329413ffe2998d0b23b642b43ff8ffd0fda2acc9d587d1247e322c3a387451ba64b848c4852b0fd22884a0590f12496305c3fb93711e2a40fc54486fb1ffe333482c909122b252fc83e932f265a4904180901104e640f476a894d25753ff629991db1ffa48fc9b887e527561f443a38dd31dba36d43fb91090df64bfa6dad18921e214ac3f450f18ffe0c0c71c4ffda3de4eac3e887470e8a46243f5875b0b8214ec8228ffd1dba1f948788fdf1b6a1fdc7a78ee29ffb1fac9d587470e8a3ff48fb87e49ffb14cc3f585c10eb61f4491f8f15265a3ff496353ab8a56476c40093ab03521fac0d087ed0a7647bc55890591ba640c49e18c5b0e8e1d147cf92e123121fa4510940b182e14dc29392731c8a3c6493a87f716e6352c73b8d8f20d24fec948906a9b1f42b454487eb256646f475b94b320ae2a0477c8f351c2a402c6c88d8f241a253485f4d4b8ffe1d146288e17072e0c046a553ab8a661ffc400923f0e8e462481f8edd0a561fa472287f716e64eaca0691ef06021fb41b18db31e1a09cc15392c1203a3b0466c8cd124fe485488b53ab9002374c3f48f190ffe288476e9031278648fc8c493ab06c636cc91b82a7276a4b0488c87e2a75742b43f28edd1ece3e945a085270a6e374ca058c171296316c3a387451f3e4b843f68ab125664eac79291091caa4fa48de8a8b078639c473b922b1d6e27c48798e94a36b42b48da53ab9dba43c687891089dc7200478592fb1dc61e849d5928ea50f374c9435123a2465044a274d0b98f2374c63d53ff9e1a09d476253a58faa481a967d1db25d229c288cccb1285a44629bcd379282d502e91f853323b6502c40092cf0fd606a43fe87ff0df61f649b893a50fca19ec9ff9159220646243a38daf1a164ca415b8db30fd94b3e3fe92cf0cf61f92967c53323b61ff43ec86fb259e1ffca05880122b23e3c76691891fae390c3f68f1521220d8c7234e43a3de50ca967c7fd09ee4b3a920cf0b0fd61d6c9969240a54b134c26784cd2549502e3fe86fb0fb21ffca05928506061fdca608631203e390c76e87e50cf645643dc86ce9c8714cc8ed923f0ffa388c9b890590fd64cb43ad8e42a8171ff43ec940b1d0f3d24743540b8ffa1bec8c4940b0fc9511607b94449fff476c3fe9059033642447ff8eb31c87390c7b04e878fca252c7fa8e87100246ac3fe8f130cf64b3c88183c3079a4dcc85691ff0fd247bc3f6924d14e2414c5598a2110021ff43e9867b24ee485c854933d15023cbc79c8c7919ae35cc37d87eb15161d1c97f8f0b1df237bca3c903d1e6a105c6ae949b21e6385487090d522f6464485b90b5142e41cca0b8a7d271a3c747998d67257e441c86990ad23de1fb454591ff0fd249345388a2113e236ec7098b6d16d23a94645880124f2333471c852721714dce3f287fd0cf61f4c7fa9103259e335c37d87eb25fe3c2c6b987471f3e37bc6af84f70ad546ae8ed87ff1e0a46ac15b8de69d0f503474387fea823476c3fe8329282150368f78f4b0fd93a1e3f287f51d0e1ff49678f4b281a1f947fa87fd0cf6440c3a387ed1f3e4dcc3f58f230ad64fcc6d786fb22e24562a06cf4b0fda50349b18562a81b))))) (q (q (q (ReplayFast.packedGroup 6 0x3a242958a21142a42ec5418f2f259e29f486791d923223bfc1b188011916333491f91c1182e0dac89493cf1cce06143f58a891296256c80a8f1d237a43cc96f8d4127464afc8738dbb271a2cd49be92a7282a300c35a8c04a8db2acc92589f1203a38fc67e8e351d120c0c3fb852b1442285485d8a831e5e4b3c53e90cf23b246445b98eff06c620046458ccd25d20c04760923f2382305c1b58e0305f64a14a368f390fd62a244a590151e3a39f496f89e3257e27e4a0b938d166a4df49dc83cf23f64f14a16945b242a51e487993a31b76418c953901124ce301429f841b0f5a1ec482250638fee13442ef8ec520c650548388f28a6fb0c0c5b9924b13e2407471f8cfd1c6a1fdc2958a21142a42ec54192cf14fa433c8ec8f1d25be4afc8838b6d21663a24797919121a6405460b83011d822d049be946723ae348c6018c0524d20a440a69385099e4ab47b78efd28a94df65a087f50a5628844f88e3f19fa285485d92cf14fa3c7496f8e351d122a0c79790cf23b2464460b8e031c0a4df47089119292639d46bb5119a232075c013910aa6fb33f471a8a1521762a0c9678a7d219e476478e92df257e441c5b690b3166a3a24797919121a6305ca448e13254e2da49d78c03180a4df4858546d9566492c4f8901d1c7e33f471a8e89060614ac5108a1521762a0c79792cf14fa433c8ec919116e63bfc1b1880119163334974923f2382305c1b587d11ffe3e3c9778f4121ba252c33b87f516821fac54594791d4e3c74a368e8521e64b7c4fc93a3257e505c6dd942721a64e34709911903ae441c5b4910b16da3a9400c8027275e37e485854478fc61fd4a32852b14423c5479a8e151ace252c3f2904906c6492c78c92cf1e1a09d4139826905620a9c15982b716e64af4a238c17223238dc8378c8b1f964a14180901d18b6384488b931922f238bc93f8e1709a21d2c37a8d289c5f27c473e90651c7e278c7478a15217629f4717943b2192350488292bf274643645a087f51566330c92c90e71bda2a249c6929b2912441c7128e13209a2db48578b6921663562a23cd1b288e0eb268dcd1b28d132c63f183630a563c5479a8e151ace252c3f2810319620ac415382b320de34bca4b8d1b075941be07e8d6706c640747608f4b2312352483786fb22760eb43e88ecd1ba532c608183630a561f8c6588f151ade359c6d98cd323123b049188ccb288a402c84b87ea99973cd470a8935126e405466587eb10064ea419a8309075948c679a8e151ace2a2c5448f3902d2437475d92c1213a48c2a22c3631ec62dcc5a08f350fea3854a228ab3259e492c2958a21267a2a044f88cfd142a42ec53e90cf23b22cdc5a88f651b0a29e486892df16662d345b690b31cfa278c4fc90531e5e464c8698cd31d8203f493192f318b6322c78c8c17282e4e3459794991a1a2d24a318b5b16b22da48578e1f273a4134a448d3d26fe489c101821f23754e1673e89e313f228446c28a7921da439c9c693851bda4dfc858948928ed437637d87d1250d4e5659a8b41257e434c9ae93951aed342e68590dca15b42b4a554eb19d62476a9b8d1db0a664dc2734d0ad1cd13c1e78391da9a1b342c68651879a16461a9add0ad26b53e367c691da9e2b14cc78a4ce78a66339a733ce6723b54ade29992b6a5d34ba48ed5091a122476aa13d0ad284d36b68568daca57742b495d50a3a15a428aa44d0ad291135be2998ce6a1cb42b487253c5a78a476aa3ed0ad28f952668569498a8cf42b4a334e75a15a39d29a6d0ad269936ee8568dbaa8db42b4a3651d7a15a475a9c0cd0b27014e36856938c9c3342b470c4ccd9a163332985d0ad261536e68568db89ef714cc7bd51afa35e476a6c1cd8323b547468e891da9e833d048ed52539a16494a924c533256d348e2998d22a57314cc95c4d2f9a5e476a82cd05923b542c685690b09d27342c7494f21a15a3c8286fd0ad21bd417e82f91daa09314cc824517f8a6645fa696c19d23b5359e0d091da9e67070c8ed4e15818a476a79ac0bf23b5392672491da9c97392c8ed540b834a476a970c19b23b536760cf91da9d3706fc8ed52ff8352476a81fc533207d44a62999128a23f14cc88f511d8a664472712d0ad16662d345978b4916d2414c8c7919313e241947dd91d921d24afc9cf90df16da41347125267a15a39f4a3c918d24cd396e7ff8e4c9ea73d4c3f15231855a525a990d321180936a66d492311bdd4f4e9e98df0a8ff476c82c947e9f3719ac3b19120a2b31be433e91589e1346f473e8f091a553c0e78187fe9ba7374c7cd51599ba645627c7cdd31f1d44866e99120a1e30cbc3fe53ab864a1ff28a6c3270ff944d619487fc9aab0bb43fe4eb785d61ff279cd1db02f21ff2803d00723b54d7e18987fc9a930c443fe4d77a31a35daa17c719285d446688c87e89b6736cc3ff533fa67e4442a19d1ef286536de6db906a9a8f351c6a450afa15e342c9af50cda15a433479c4f2fa15a3cbc79c4f1fa15a3c7c79c518fa15a463c79c4e7d9cfa3ada8cfd19f1d6d46f68de8eb6a19342b486451d9a15a4762882d0ad22094b7e85692dea2671fdc8998d552269512ea2587e49dd3476ca4e92cb20723ba48a64ffd8fca106ca124fff8a563ffc76e87ff1ffa1fb49d587d1247e1d1c3a28dd323121fa487887f71cb61f944a586fb25fe) (ReplayFast.packedGroup 6 0x38047e4831f0a7e159426784d11c2e39dc73491b5203a32d477854638fda492c4f891bd1d1e285485d8a7d1566414c99e8a811e5e464478c82fb0fd62a2c7d491391d4e3c744f1901d28c6252c96f89f91a4243cc95f9417164a4e8c9c68b331b764a9a7cdc67b0fb23e3a738c52b0fd242b43f691a71e3227c49258ab30df6316c17d8a2119160df4689947b231239c43358f9b22423e3c3f58a8b1d9a1d646d787d91f5244e475d9031182e4074931894b204e3a4c68c8d211cee0f3c8eb87f519da33cca258f00a15b14ac3f483030fee1bec62d8b7305f6288480b8c8b28f6414c6899189256646f48568d911ce219ac7cd918d22423e3c3f58a8b0eb236ac6d7875f0fb23ea48188b27182e46cc74990571296409c54083cf1df22d0478f9193280e47bc96592911caa32d473b89f1269942b637d901706fa462485691211f1e3b3443b90fd0fd6501c89e50fd9002462478592ff1bde3ad47008fc9063e43f2856d189280e475689e8f9123a93f0e9128fc29c1346f42958a210fd251ec70492bd21e6435674790d513f2285c832905320ae2a0486691d923220c0c5b987f71e1647943f58a89201642b49d1935b1e6e518a80bc865202d3cb67089488a4b30df492c8f391e5a40726e7d3a31b75405e91f90170cee322c1be8d1328f646249428dcf1b2e0c0c9ea8d230fee316c87c8dc7262217ac8908f8f25623b3443b87d9100240c460b8e171e323a4c73b8e0512963632702c8011c0a40fc8248eb524664c647188fc89b1b14ac5108d8d2312362c6c494011c0a424497f8ab10fd62a2480a947c9b2f14ac3f44dcfa02e19dc70291890fda44847c78ecd212221dc81f8edd262e3e946e7852b0fd1373e40087ed06fa1f646e780f71961405e7028d8b191651ec829837d1a260e0c8c4928522c6405c8c586750ce2365c6ca8e4d0fd228841818d230fee2dcc6e392b11b624cf454089f119fa285485d8a7d219e43346638f3912961fac5448f092842405483a8f1d13c61fb45599229219227e496f9191282e4afc9c690d3220e2cd45b690b3247e3b147608e0d236e4e02762cab30fee305c90a8ec51f124c241628e9b198649a47e491d71999331e80b86750ce2305c8c5923f22c64f3c6638eaf099e0f1c3f6949d1c66399c3f54cc7a8f6458c8c48e4d1442344c3f4928506061fdc6e392b1267a2a048298db10fea348c4f88cfd142a42ec53e90cf219a362c4a58f0913c627e45088d8514f243448649191191644a47258ccd1002447c70a8cc716e62d0470287e327f21fb4559943f1cce34b496f8fe70fd62a2495f8b33202a434c5a691d716da300c6028eef21660a449c253f9a8f6458c8c48e4d1442344c3f4928506061fdc6e392b1267a2a048298db11a4627c467e8a15217629f486790cd1b16252c78489e313f228446c28a7921a243248c88c8b2252392c6668801223e385466393cf16e638146c492b3227a47bc9fc93df0fd62a2c2b38f67242a4414796940b26f64afc80e90e721a603fc9c68fe7220e4e7c5b68c03180a3bbc85982911a564e1280bd1632312405c3f6913d0fd63ce4924923f223d49268c491ef1dba158c27b9110a02f458c8c48e4d0fd20c0c3fb9017284247bc3f585671e7216547b38edd2491405e8b191891c9a1fa48148d1306fa4f5418187f7202e36c45b98c8b250a51cc7015029a2c6462483a87eb25c23ce482f54739b1a46246c58d8928021fd475b8e0d22c639343f493d521f217ac3f19311202e2884702947b28e640a44008d6727564b0475d830b1a4220046b387f5213a373c7f98f010206089c01d93a8a0532d04925933d150227c467e8a15217629f48678ab323b21fd49088b3716a22dac859922920a643348c890d31b164e9484e894b1e12278c4fc8a111b0a29e486892df16664e049c694171512467e79c8f2c9c0751ec8b191891c9a1fa49258a21267a2a0482989f11a260df49ea83030fee405c6d88cfd142a42ec53e90cf219a2acc8ec919121f217ac3f18d8d1b163624a008b410fea2dcc6918e0519164a1480e8ec11c0644e470887eb1512467c80a8f1d13c64b7c4fc92bf282e434c9c6910716da42cc8148d671b3a34b44008ccd274a305c91f912d287e012c7f3939f18063014777829112964e12814d47b22c646247268a210fd2492c689837d27aa0c0c3fb90171b62407489c8a8921f217ac70887eb202a380c9148ec1262236346c58d892802316c5b98d231c0a322c942902919ba38bc9d288011b9e52f4894917f024e48cc8af4e2fa67a2a044f88cfd142a42ec53e90cf1566476478e92df257e467c4f189f9282e4e348838b6d21662cd482990cd2322434c60b894b2912384c7178b6921c54e9631893a49c5f330c9348cd91c5e34248c34dc7a312371c6e286f5252234a292fd1891e32420440090dd26bd44e69709258a9274624a6086311fea1f54432920709a2524c694949d285a40e490a9139222e497c93f93bd26bd38fe80e8e0306023b0418187f705f64a1477f8363100248fc71f94c10c623fd43ea8865240e1344a49942d242a445c7628fcf1ba217a46e093e71ac6503c9d84e3fa03a3bfc1b188011916333491f836b0a56288471f8ab313e24b3c8e08e3528da1bfc37d86fd208e252c3f58a8926fa40549c68e7d26f138d6559924b13e2407471f8cfd1c6a)) (q (ReplayFast.packedGroup 6 0x19f433b87eb15162dcc99e94791e163ea454091bd207a33f44a58ef913c6285487991d913f242ec9d1941714fa36ec9c68f1d1c264b7c95f910716da2da48598eff1916333277fcab320a6463c3f6924b267a2a0477c91d9232227c467e8a15217629f478e92df257e434c5a087f51a26519c7508273209a484471f4f4fa47e3d3c3f68d6706c6344c78a91291dba3bfc786852b0fd20a9c7d2905527ca3f0c3f592c1288e1d6c3e891589f4b344c29587e906c63bfc7868f151dba3ffc7d29447244a133c1e391171f663e447104f4f8fda359c1b18d131e9e45349d58eff24ae0c047608cc31a0609cc6f64f4f8fda359c1b18d13250a3bfc7a78f0d0fee495c1808f47213a09cc893923f1e2a412415383ad1a3240747608cd11c9e336466192151bda445c703942924fe3a44a2384cf291a36649f350ada13a42629f2c7ed1ace0d8c9f24d13a3120e0c689837d0a561fa4856935f22c640ec7258eb31f1244d43f68ebb297a45349d59129203a3b047588cd9198613446f6928b1a0e44ea75dce4b1d7642949458e4f09a2159289ad1632312392c89e8ea325961fac26891351f153e268569163231240ec7258f89227a1fac79c905e9f1342749428c8b1d6640c47498c5b18a639dc7c49017203d373e3f58a892016373a80bd47b0a5628843f487ed2496405c856935f28be46f44f88e8f142a42ec53e933d1502414c83290cd156647648c89163231240ec725830316e61fdc1be894b1c12305c7fa94c11e921b243fa910324b21fac544900b202a3f7c2138f1d21e647947c192df1a824e8c9b392bf1b764e349d64e09a15a458c8c4903b1c96252c9af9017210251ec2958a210fd21fb4925945f13e22acc6458eb320623a4c1be8e09207a43948fd8fc91d6a52f482f51fba15a458c8c4903b1c961fb429587e9202e0df4661937f0232133c1e38f15209249b4a4e4f898a561fa43f6924b156642b48b191892076392c9af83030fee288480b838328f63e248fd86310fea305c840909d058a49644a582870fd62a2495e947c9d6742b48b191892076392c9af852b0fd20df41c1909d1d663de42678db11f1247ec7988e710fda330c07b8119196139c68b19189227a1fac79c905e9b6342b48b18f7920c24a1481d91891c96407c6d8913d0fd63ce482f4db1a0761ebc3d9947b0a56288468987e9215a3de426892b1267a2a046d88eb3182e0c0c3fb894b26be2dcc80b8c8b20a61fb45598e7128be3cbc3f58a8913e246f480a8ef919fa3d944f190f323b228546c289f92746464485d8a7f282e36ec78e938d25be4afc8698d0b23ca32d49cd4f799d6642b48b191892076392c29587e906fa0e0c965949d1d621fb47388f7920921fac07b8e33079e0f1c6584eb3a0764a1429587e906061fdc31887d5203e41843dd87c1259639c47598f6ca07742b48b1852b0fd20c0c5b987f705f6288480b8c8b06fa344c8c492851002333481d913d1ce22a248b19189227a2acc9af87ed28be46f4a3d89f120ca4764925900b19fa285485d8a7d1e3a4b7c95f89e313f2505c9c6910716da42cc829918f2322434c59a9075202a42049038c17233636ec9d1894b21e5481e3f691891fea530431887d5247e219490384d1293a44c429f87f516823b5c367940f23ca2d9c8718e792332307c659934b16c62d2459792111d82524a81dc52b0fd2322c6668801215a458c9af83030fee288480b947b1a26462494287eb15163c2c79c903b1ce23a8c8f792cb0ace4b6426892b1256e2ac46f384d11dba252c93693bb09f24e9460b92baa56f4adc2ca8edd1ecd39c68568f390fda4b8482f50ad8a561fa41818b7305f6288480b8c8b28f6414c1be8d1323121bec85687ed1566492c4f8933d15023cbc7cd8c171ce2200466687d1250e3e3c97787eb151619f4a3c8f0b1f5244e477c87f5168246f481e8cfd13c640744a591d9142a27e490890f3232242eca0b8b37274629f49c68b511b763c748698e13209a4b7c883936e9ce3462429587e90df63e6c60b90ad0fda27c49258ab30606316c5b982fb1442405c645837d1a2651ec78c8e7128f246f48328e8f23b2285485d8a7d28c61f4481592871f1e1fac545867d1e163ea489c8f1d0fea2d0481e89e3203a252c9ef92df13f248448798e77257e505c59993a3215e4e345a68dbb1c3e2db4709904d1f4d518e85687ed0a561fa41be9463244e1fac89c83352039489e8c4852b0fd21bec7cd94631d9a448433e8c8b20623a4c80b8e7128f242b478c8c1718b628841be947b201640549138c511cee4f7e55987ed13e246f483291d924963a3c50a90bb14fa278c4fc8a111b0a29e486892df257e2d043fa9053267a2a04797919112964f7c85190f321ce48449d1938d203a2cd49539139151236ea913d0152016462429587e90df63e6c1c194631d9a44848c5867d0fea489c5a08c8b20623a4c80b8e7128f242b43f691a706063c6460b89f11566316c5b98a2106fa344ca3d839d1a3e0b0c80e8f351c2a44e44a58a8926163ba42678e10a8c7322c8188e9328f614ac51087e9215a1fb492589f1202e39c4a3c91bd1d1e285485d8a7d1566414c99e8a811e5e41948ec9191234e0c0c3fb8f1923121bec7cd8c1718b62dcc1be8d131d763a0475a9463201640544f189f91422361453c90d112964f7c87990d51bde) (ReplayFast.packedGroup 6 0x44ac84587e3285a34cc88d522fa5de3c12965d2e9259539167828e451e1a48ba965cfd10a5637527d1cfa31f81375691f93cf223e1fa49778dd52596344c67793191c6e44ac845909d291a506c3f1942d1a66446a689d23f223e37548f784f70ac54b2e27b92ca9fa348fc88f8fd12312344c8ea92cb09ee3752689d4071fa314ac91f93cf25de4ba47e8522fa45e4c627e8d1ef1ffe3f442b152ef8a561fa418187f70a4e4bbc97491ef1a264a1495a8f6725f6504c9b88e15253a13dc7929111281e305a94ed1ef0fee3d9ca0992fb27761fd494e93e91b6e15ac2b187eb0b2616347ff94bb1e72424c891862d1b0e514c6cf91329e4b47bc29587e906061fdc7b3941325f64eec3fa894b213a0c045108527247e29c4959928509a6133c27b89f11e4a4444a5d933f2666159ca10921521fe16349bd87eb1e7250448929099259a448c400901d23a605b483080ff191624d47fd8ccd1cd21d0460191e71bea47229b8d23f26e21fac89e943309ee52ea95ac52b0fd20c0c5b987f70602288429b8527247e316c97492ef23de4ad45389053256646f49428edd1fea3e549e7904926e2305c82c87eb1512322c8059015296650cc29d921920ae13442778a81256248a44f893552726252c77c8a150836108c77990f3219a42ec7ad922b2746350453e862d22de43646b68f1d203e3eec9c690c9220a43a48838b3523224afc5b68b67232e42cc871918721be3c845588e111ace450480e52efa5d24bbc29587e8a5df29c482992ef0fda3d3c400902b13e22acc68992850606492c3fb8b730a56288499e8a811e5e42b43f58a892016405477c8cfd23b228548c890bb14fa3c7496f92bf21a643c471f8e0d286e4274a0d8c8b1296333473e89e313f2505c9c69107166a2db48598f5f2612149c4328537284a4e049cf8b5b16b2484c65a85c90c1a4a4474154258c5e509480f841f22814e7e6458c1720561fd45a0938124223adc9cf91271806301476686bd199d4c2629392850fda3d7c97783030fee344c4f88f4f16e614ac51090ad21e238fca1b909d1dba4c2480f82c322963e545598a7124964cf45408a891df247643f5900b19fa285485d8a7d1e3a4b7c95f90152836252c73e89e313f2505c9c6910716da42cc59a8c8b199a4a7c60b90531e5e46448698801205648fc7118d83030a256c70c8c050d721ad43d6947f199e4f149c05141a57e441c5b690b3166a434c400902b0836108c915914127024f148c64f5f86062dcc5598a710fda492c3fb852b14424cf454090ad15123be48ec89f10fd6402c67e8a15217629f478e92df257e40549778d1321e238fc9428f4f286e4274a0d894b1cfa278c4fc9417271a441c5b690b3166a4a7c7d18c8b20a63cbc8c890d3100240ac394887520c21c743958f5f1dba3e548a59309058646fc81383c3079e444a813cfa3252a409c80494b71a8e3f7a8dfd14b1f2a3b746458b730fee20048158441252a388c26f8ecf20b246fc915909b27024f148314f5f9e9e20043f6872b06062dcc5598a7124961fdc2958a21267a2a048568a891df247644f887eb201633f450a90bb14fa3c7496f92bf202a4bbc68990f11c7e4a14a1b894b1cfa278c4fc9417271a441c5b690b3166a4a7c64590531e5e4644869902b1ebe42f4400872b20c221d43948fa31f264a5420d94a5296e36a469850bd8e52427464587eb20560f3c21f87f527023adc9099127217a13cc8064f5fa222440c1e183cf079a107c889d22b270150de40086310faa407c394872b1fea2acc53890530fda492c99e8a811e5e2a2477c91d923221fac8058cfd142a42ec53e8f1d25be4afc86990151002322c4a58f49199a39f43fa8b4113c648444fc8b33282e2d349c68b6d165e42cc5a48b69275e41346e790f312ba256c80094372226424c7af50f1a15a1fac80a900b15121fb418187f70a5628849258a711e9e20044f88ab3250a322c666894b1cfa09cc13489e313f2505c9c690f10c621f5480f90612536339494a92030af23db294dc7f70c621f5480f872b0e523d245a087f516e629c499e8a8115123be48ec87eb201633f450a90bb14fa3c7496f92bf220e2db4859894b20a63cbc8c890d3202a0f0c1e683c7270a33a494d8b2f169239ec909922b217a107c9a78f6ca1e30c0c5b98ab314e21fb492587f70a56288499e8a81215a2a2477c91d913e21fac8058cfd142a42ec53e8f1d25be4afc80a90f1129639f44f189f9282e4e348838b6d21663d3c400826904e6322c6668f0d20a63cbc8c890d3250a305ca309139245a1fd45a0946723ae300c60282a51fc21af435d9385244a133c1e394a70bd64ffc1db91470c66350c804522d929629c499e8a811df2476480583cf278a5054a2d94792102452c2938e18a273402c76e9415227143c63f68f4f191633345598a7120a6492c18187f70a56288499e8a811e5e42b45448ef923b246443f5901520162dcc4f890f1247e149c29b8de7279e0adc1538e49284a252c60b8c030cea48b49a650f19e9e29c485687eb151240543f68c8b199a402c2958a21249627c455990f1182e09cc6f39139854e252c60191d6a1e30adc6f350ada5de1fb46898f39215a43c480e8e3f070244e2977cf4f10021fb44f88ab30df61f449748a711cb63ffc3f48a211f363e3c86e92ef05f60c0c180924b182e))) (q (q (ReplayFast.packedGroup 6 0x1fdc86b84df0a6e35fc37e918922c63ecc90490051f2a3ef271cce391ec646247a0511fa47e37543f68f49259e414c60b83cf129627c45598e67223e339c9e787eb151239247fe8fe9202a402c8c78675200239f467e89e3231a43cc4fc93a3142e41cc861922314fa29e478e90ed25be439c9c68b35191614ac3f48a211b9e41948ec9191257e4a9c666507f8fee2dcc83f4fffa5d23ffa674cb41259e475c9c28ce924d13ffe7ff8dd50fda396c3f486fb1f36305c9598a2113e24bbc62d8f8f0cd619dc7668dd30fa220048188c8b27fa3d2c78183631d2633c413a87f716e63c6473b873918a53c664008f1914e21fb49259479237a3a3c50a90bb14fa2acc829933d15023cbc83291d92322392c6f78f0b23ca1fac544900b1e3a278c96f89f926da505c9c64e4b90023c647258a710fda492c7478a15217629f45599053267a2a04797906523b246447008fc91bda3ad419b87eb1512402c83a853f1e3a278c9f392df13f21344a0b938d27293b367c7866b0cee51e462d8fff1baa396c37d8f9b182e4acc53892ef1d9a43743f58a8b1e1637bc8488ab30fda27c451091bd20ca47643f4924b1d1e285485d8a7d1e3a4b7c95f894b1e1640f48798d4121ce4e348838b6d166a414c99e8a811e5e46448698e0116821fd491f8c8b24a63f041b4836b26ba09cc782831b1f524e8c6dd8e1316d23a94750904d21624844855942d1d853f067e0911b19e209a49aecded21024d72848cdd50fda396c3f490911ffe3b3486e87eb1e163e3c3bf867725664bbc78385651e0648fc7119049288e0f1c9364ecd9baa1fb48488ecd25de20041b18eb522420a9c97951219baa1fb48488e229f1f37543f686fb1ffe4bbc7c7912110ee3b3484888011e963c0ca488e22a56737543f68fff0cfa1c047c7912110ee2004724923f1e2937566ea87f525661c0433e92e91ffe44f47c791210fd621dc4008e271c924ae26eacdd50fc64ba495991ef1ffe3f126ead2b31ffe389c29587e91baa3b7488e92e9256e392c4004dd59c4e4acc7ff91ef1baa4bbc37d92e928ca475495b8567227a448440090391d9a3d549918e4b22ca4422713d2b31ffe47bc6ea92ef0df64ba48ea8e271f1e1fa48e8911aa567375495991bd25de4b3c8298ec9200e3ce43f58a89129627c48f79015296641ac89e853b201648648798e8709a613342688cef297e278c3f193a3182e1fa451089f91d2e419450b927b14f23c7c53e90d121da4324882945723224afc9c690d3220e2cd45b68ea326323b448d69161239a4eec9f494bb18b61fd45a083c31aa651948fc8c8b1e0a446c71c92b11d7209cc0c68b7321b22ac482590b31f7636b42df90e924a648ac86f8d0a9d473b244f892b3237a4b3c80391ef1e721fac83584cd14424194a59900b13c627e450b927b14fa40544a590f327463a5c53c90d121922a248769105257e1fa4a2b938d220e2db459a90531e3e464486992ef1baa3a1c60b92190fc644f467784d109a63a8ca5687f528ca48a46458e3916e642cc8fc8c5b24ea4ac470690d91f7643a48a58b6721c6461c86f9489156238449e9514b9dba2d6c5ac860d22964164711514b8fd6452c29d91ef1bb6108c2938f5aa4eb316c60b92cf24ea37cc7078cb516ce438c9c091871e5a37c28fccd5523f152b676e8ec9200e3ce43f592ef227a47bc8358dd5079e516ca56923f235d52b626687e9297e33bc3f5853b23de3c1413a87f7278a52b483485a3229e041c8e64ec99d9248fc9e74ec99baa3b243f4940725de48fc894912b2116447c0858f051c8a0ac48ee4ec98b4e3b246ea92ef1e09501e8f7940726c248fc9e754079baa4bbc7824dd5a31237543f494071c993756a038dd5231247bc2b1913d0fd64b648ab92cb25054b668c491d5191633c41bf91ef0ac6134475192d91c9a288489e8a8b0fd63abca3d9053256646f49778c5b24521bec95b8f9b224220048188c171d9a4bfc9fe8e931e3209d47c694911d4e39dc4a587f716e637b488e937f1d0a27c48bd90b71d1e419474b90c3142e3c7c53c8e9921da29f46b68f1d271a43248829107232236e465a926b25224f146ec94ae9bab46248f78567207244f43f58f0b25de37548ea86fb256e3e3c89088011d9a4bfc7408fc123a23e1c6828d3f220537568c491ef227a1fac78592d90ace3abc3f18f3922ae37547d887f528ca379c76e8f670b2244a26f3d189227a1fac79c8de69bab20048c492b7227a1fac79c8e4d1ba94ade3e891d50df63e3a941cc8b199a09cc13492bd04ea2dcc3fb918923de158c268913d0fd63c2c96c85671c9a28847578a8b182e51ec82992b3237a352479c92b125064adc99e91b313c62ac45408a15231e3be485d91d914fa464478e92df257e4e447d88b4113e227e45088d8514f243b4873938d220e2cd45b690b3129636b29c8d189227a1fac79c8e4d1ba94b2e8c48e4d0fd24bbc9658ff51c9a1fa4a60923f27214b2e97787f7247e4a928abd2ff1e72417a8b1d18922c6158a9d7c801275e494a825d04b22ad44a629587e9247e44a482c93cf25de4b2c97491ef1fa2462489e87eb25fe399c7868fa322ae36949ee8da121ee472c2b14da5a79e369487b91cb0ac54e468f793909e1b4ba43f492ef1e1a4e427e8d1ef0a561fa47e892cb231648fc9e7911f25de506c9179237276a) (ReplayFast.packedGroup 5 0x4e3478e948925be384c95f910716d2434c5b68ea527093a1e7ff8dd50fda48fc7438e679e72399a743cdd50fda4bbc7439291293a3fd48c591031abe2acc9258a21267a3a24a3d8a811e5e447c5a087f5262e48448c989f1222213cc4ed8cfd142a42ec53e90cf23b22cdc5a890d31c1a38f43fb8fff2052435c29b8527247e0f0ca608b7312961fac54490150ae2107c2bb8f1d1cfa333c96f89e316d62ccc4fc90b3169a505c5b3938d165e2d248c68dc71a4637cc98a93c0a31b322c8c690b9199a3c5415b8f02a317375455987ed2496288499e8e8925de3a1ca3d8a811e5e447c5a087f5262e48448c989f12522444427989db19fa285485d8a7d219e476459b8b5121a648fc7ff8c8b18b64d7c71e8b731296462c338843f28be24dc8de90f313c63504a1d90e725be4e348838b2f16da2d248598b69233e373c82693af1e2a0adc7815111a5de3a1c7fa91110cce3e42948d3171c1a38f43fb863129823fd497784d309924a4486b923f0a4e14dc27b931522223e4c88b8fcf0ce235a46e091e8a62f4c5c3f18fff1baa1fb49778e871a923b0491f8fcaa62f3fd497783c7262e199c74384cf1f2138f67ff911f0fea3fe411082751baa1fb49778e3d1fc63c146a48edd09a6133c95287e31e66015477d8eb71a363e1276ecfff223e1fd49778dd50fda09d47fc82211dba3c146a4935f293a40e47b1941d06d6487a71ec2751ffe447c3fa8ff91baa1fb497783c71c7a1f8c75b8d55283a45aa7f1d11f0fea088413a8fff1ff20af476e92ef2222199c7828f91247e4a927c8d49d1c663e447f14edd9dba3fd415e521f9baa1fb494a8fff1f2638cc90f87eb1e724b84746511f9baa2acc7ff911f1e722a247a492cf0fda27c43f5900b19fa252c80a8e7d13c627e450b907314fa3c7496f9053231e0f3ca2d923f25d2305c977852b0fd228846459065282e47649c69191257e441c59a8b6d1c721fdc5b993c5216651e48798dcf1afe4ee426484d123963f2c9148ec72312352492f8f41285e3b0495393ef2006383494893830c1e3874a0a8e931dba3c547394ec79baa1fb491f852b1afe4bbc974911f0fd238e43fb93b91d8e446c7828f411ef6156c91b4d7f9e924b3c6ea87ed0a561fa47ff911f1e7227c451087eb202a252c1e7945b25de4ba471c87f7278a51e48798dcf15662a248058cfd1cfa278c4fc8a1720e629f478e92df282e4e34883906523b24afc5b68b7321662cd49258c8b247e305c94a8d7f0a6e3d4c7e58fb325a6446c78288011ce60604139902b1d2641248408fe91c3241fc70e4fb39ffe447c79c87eb079e480c94a84e125de4ba429587e91c72)) (q (ReplayFast.packedGroup 4 0x29f47b28d8514f2434496f8a891cfa278c4fc9417271a441c5b390e3267a2a0477c91d9257e2db48598b351d123cbc8c8919718b6322c9699187199a373c8eb90f32642300a8b1ce3d16e61fdc6ea87ed224e133c1e392951e721fac7678cb515663a1c9678a21249627c48058cfd142a42ec53e894b202a3d946c28a7921a24b7c5448e7d13c627e4a0b938d220e2d9c871933d15023be48ec92bf16da42cc59a8e891e5e46448cb92032452316c60b8fff22c652746458e33230e3a2c9518dce9e7337543f68fff1e724b8482f5127a24e20046ea87ed223e4bbc781923f288d449e74392cf144237543f6924b13e2252c7ff912726be4bbc7be92bd1cfa3a3c50a90bb14fa2acc99e8e8915023cbc83291d92322322c88f87f51ff2305c71e8b7316823524908919f166e1fac5448b5120163c7486992df16662d345b690b319d23334781923f288d35267ff91271a921f8c6ea87ed25de3b0491f8fca9efb09a47be51278fc6447c3fa8fff1baa1fb497791271d6e3554760923f1f95449e6ea8ab30fda492c510933d1d123a1c9678a811e5e3ffc88f87f51ff2305c71e8b731682252c4f892ef224e411c3f58a89202a402c77c8c8b25a63f347828e7d19fa47644008ccd04e6278c50a919128fa27e485d8c0324d2505c53e8cfb26fe) (q (ReplayFast.packedGroup 2 0x252c7ff89f115664bbc5108e3d0fee3a1c60b92cf224e4a548338c8b247e46243a58e6725a63c143f58a891002333413990152016519a94acdd5224e133c1e392951d0e305c71e8b730fee288488f894b13e24bbc79c87eb202a480c7679229196a458c782827315664b3c3f6924b0fd6402c67e8a152176) (ReplayFast.packedGroup 0 0x3f287ff1baa14ac3f44dd58a5637543f6924b223e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000000000000012202000010000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000000000000012202000010000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000000000000012202000010000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 148, 169, 177, 181, 184, 241, 252] 0x1002000000000000012202000010000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

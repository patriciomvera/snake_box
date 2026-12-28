import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141d9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x11518f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb6565234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10e195) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1101b9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1c5) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac2582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x10d1bf) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 30 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb255d2b8)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x102159) (leaf 0x1da394568a5)) (.fork (leaf 0x19a324628c3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xc357f23c)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107147) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1762d4598a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca33462845) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb8569236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15a29416825)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462855)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234466851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c631c61883) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xc157b2f4)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x104a07) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x420740c815)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c436869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa25449815) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c69873)) (.fork (leaf 0x1da2c45688d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239434865)) (.fork (leaf 0x2023045f8b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4f01e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1101ef)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb4561234)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c629451883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2d459893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca354668c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11b806)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1ed)) (.fork (leaf 0x1111a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x10e18d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c631461883) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1151c5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8a1)) (.fork (leaf 0x19626c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1141bf) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb355f2bc)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x108159) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca324628c3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c48821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3344684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd219422825) (leaf 0xb956b236)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1141dd)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0xde19c17827)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb155b2b4)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c634c61883) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x72064)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11e88c)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d83d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762cc5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x2023045e8b9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5702e)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x110197) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e1b1) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b839) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c629c51883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3346288d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca354648c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762b45588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde19c27847)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb6d66234)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c428831) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722d4598a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ae33c638c3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x19631461883) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5d03a)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3986b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1131c5) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1101bf) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbbd702de)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c456831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b839) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4c821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc357f2fc)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10f1f5)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ca35462845) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7c881)) (.fork (leaf 0x17e2dc53897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xb8d6a236)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10e1dd)) (.fork (leaf 0x20220438841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xb0d5a2b2)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c632c61883) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11e80c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce324638c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2b45282d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8b1) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20230440841)) (.fork (leaf 0x1822f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb4d62234)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d2394718c5)) (.fork (leaf 0x10d18f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15629c51883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11f80e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3746688d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239462865)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1aa33462845) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762b45582b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb7d68236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1131a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19416825)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x19631c61883) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x6704e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762dc59893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac678cb)) (.fork (leaf 0x19e324638c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d639c728e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1161bf) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215429815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11a804)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b448831) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10c159) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c668cb)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238440861)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5)) (.fork (leaf 0x17e2dc53837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1151dd)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x1822f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b454831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17a2d4568a5)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43683d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c434851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045c8b1) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x17a2d45683d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2e45b897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb5d64234)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1101b1) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x11218f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xc658523e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b740a8848503810a2e153828a82e3234c0b888d885b3054420042d795de1a44166ca7314c1082e570814504150b060cf86070c8217fa15fc7a911a50af646d8b8d11b10ad60db8adc856729b45108ac2856300245198a9515910abe41e8b8b10810a765398a7706a10a6e4b8897303290a66426884703310a5e572855d109a205214ac3b709fe135a149c93112722bea148c50315522b82146c8e305190a3e48e891715f50a36473819885170a940c9428795c213fc04b820085072b8457784d700820802140c59d15ae037413fc103020a065a13ac097153a2b82139c3330662064a0f2caeb10da079212cc3050616065a12bcf931f4507260e48dcc84ab07246e5425383923722128c1c91b8d03ae0758cde849f03ac66e424d81d6336a125c0eb19b109260758cd682a7054c668424782a6333a122c1531999090e0a98cca8483054c66441ad835a32ca11cc1ad196108ce0d68cae846306b46564227835a32aa112c1e918a1088e0f48c4e844307a4626421f83d2312a10ac1c7185d07660ec8c1e841f076460e41db83b630420f6c1db181d070e60081ed03862fca0ffc1ed17dd07f6568878c83f32b542bc41f795a215820facad3050504de567813681372b4c04d4047959e011a0f9c91f15d507be575890d172a24420f5caeb1106079649b890a839b03ec56c41c99b8200046e141c5996a185465b41c183662b720d8c08b010d06be4ba8977032900b657282cb005a0b4a0d6cca7033e32a20a9ccc5198e04860a98adc81d7334c0d18cd481c731ec0718c7c8017002c6468c7b18fa048400581e703d232340758c4118a2318c0058c8f18d631d2090cc551646315a075cc7d18f630dc58f8c38801707bc07581e918a6079c62281e5186a07646128121035e06c40e081c5035a002c7d08f9f1769002e0058bc2835b06b45e841c583922f6a0e0c1c517d106c60e08bf8835f06bc6044121839a305a075c1e903ce071c0ec81db18ce31a462a8c5718a231046218c37187230c460f8c1101d6070c0d88bf117e62fb45f0812117bd03ae6008bfb17fa03ac0f541ef98d631e20f6c1ed17ba066c5ef41ed83622f820f5c5e315b107a662381a11891079e0e381e51865071e0f381e9038e070c0d88c03180a2ff45f88bf317da2f8408f8bde83d3076c60941e783b230820f2c1e503b6073460a41e583b2308a0edcc0b000630320eccc19033a306a0e6c1af038e301a0d7c1c1035e2fda0e0c1c503822f9a0e2c1c9038a2f620e4c1c9039a3e7c7ce8bb2839b002c5e041c9835a2f3a0e3c1af03862fd20d7c1c1035e2f920e0c1c503822f5a0e2c1c5038e3e747cd8bb0838f002c5df41c5835a2f320e1c1af03622f8a0d7c1c1035e2f520e0c1c103863e6c7cc8bae8387002c5de41c1835a2f2a0d8c1af17a606c40e08f971f2a2eaa0e0c00b177106c60d68bc6835f06bc0d88f991f2e2eb20d8c00b177506be5e481ad95a62f12005cacf176d00260048b61001506ae0048b5f001506a60048b5d0015069e0048b5b001506960048b4f0015001e0048b3b001500160028b0b000d068e0028b09000d06860028b07000d000e0028b05000d00060008b030005067e0008b01000506760008aff0005066e0008afd0005066656a8ad115ed065e5698acf15e906565688ad515e5064e5678ad315e106460058acb0011063e563800a831b2afc005418b956a002a0c4caaf0015061e524800a830b290c005418392a2002a0c0c7c9000d05fe3e3800682fb1f1400341758f82001a0b9c7bd000d05c63dd800682df1ee4003416d8f6e001a0b5c76d000505a63b5800282cf1da400141658eca000a0b1c763000505863af800a82bf1d6c005415d8eb2002a0adc639000d056631b800682af18cc00341558c62001a0a7c62b000d050e3148006828317f4001413d8bf2000a09cc5c9000d04d62e180068267170400341318b1e001a097c58b000d04ae2c480068253161c00341258b06001a090c5490005047e2a38002823b001c2a280048237001c2a180048233001c29e8004822f001c29d8004822b000c29c80008227000c29b80008223000c29a8000821f000c2998000821b000c298800081e7000c297800081e30024296800a81df0024295800a81db0024294800a81cf148c00440df8a3e0022068c51d0011033e2858008819b128400440cb873a0022064c399001103161cb8008816f0a7400240b585360012059c299000902c614b8004815f0a5400240ad85220012055c28f000902a61468004814f0a2c00240a584a6000204fc24b000102361238008810b0914004408384820022040c167000901fe0b2800480fb058c002407b82c2001203cc15f000901de0ae800480eb056c002407182b20012037c157000901b60aa800480d70474000406982360002033c1190001019605b800480c702d400240618162001202fc0af00090166055800480af02a40024053814a0012021c0850001010603f8000807f01f4000403b80ee000201cc071000900d60378004805f01b4002402d80d60012015c069000900a60338004804f0194002402580c20012011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d005e002801d000d0056002801b000d004e00080170005004600080150005003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0x1b6c57045358cce2b6a299c0010edd036606c8ad68a631c94571452f8e422b8a158c93f056114b6000825a8a572064572452992262baa293c90d15d514964878aea8a47067c0914521833a021a06ec0dd15ad035e06b8ad681b7036c56b42cb85962b92018c19b006106e60dc8adc85930b2457241b5836a2b72039c00300e5147e0908ad50c4114760cf85fe840b08145704207840e2b82101c20315c108261048ae08a37242c575451985a62b92168c2d115c914463318ada8a1f197456d450d8cca2b6a285c65f15b514264088ae48a0f06ac5614503902a2b92280ca6515dd13ce0048ac889e3297c57744ef8e4e2b8a275c6b115bd139e5338aee89bf298c57744dd94c22bba07cc0f915b103de07b8ad889b3136457744db833a164a269c72315c5106638f8ae28467002429342218832107c57c4045808a2b942af8ada83b708cc1108c9b193a324c6488c6b15ae042c56c8c7b190231bc0ed8c5518ae12ce2eb8aea8443088463d84b315ae31ac63781db18aa02fc62b44d19d0a0e5c74344c785560ab40c944c395ba05dc0a581c089832bac4858b9107cd0bf601c802905f903f607e8ad888d711ac5ff42218442321218ec31d1ecd12f618e8f6489670884643444d889a30aa0dbc1b7187512ae4098ae4894f2b7c37486b4894b35a43768d6a89472b7c373860d0d71128674288e91d0d127e0028196893b369c0f38da4893735dc6bc8d691ad6357459c8d54893338d44278e3681ab1b6457040d395ae035459080d2892b247c48d8ae505420b2a249c7310e4112360a88408859f2b941698b0f059d122e03480670381120e57082090402102402b83c680bb01742b88ad889032824215447d87062bac17a81ee837706ec56e447b83ce1d1456e8ad9091e016c0e04479829a2b7223bca6d14d62bea23aca7704d60f6a239c8e511c22bea237c59d047b2b5c06e8b0f01b1088e13584ed07b508563208649032907a655c856483cf2b8c0f3823d15b9079e3a58ad8838f192c3268194835b0eb423083da82a7066c2ab40eb95be1ae45b986b481c7102420080ad0f5e07d2070c87910ea0652060caeb121e2e6c485400b88de11cc075815303b2330c0d68223042a002c0e381e703d2328c6488ca518aa31ac0708c551922309c0608ad681c330bc62180e318ae31546498c91186e30e407085df15b1038e6288c3f189e319463a80e31911085610a8c5f18d631ca111cc6b044631d4645800b194911ce2258cec88df33fc6774239889633aa0ecc23908de088464581d9044631da237cca10442321463d8c7d193e324c5928c90844307646358c7283b7070c62d41d98386085463041c3844211bc23981d903b611ac0e14473889a30b2237c1b7187911ae2358ad917f615c45fe446b97f601745fe40079b66001c6da44699bda00146f7446795d637ec3f78dfc88cb2bac760893d1d7d118e79b83bd1e71113e7c181ab1f0908967c580091f19088e10a8c65044a06dc0f38c40842b088c227844d0429113e0db8c3e889b309c614809115ad112e6708ae30c9e338a223cddf0f5e3782100c20115c1110e57582f5032a1f7c485444195be29c421cc6130d6106de61b8099187106ce56e81b300de06da21bc1990342065a219c4ef149a1382218c6e90dce0a62216ca2b140627da215c9f9172e27ca213c6b715bd109609080990dae0802211c13103311086194831f032d107626e8aee88372bbc54c896b14bd10364b0896303290ffe3308ada87f7191c57143f790f62baa05acae505a600b41f183db016a01ec0cb40a98152065a1fac45d08ca2be21f9c73115b50fc63d688dc87db1f843f3819480bb017456e43e9874e0f741e3c413082a065a1e2c3c7078a064a1f3c91115d50f5e4898aea87ab13d4138898f07b90ef623b8a1115c90ec62058b2d08090ebe0808199000a09fa1d5caeb11221764485436986d213c4138834e8753227472e42f591220bd21d0cae30c7e1a7c390439f953a0b74570439d8faa06521cdcaeb111e1f54486439995c61d1434c8724872f23e44798198872b1f5c4ba89f287232cac0dc403380662b5a1c5c96f12da06521c2cd1d1a6503fe07f8ad8861b0e94186437591ba2da446d4335866a2b6a1b9c63f06e318242ff41a79e96069c7a6436d875a1382196c7ad15320cb21b3cad9069b08dc080434b82022b6207dcad9163a03ea04cc0990b6e2b621a4ce591cd9069676681a51d9d0cf67b6833c868f2d3426f43458dc62b8219fc3ad09b10a2624b8288835306a47bb433d83523dd2186c4ed09c105ae0b5830c82ab2b6c33081550cbd0cd60ac81570cb9050e0a18ada865b0274469432786aa2d041ab432595ba122415a4321834e0c82191cf15082e3c5a190c45b081e11f4252431d9ec213d47b1431991ea2bea0d4cf7103523dca18bc7d5111e1dc43b741438286053c32e430f8d421a7c0ca409d91160c3a00cc01901390c5657587cf05ed0c4e49b88da861f22240ca41bd837a2b72186c13d03290c0e5478a9715f50c063d1883885ff0f7c5a083e085fb054424281be85f720ec5c7883885f32b8c322872685ef2bac441893712250bd6447819485e31f444fa42ed8352144204cc0990b722b82173c4db15dd026e57085b901350a8e151829f03250b960cc82990f3a2102170c3db07c601ec209819685bb)) (q (ReplayFast.packedGroup 6 0x9f4296463d816e0dac0cb463b95ca0a640cc87810a550c4618881968be7116c57c4009952e0022099c8d30be6237409981988c7303142f046378ee614ca31acf091e3918ce68b81d51a3118c668284668a7b2b7c39d86e50a89095e56f853d16de14fa0e1cc6b038506de12b8045036d18be68b866f1a3110162028b43081118b656d860d0cde1432315cd3f1a8d18a60828ad8801328c40044627941e27ca312c49115b902e604a80b88c4720f45c4883e8c43013c0da461d9b9e09c46e8461784c6064a300ceaf07063ac22f0c4110bc117fe46e813311a517f6300851c8bef1b942fb45c395c21b9c2e145fb8a3a06522fcc79d11bd17de3758afa8a4339f47494089811214822fac5b3032917ce3ce88dd02fa210a2e3c5c7051a23622e3cb690b5a171a097c50b025e14322f8ca03141a2bea2f7cef91e1a3c822f6c7ad145e210a2f5c365032d179e7a084911e8517962a7849d035215440ff833d048d178e11081968bc3103c57c45df8f461de44b085328baf1ba40cc45d39a8e35722e7c18111b5172e2cd88bc88ff103c23f84088b931ba42d685388b8f0a340cc879d11b917162ae84ab02620ffa09ac4eb026a109a103c2051656081a2e1c61d0a85170651884f28b4f13b42d345bf88322ddc29845bd8c8618fc0ca41538ab6054a1e1c97907862bba2ddc14d0a450dc631f83708b731de429945b78e62191439545b589ea13b426f45b1805600bc06d45af938a271c0cc45ab81222b5a2d4c1e70a610e4656e83910569169e27a84dc8b4b191450489fc8b47097c296430d861a2bba2d0c1df03ba064a2cfc2630a590f061e083bf0325120632284808b3b00dc0bc80308b33259c4b481948b2b259c1bfc7a30a650ace1bf892315c909be137878715c906ae49081ab0e7a0aca06ecad701ba2c6c06b42559e3209522c9cef11e0909367708eb5049916467458e9e8b1f398473d458d9cc239d22c5ce3b1ca116267078e24841f383c71541c9841e07222c3cd6f1b0916166b78d8a8b07112c6ac45819a8635622becd431abd10de21b8d32844f089c687446b99ea343a234c2271a11119e67a8d0888c7113c2358d86889f113c2348d70889f112c2338d5a8897112c2318d44889710dc2278d34886f09242258d1e8493089c1248d0a8363067400782730361089e120822719ed0e36571817b09262b6a194c94707190c7e194885510b60c7c21b4373833e25a434f83728a2f253c2c0449794761e4a226ca3b0c4d111e55d875287272aec388431d957619fa11fcabb0af908ae55c867c827f08fc09f40a3847e028a050c393014104ee24b813a83db145c11540498a2e01220e1c1c3190207b42268c988483070c12084471905069e0d3831c8aa7069c2a9454f8a9e154a2bfcf131e4915e67888f248aef3ba477f45759dd23bf2129ceab04a515ce7418e988ae33a0474c456f9d063a5a2b6ce811d2d15ae72c8e6e8ad338c472345659c66391a2b1ce331c9115861258e1a800f3644003455f9b26001a2accd671af5155e6b28d7a849f359c6be400b801634aa0e1c24f03863172127cc5918e108967bd8224848f3de411242399ef63dfa0ffcf791efd07660ec8d12801707640058d1483b707fc67c41d98aae08e4127824703b60764660455783fe33f22aac1ff19f508967be822483533dbc0d4431d9ebe0c722a9cf5d063912f67ad84bc8aa33d6425e41a79e6a069a2a7cf33034d0b4e79882d2893b3cbc16942559e5a0952232cf2b04a9094e75e825284a33aec12841a59d7206942328ec6834b069476a424b9bba092a122cddb0489090e6ec8242839337540e440079b46001a118cda10461087e6cf821e841f366c107446b9ada11a66ab84679a82118e698844f9a36112e6838249844e33ca120cc9703d9089e226844b0492090465c8c95044d112e2258ce4889b31fc223cc5918d906de5f681b684af2fac0db422584ae08942278f88844b08947c8425784ae111c2278f86888f08947c741a7834e3d242318f3e834f069c7a942d385a63d1c2318f3c85a7069c7a8425584aa3d142318f3a84ab069c7a7425384a611947654253834a3b62128c25108ca3b22128c1a51dad093612684651d8909360d28ed28497092c12684471bd509362348df88497119c7034245848a092c2238de8849711a46fb424588ce3812121c243048a111c6f3424588d237d2121c4671c0507260e48243088e3792121c4691be507262338e00800f0724003849d1b61001e0038dbe84630954118849d1b5d08c60038dbc843f094c10f849d1b59087e0038dba841f0944107849d1b55083e0038db883ff07fc12681db197a09120ffc44b19d107b60f6824b048608c465d41ed8896339a0dbc21f036e113410781ed03fe11aa12dc04515ad02a60008ae505a600b4054825a875f16d456c80990b5a0eba091c19f02ee052c091454d80021f7c3d2876e85e3283c178454b94e229dc13583e2810f067405d8097010d11d6538847486db2bbc276836c86e3067c1b8400980122b2218bc001062d152654c8a9d153e0b6457042a9855207aa2a3c1e70e9d0a5614a8aee82032b6401780270201151656f86b916ce1ada07dc0fb01fd02e60d080b889af135c57744e189c22bba2a1c6e115c1150636e8ae08a7f1ad456f453d8d662b7a29dc6b915bd14e636f8ae08a6f) (q (ReplayFast.packedGroup 6 0x185438884eb01220d5423e45238992133c37a817715b90e6e3ef85e6861f1324267852315b6133425880290e2a1c1c18787090e0e00a425884cd0e0a2b7c388861515c61cc4346819f15d60bd437e851a861f2b945758ae312360e6c18786fe8e2b0d6458d83528e232b8c34686150e62067c57582f50df213ac2cb81950fd6149c45388cf0a651bf627585970fd60652291c6fd0a4605dc56e470b95d6067c38382f509822b9413547098e0e00a425884c9097e133c2668a530e1229cc56f4709833e2bac17a870b0e122b945758ae30faa0e6c159835904e214cc56d865d0a5e2b741fd87a908f2121437a83cd08111c2e0ca847d15c60d5404884db013216cc56d8ae10b7e079c56e814b04011c26382826a8e0f2b8c56f868d0df62b6a382c37d06b11bee08780f30df62b8a380c2b30a4d014602880fa8dff2b8c3798adf0b2e1bec56d409181222b5a37ec14d15b91bee39885bd0a5d1be63468a7314d11ae635c8adc8def1a6454d8a688deb11e4291426f8eee09bc0d68ae48de704b456d8adf0e621a34378ca7309d500a6014848515b91bbe572826b01691b963d48532888729c4534409d95d607ac49b87e5088500a601484b1099212fc267809c8dbb177431486e08d8b259c37144938f521b72102cae104122c7410243d395ba06e458981ba813b2b6c57186e5013a1cc456f409d95be2b8c57583d30bb617642ea8ad9013a05dc56e409d95c61914277819f035e1b142918127092629c404e840907a1124e24981e715ba013c0e044938926065a372c68d15bd1b8e3ea85b88dc32b5c01e837d01b51b763d58400892702bc05b83e287a72b8c3228adf0d1a124a1e5ca0f13f900a601484c9097e133c266843d086a1b142918aeb15c60f4c2ed85d915be1a341e543d388c22b9436e43cb95d6220c23083d307962b942048a99053629a414e82b306291b7e0158025037119c657181e7046e19c42df43f1926e0fc236ecaeb1106130449b46db8f521eac20546d18566246c1a846c9832a0a6c3d487d50a651b1e2ee85b08d8b053456e4029887e00a235bc6b715bd1ae602785ab846e07021f9c5bd09dd00be2ea8ad880530d0c2d58ae3096213241f986db15c600a4289851509621324017865d15b500be57183f3068616ac5758adb08820f6c096806900ce13ac52886c90d7200bc31481bc8d730d0c56d86c90b5611041ed806700d22bac57186d10bba1b742d5834315b611041ed806700d20f8c00786c70d721b140dc46dd81ba00ac01286c503711b4657586d08db72b6c32e844107b60f8c09386628db3256436bca9914d106f629881e7037918a62ea862915ad1b463e781ea8d932b7402786c715b10c5e3cb83168d8f2bac57185d509822502362c48515b91ae60678027019a023457c8229018a08bc07d80ff0142026a23ac02703750fce3468ade80530d0c2d58aeb15c612c426484bf15ca0fcc22484510052293c52d8adf0d9213ac3638ada80530fcc5728341068616ac0cf8ae315ae2b7c35c86d1007a0b2401c80290d8a11d403381b88d8b2b8c56f868d055212cc5348a9d0d891b463468197015602dc154840b0a96176c04e46c788821b1a364c73115b51b1e30a81ac8d8b0e4457046b995be1a3435c86c50e622b6a362c44115b51ae609381ac87e70d041a185ab15c602d456d8adf07e61ade34684408d6b225404883548967176c17a40bf817e12cc56c409d95320274534441f84fe107c35646b3853a09aa357cae504ca1462356c10702122be2331c0b7032d198656d86131412142a19fcaef09da0cfa1c1c37d07062bac1eb87cf15c909060e182410cae31ea300cae505922d1c16845e79282175428d45e58566251c2944083811a020c15a45e383460662037c401081601bc2f1426d84da2b922aac2710cc614ca232c5e70bc9094e3008252849b1984300824c84ab179c12a444f8bce11920d2c601034907160e28554839318740e442438c3a090a0dbc1c5036e113c6c542458c3a09122b0c61d0ac1076e0e281da844f06dc0e2822683b307140ec4583838a06dc2c14469836e07142344463838a06dc2314437838a06dc21b4249838a06dc1244241838a06dc12041c3838a06dc0e1444b838a06dc2258d5e8a9f179c2a741a78bce069a2a9c5e70aa50b4e2f382d2893b179c24e45778cc215da2bac6610ae9094630082508d53198477246a78cc23b9a352c15104111a8e24d8d3d1a8d1a76385870703311a6e56f86810dd203aa34bc485029a0702348c1b5166606f218fce35063e38da33fc69905f119f6572830b007a0b4233acaef0d322a7427846718d322b82337c1b7038a341421b4669860e0c2457c46679236149a332c1510375197e0d48551067a197a06ac53716f60352331c7cd0fa6065232ec73115bd002e0e28cef0cba002a330cedb07863b720e2cadb038a2b7a2f3c5e715b906de0db8ad68c032b5c300465f9f02089232ec1db03b105be0b7817d11b5196e4ef89dd03311246248848513e919661bc838115f1195e649810b1921195656b841508260f1c13f803301b90b060ca838b0c3e0b022e4c5c915c1193e4af8a6882db05d40b688dc8c9b2a7455484e0842b2b6c0ca82150c0e04ba2e7c1730b9d0136019804d0061192624284588c232b7c3738611084d191e131864082af13ac0ab853e8c83) (ReplayFast.packedGroup 6 0x392c57588871c99126e6b1849a8fcf1bb410d8ae08fbb34b43478d2e8d472b846aa8d610d451f5e23a8f0c8fa71f7c3f281948df70df437d47c586fa1f123e6c26b03591f2e2c485878b0e07223e4c26b09da0f8a3e3c26b0a311f1601e82d48f8735a410b8d6a84931ef456c8c7d0cae09223e0c8d7173a23523dfc1950b6614ca120c2410f7b315405f8c568f2735246ae87928d1f1a3c57147bb8eb638b23dcc4ed075a0cfc59b84e08bdf09442f747b78d121a2c0ca47b58c9614723d9c19704d20b823d8ce35084238da3b3c21f1ae636222f1ce350bc638da253c07d032d055e253815680c30d440308358843f1d9c10f41c98ece0722118c7670461157e3b3855e800f1d9c00347ab89da0e941f146f391061bca166caef10ee0b323d4caef0f4f220c278473b92c61cea315cd770936129431547a1877a25f41e183da8f3f1a7456f479b9a2e19dc68c47978f3a238c1ba47959c6a216c71b47939aea34f42c0415b825e056c286479195d6246c3e783d68a6b14d45b1850c8bbb177456f469395be165c34984ea8f1f2bac08680f30bb602723c6c00503311e2e0d684610f1301ec1f1478782a2058a3bfc12104091df63128a2f05b11dde04a872a8ee31dc428e47738c3e14723b8c1210c3e2b7424784008edf2bac3f181e48edb123c16c476b95de223427847698dd615023b3cd970e7e36520ecc1d91a0a34322fdc5990bf5029e05380ab06ad02c605b80b106ad1d9648d82b3025a02bc1a8427984f214b23b1cadb0e6219823b0cae508c2098416542d989fe0b623afc5bb03611a3e3478ade8d4f234c5cc88d48c3b27ec5bc89f089e72a8c279415782ae06622e8c889057d0c6647683188ab32bac441893b0a35093e2ac824f1ad235ac6b08d551672354a2e6cadf14e204d22bbc5cd0ba206ba129c0bf0a5d090e1298576843f087c12141d983b2349a2bbc6a70aed092e3538efa848b091430e824b1c391d761228e188eb7091470b475995521414570473f95b61cfc56f471f8d1e1914398852e87db044c38f426d822a25d41f6855504da14ca05cc01f01711ce656b81050b76036a362c8770df11a5e089873884df1dec13745e78bce2baa33fca9d15c2141435246478cfe2b8a2efc1770d2d0e9e1d386468b3b1f5c2ef442b88c20ef456d8645085516564448594891b0a9c2ce43b989fe12320d8c00d03610aae15583b88583045416045e390aa108442d85e28777223c3624169877605a2348c69115b900264a180088b7f16fc57146858d12181c31f851c83fb09c40fe446b838a11aa07ecad9012a03f2341c6850d05035606a8ae08ea71fb43f5819489cf2a64273474f88e211b457c474d94e6137a3a5ca9d09bd1d2634684dc8c83181c27543b987721902128cea704a10b5e577897705ad1d0e56b803701b51a1e43886868e77182c28e4739821e21bc3d4871e8e6f2a042834687835e1a1a39ac3dd07c617741de850a8d0f29cc34386f28e5f0b040ca43b387660ed40c946838b2e136a160c111021a1a0c16040bf817e2b5a07fcad901fa2c4c07f457584a615d2395cad901fa2c541a5472992ae28bc2d246a99d1e06963548ea303490e6e1cd8aea840f081c570415b82b60662393ce8506d63a1a392caeb110e24dc260472394fa141a390c4d3170214ba38fc40d0ef614ca38ec49915c9164671a8b4b1c6d09362c8824c8e2f2bac443851a873b1f6c1ce47118bb617641c5410b82162b5a0a4c41502921012385c0b3032d1c26742863d1d0d1c1e5708d53094a1c166ae8d7284832b5c63582408bdf127435385ee817309fc05c46ff880202b420445b3910222140ca44db910a16cc26d447988f211ea14fc25f053e190237dc037059508860838109044209fa37acaeb0baa1bd22f9c45f0be5126e6bc849b1aa6357237acaeb110624ec260466795d621dc33346d79ad21a746b5461585361b5a2eec61515b516ee05d80bd032513267498f211d4e3c3412884758d4e3be220fc733142e141a0b1c48508010286242840880532b5c0b180290a26145425884c9097e133c26684750142107a23fc5db0bb2065220fc16915b90a06134871481f303dc59080f8845f0264469416982ee16ea096c2b312360d52093cae30bb61bea050cae514b62964527819f15d62b8c37a85dd0baa176c2ec8195053605a409680910dfe246c1eb894715c62b7c56d8731024e2b640338069001e2b74242847f08120f4c1e38413083e00ac01381d10d720a0407f8229045e028404d46ff95d60d5415982f68deb2b945758ae30dea0acc48d8355012204b237acaeb0fb2149a259c1d10bc104b656f812d15b61cc4275447582c6296c527802915d6144c28a84b1099212fc26684b300ce01a45718add08ea17742ea85db0bb22b6414d8485024e04b423f840907a62b7c56d841f08220f1c0e8802b0e622be4275837b0122036a23ac47512e21bfc135870488eb2b74033806915c61214204840100f602b40cb8adb0b7e079c23a848a896712cc0bb8adc8967132426786f4861f24dc4694163899a2bac0148ae3033e0c3c25985db0bb2065425881630a451bf634c86f3953a29a2291c7df0f4614ca0b1caeb0bb6067c2ec819515ae09c40b187150ef609bc37988a705ed0c3e56b8707005212c42668709061e1c2c2918adf15c61a340cf8adb0e62)))) (q (q (ReplayFast.packedGroup 6 0x2f4018416195be2a0c09a815b030205822dbc7d315d513e656c8ae1046e2b9405f847f15ae000418482cf0c3622cc1838259012e051410084f9118d11762ea85b68613117418482ce8cd319a41fa88c5059d244e4a380c08cb721b432d49118b2e10e2468c7310c2614322e2c5c515c91a5e11b84c28ce719cc1e9426d84da1a5c468490f95be183428681590a89243630688889217187c34242cd95de1a3416644df95de1a3453984de921317842034907953a0e7c47ec23715c11d2e57786990e9523ee0a880a091eb073c0cb48f18f1e16623a6caef0d1a1d32476c47311b123a604b88b282df05bc0cc48e590be03da471c2a115d62b94436887a91c3280c4fe48cf919e09aa46bc23705b91a0e2ec868291a31ebc3b6465f8cbe18d416947379432284c39b420b95b2025c0ef872b04fe085c10548cf95d621b4572887a848f1514286812f048d1f4e3e981e48e6f21b456f87310d0214f427785450e8e1b0437586bf08e60a4c46c465b95d624ec2ea84c0850f010c1438641825e062a31acf01064618d20c5cadf0d0222242a284ef11c61afc36087c10f39061e49d85d5115e0304344875282e71a24320416190da14340c3812f15be2a0c09a842702b6196c0c5816102e60ee4570837512720a4c1478736916705e445948cd80ea01fc1e948cb82420702464c73115bd2316575891b1189231e56c86ad15f208d439548c58fb20f5a45fcae1046e22d245dc63119dd22e63a084ee916f051c050460f828e073c34845378a6e15045c08ae0808f096c02345cf8b9e0664307815a8e531f8c39448b595c213fc0a882008d4b2b8427f86a490e71cc43db852e8e0b1c14231463188d618c440a477795b206cc439461b95b2040c3bb4405828e105420245fd8c3617f2459c177032522c63468731115d15f669e8d470afa2b7a26fc4df1752137207ecad9020603f2457c52f16d613ba451cd73046122861e189f08f2b1d6c3ca423f847e07e2124cad718d6092244fce430ad51f7624c8e0a8f431e844f8473d9c3e126439e422590a21f720d4c1a9044922563ec89f4912723645c488d691231a3c34684d6911f08c4122488d8eba38b2043c1df010d172e47385ca868b2da41a2488b8bb21032444c6810bae15122bec57d0f25162e34085d70d75091e0ac828c83ff07fc1234385870a16042c547078e0e118a43fcb5509b10dfe4b0837e9033070c23347959c5a1a5672188168c3339c42c6460592c61a5430286190f69162642388190f2a162436b858690f721ec575483f9c1220fa43ec9590ded21ee49b879090f31ebc1d8483f841e211c24c481383be193a2e0caa50b81032606483288ebf20fc575464f95c208dc1434603953a193a2b0c00f00221d7a2afc96f0d12180a122c55f0489001e00382448473157c2b041a9835208e20ffc1a903fd15ae409856a90ef204c7354817902639a20ecc1d9102d08c66c78230902b348c40a486790ce2bba43ac86d15d520ee347852e905b28bc41d437f90de0dfa3dcc82d15d51bee37d8ae487db1ee4577426d821e0fb2089c11304d902e600e80b88aab044c08a855483c31a3c0f042298e7e08a22efc5df15b907d63d781f4826f177409b47fd80ca1ff241acad90d5a20d457c405195b20414028427784ee14b2439c27f03991d563aa854690d71f8c4f848698402015c104481d9ae616123c9c81d0f2511967388e78843f39c423241b7836e087a433c4ed04e6203a432c9370bd9218e1c2857c90c3246c3ec85289033390440c485f83ce13ba42ecaef035e1d2242dc3c3074a1d2242cc5d90ea5207640e8d7290af2bac48b89330a5120762528d5487bf085c40e41f980ba07e21ecc3df16a60f623f4ce351c6e1e543f448539c52211a426cd8d0461212e6908814909327d45d189f08d5f0c1435748479c7e2062422caeb123611fc0f747ef8fde2baa232c5791cfa11923e5c3851a911e863d089f4897b0e142c0433d897a0cf22c5c7cb0b15132671f88191cc91196264846488c7362410f41c988c6072241fc47f0edd20f602a80bd091920ee4b583cb8c8a0f2a41ac2350399180e301861b0f6908fe11f8566905b24dc3f183d690571cc456f46f992d62a6437c473d8b12162a283c73d0a0d03e607c8ad88e932bbc539874888732b7c5418438904b35a43f38d6a90472b8c322868d0a5d0f2e3e883ca901b0f8c1ef84f5101920860f38208903f2b8c322852e8ef71a3c297437f8ef60dfa40ec7e7032d206e50387d113f920460d081988fe700cc40847e990aa0662270caef09ca13dc27047dd8dd21b9c2fb8853033115462a8833c8f7b13942748af88cdf1f743de866e88cb1fcc232458b8fd2162a0dbc7bd0fba06da2b5c7e90ad50d263f48348844f1ef411345838f7a1f742c144698f7a11a2231c7bd0fba118a21bc7bd0fba10da0e1c7bd03850e163ee838488971f743de844a80171f740058d3b1aa106a63f981a8867b1fcc19e48198fd2395240bc7dd1a7120563ee8d3690271fa472b4811809600c2407caef09c22cdc26c45d78dce175a406c5dd09d5197e3f985530cbd201e504864513e52016312848513e11ffe3ee87bd19de10da2c2c585043d1ff605b87fb8102065a2dbc7450d0216da01ac063006a1c2a333c66715c91fde1e1838b0801164670f85908fe73da43ac8f6a8fd3) (ReplayFast.packedGroup 6 0x1e1c05087af0ffa0c4c00188f30f3e109a1d0cae3074214bc32185af06a211f22dbc37d15ca2bac15983148b5f024427545978d1a2b7a2bbc88315d5153613183da8a9310d41e9450582a208dc10644fd80ba20e227cc5db0bb20bd614d819505ea1532274c8830d9113961bc85e08113024c04444df94e2166453444418d1a1cc4220427584ea158210cc0610169084653884de817302e4108821915f1137e44186d885631d1c158409d8d421a7c04e44d98fde0a943334085810a2bba1f3c3e7113a237225acadd0912016c34b44ad8fce02e2254cba713e5125657587d90a4a2b5c047812c88df351c3518d630c55112e4308aea86a7014c02c8352887324dc3f187ad107110be0e78adc885309ac1ad441b828e0f4c03f840687ef09040e28d0d10963524225879315bd0e9e12d8aea863701540c9431195b231f432b84688613382439e43078f4a16e2182c3b702c50af668b8d1915ba18cc47a428780da01dc1e942838d3213c2136caef1106106a11ec1d507fd08ce0f7852904171f7c23f41ad9e023bdc7848f230cbd061e48e872280eb01d4471408589fe0b9a03ac07515de2b7c04283c310e21d22042c07515de2b7c042887109bd021603a8aef15be1cc4042882282b70f1c13d840a810b2b5c05f8adf00ea2bbc244808515c20544438874d0a0a152420286ff04fa056c03a8aef15be21c42bb874882b72b6402d827f06ce025c4598906810b01d45778adf14e602143a540f7835e0f2a042c07510e22bba03acad700ea0eb44678489010a03dc56f86810d121a2c5708aeb02b62bac12d415b95ca0c2423082cf08b21d4c28a85130ede21b456c823700b602fc23f861b04da096410583e4828b0c6c18840f780ea2b7c398868b15d619140c3408580ea1a3c1d688cf15d602145728461059e0c2c18280f702b62b6456f86810d1a1a243458ae1046e16dc05f847f035a186c00084ad0952065c4598145050506b60ad8ad900ea2b7c3408ae1046e1a2439880f7010a2b944678461059e0c141858aeb07f60eb405f847f0c3600040cb88b30f1605143098a09050d056e07b8aeb00ea175449d871715be1a24345875281ef021457288cf08c22bac03a868f075a03dc03a83fb15d62b7c3458731030d03de56f86810d1203dc27480e109f21a2c34485b681ef2b7c3408ae10d161a243468ae508c21a3c1d682e709b213f428984f90b6d03863408ae10a2a13f4448408595d6246c03a865b15b2016c56f86810d121a2c570839d046e21b42938529017e11fc4a380f7000223a203acad715be1cc403a80bf103d01d6322808500ea2b7c398815b15b2016c07083ad119e12240d68aeb087106b65728461059e116418283070616145428984ad09de1e2c1f181e704fe065c395823d0bc1021603a8adf0e62056c56c805b119e12241fd84ef03ce0e9c572830908c20b3c18381ad095a12a427284e9046612241d38ae508c20eb403a81ad09d2139425484b509ea233c167830706122b7c1c683fb07ee1cc40ad8ad915d6251c1c482db0cd2231c3568099008222cc000847f0c0e13ac15e846f13c602143b8877f0f6908ce1198834835b03840ad8aeb074e2b944678461059e0c2c18283fb15be1cc427781e7071a0eb43c581ad04b2165c2ee861b11662b84000864108fe151435e89e30d090f66214842f0d590e9e03a83f710f501d656f873100ea02fc40f4075892a2b944678461059e0c2c1828489075a19141848adf0e62056c56c805b01c20e9c24a8ae5119e11841678307060a12241d6864506122b7c398815b15b2016c07084ef03ce0f64183830b060a118456c805b075a12241c482db0a5a22cc2cb878b0f7a072c03a81b487b30734083827f0f161ef428a84fb04650e9e22c85150a2613bc0f3820b07ca16bc13f852d05b604e2105c30715b2016c27287bd118e1ab411e82590416072c1d383d8847b014c041823c8b5f2b6441e805b09120f940d685970916064a03ac07500da0f622cbcad904fe065c049872a892b2bac436887a887321b443d43e584160f7403b83a780da06fa15ec86d048e190446d82bd15c21ebc16c43718f120f6a12dc86d10f5082e03f8075037d062e14d877282ff18b415a41618c1a162a0adcaeb0baa2b7c398881e82732b6402d885f0399038632288cf15be2b5c0ad848915be1cc44578ad900b613bc09c87d315d614bc2ec8127081a03820adcae508c228240b040e195d617641b880e10dc611fa09cc15b13022b7c54188cf0e6204e4457817915d62b5c0bb84ef03ce21b421e861312fa142c12d84950b9604bc1298545121e062c0cc8ae104e60e9c002820b116505c62a081710bad056e09c843d15be1cc44578ad900b62bac56b84ef03ce094c28a8613075a233c0ad8ae506120b3c18381610e6e2b8430d8259028a1a4403b81cb00fe1ef41f2416195ca184c398850b04b60b2c1be415b95be2bac3988a830c260eb424487851436267c09785ae82732b7c3098489075a2824398850b15062bac09c8aeb15be0e3409385d9081a2bac24483ad14122b7c3098731025e2a0c09a890f03321e0c0b0899e827311642308ae50f0a246c2ad87d90a5610e40bf815b0b361aec09c8875117910e64cf840d0b2e10e22d7c13502c316bc0b046e395d6246c1ce86e30a5220ba3e9c1e71195060605288b28063)) (q (ReplayFast.packedGroup 6 0x2b7413183c9011209c45758ae30bb215dc56d84bf16ae079c58984ef01b216f427c88790aa90226078804f00aa03742de847f0a1a067c28e81930242022407683d281e310d421e8aeb017e2b8c2588adb119215dc26684bf16ae03643bb847f0bca0d4413883c90db614ca077c35105660c52076c42f032d03762bb87a30aa90366571863f0a3a1f4c277407f808a036a01bc01315ca12c45758ae315b60044464803716ae0f6c03e857701ba004c57284cd09622bac06c807d1206246c1598ae3099e2b6c0088ad7119200dc5ab83db04c609a41f080bf0aee2b7c34680af15ba18fc28e84ef0242079c03f819f009e01540c98089078d01fe348807f0b6209fc0cb834b012606f206ec47f0f46155206cc01315ca0c5203ecadf15b62b8c34688c90c8a14ba038c08100fa01c42a483e0814310f42a688b2811b09c41378714806f15dc2678ae3011a00dc56f868d0fce29c4213408d80522b8c56d808d0c7e0fec0098ae514362b7456b8577099a12c425f84cf15d62d5c56f8a7100ee09d405080dd046e19c4570847f10fa1de406c83ba81bb0e7c03b40d9933e1ebc20b83b0815f2b8c57585d5098217a42df40a18c7e190c575805503260004131847f108a11f41a8408d95c602343468ade811b13bc0f38ae30a5e094c0098ae515ba15dc25f84cf0a2614545ab80a103ce2bac2ec8adb1436142c2ad8ad7008a143409780af15ba2bac3ea83bb0f5e023404083b1060d02be2fd814f15be1734538807703321b343c08ae1133e109449b85ce81432b7c33f8076806f2b8c56f8a71006e01da046caeb07761ebc3ea8ad7011a0ec411080db05660f5c49b408d8ef20454274408395ae064c019806d0e7213941f0407b8e020d42036c033009610f421d8030802715dc56d84cf15c601ec5268a57006a004c01bcae315ba1bf447e867e806b024432e84ea8027133c56b807b04ea295c526837d15b613342588ae315d614545ab8adf0e62109c3f386ed00522b841458217043a084c036869301060d6c01a80010a5a16f405580130a5d00d656b837d0b76064c01b80350e85020e56b825f04ca16ec0cb827f0dc100de1458ad706fa16ec0c98743006e042413f83f504ca0b5203dc4b100221f342bb8ae315be01de346844280db2b5c1be835104be02ba009c6dd032d004656b828700da2d5c57584bf096213342bb801300ee028418d819704fe004401485bb026e04ec116851300f61b84045808280f72b6c5ab84cf097e12c426685770022004c03b807b050e01b45758adf15c61a34050831b032e000c13f80290b7604dc09d822d0a2614545728add0106013c0ce8561011609d404c8097011a00ac078822901b20acc18a408d95ba013c2dd8adf15b62b8c06e873904520de407780ed046a023441a86910bca0484342839c81e32b8456e80ef01e203b411a88350d22251c090817081072b740c988b300aa00cc06e808304510c6e134871501560d9405b840b15320fc2057c08706aa0d440c980af032e00cc39c42f585b601ca143cadb0022004c03b807b00da2b5c2678adf0aee13342588aeb011e24dc1c1835500b215840de4201846e186a0decad7011e007c571868d0aee2b6c26684b1097e133c1c1835500b2019456e820701a6008a050c48515b901ee5718adf0e621a3457585d5103d01e6048835080ef2b6c5718adf0e621a345758ad90baa207a036cadb15c62b7c398868d097e133c575806d00f20c6c25f8b5700da01ec56d8adf099e01e4571868d15ba028400e802900ee1cc45758127002215dc25882050dee242c53881bd087a10d414341bd87c609c40de8add11662b8c485868d15d6049c49b832d013208020dec2f509f206740de431b95b217542df8399104106f618d81bc841309ac3c542018ac22b5a069ca9d15c61e3c57589370aee067c014836b06ea23643d185f480472b5c13f8ae315d624dc1c185bb0326036c06c80230e8600cc39f8ae5032e130402c836b0bb20d2c1ba81e70f460fca04ec06d00ee1a42009cae300261a3456f40138026027205ac0910de22b7a04ec7a30aee2bac3ef853311520bda009cadb002616fc2bb8ae3013a14bc3988ade813b1c4c0f788ad115613aa009c01115b612fc2678ae315d6144c2ea85d908fe2b5c56c85bd033e14740908adf0e6229cc36284ef04ea1b340c98ae1040a01e43588427026e0244109813b045a08a40098ae504b5004e56b837d006e034a008cadb15c62bac000801100262b8c3468ade802716fc2ec85bd09de1cc456f401196ae2b8c26784bf096213342bb82090b2e079c131809d16ae2b8c26784bf096215dc104859715ae079c13180130002004457585d508fe1c6438d8ad90a3a29a409086cd15c2080404a825b153224dc5728add01420e0c145846107a202d204ecadd09b22bac0f782b312362b942308ad7013a29a42d783d10de62a6447d8ae08b5f1bbc047835b00ca19fa2cbca7315bd08261318add074208245298a4d000215dc56d84cd096212fc2678ae315d62d5c2ec847f15ae16f428e81210b6e0d44048865d09de14ec0f386bd0402026449b88d30f5e1eb40b143a195d61f8c0f5420995b62b8c32e8add15b6098c0008577099a12c425f84cf15c62bac5ab8ad70e2a165c53483a10bb211fc2de851d09de048436681e70412080457080991532) (q (ReplayFast.packedGroup 6 0x22c4571425b90e21be212acaef068e135a129caef0a022e7c26e40ed81da2b8a043c333010d092e57083450a8508be3908ae2845b22bc571413d827a3a12110c4e715dd087600d80150579085e010801d057900be11b802f0b51084e1488432841b20fc572402d88c200b2103c28315dd07be571864510e506f64398ae28363068c26841ad8376009c25341718b7a21ca0b4c40b165e101a0b1c67707fd014e02f80530405056e0328059040504f674387270bd504ee048808f078e2032096c25f06a102c6022850a814f02c405384068203097413c40ff80ca016410640f1807a0b22044c96b0111009e0dd80270381030657585d512820302077ca2f0e2221aa076c4d316fa106206ec4a913e9021e045808681b324dc54c87ad110617fa069c0910d6d031657284610f8d02ce13d876c815f191431340a188ca3a52046c91115bd022651787e30c39020e27a8a71101d01ee0d982b50202065a037c8ef11ee2bea036cf0104963c340d6401195b62b8c575801115b2175456f8731104500460088adc80c7056c0cb4037832e099c17040298b260952011cad7007a041406b4013926e0dd2008cadb099a12c425f84cf15c62bac28a8b5700222b940368a4f14b6004c2ed80bf0baa176456b859906fa01bc3e682090dba09ac230842906a21ecc032806306be016403a820701fe0ca4069807a80270044572806d14b6293c56d84b115c62b5c0378023006e00a40088ae515ae0df441e806d14aa15dc26684b115d62d5c009819d03260a2c12f852d06a21ebc49b83e6802700dc014801115ca2b5c1be806d099a12c425f8b5700260044572806d14b62b6c575812715bd004e2cc820904d6118400983510f66136401e873880f70e3c09d813680df024432e80350bba1adc3e6403780222b9456b837d099a12c40378ad7011e0044572883d00da29542bb84cd097e133c5758b5703de2274011806500b2081c2b080d3055224dc0c988dd006d01be030826a806f1ebc2cf402386fa1334258842880272b9423086ef0a3200b44ac80b3015500462bb801109822bac49b401195be2b8c00884cd15d62b5c045808715c21a6426780bf0362026413a85db033a15dc56d84bf16ae004c01b86fd0c0e1aac0ca8541024224dc15f88d30f5e058a009c5db035d00462bb801300462bac57185d90bb601bc2ee81af002101be267816880472bac2608936802715dc57580130f2224da009cae30046004c57587cf126e1e3c1d581ae8047008c575893680471774044857715b6133425884bf15c62bac289851516ae13042ed80bf0baa176456b808d00461f340508a4f14b6295409e829b08fe0e74000816702ca0f5c242819300aa235c03d8ae100de079c04180910cba13bc56f82570ca2194c2818430810704b43b280830156018c02c80fe8157065c1e388b6811b2b6c3098ade81132b6c044808d12ee0222046c0370c12008a044cae315d615dc4a384c108fe25d456d80370046184c56f406f95ae175405f82b5036601f4084862904fe040c03780ab050101f6117834a80f708d4083822f0695008e01b8adb0046181c56f40238aee2b8c0368ae515d61f3c56b85e7096200dc2ee807d15b6133425f84cf00f6022404680af003a007c02c8adf00ca1a340118206815f2b8c25884cd0aee01b45728b57006e17740508aeb0f9e2b5c0f580c508fd0236046852281132b8c0368ae515d61f3c23f81ea80f72bac3e7800104c611fc422807a80fb01b457280370bba15dc56d84cd09622b8c5758b5701222b5c045808f15be1104014860700fa251c260847f15ba0284062407d95ba2d5c25880370bba2b6c571806d15ca024456b808b15be11040508607011e00a42bb84cd0112112403e408996ae12c401b85dd15b62b8c0368ae515d6024456b808b15be110405085770d1a02bc303808f0052036421d83db04e209a41318523011211fc33840d996ae12c401b85dd15b62b8c0368ae501222b5c0458adf0882028426685770c0e023c014807c818b2b7403e87a3087615541ed40b5926e0c02044c5bb032601543bb407d95d61f3c0f583a7017e11fc00087a30326155402683db07ba1c5421a88cd0cc501c674881a480db00dc2ee8adb09621f343098ade806f2b6c571864515c62b6c0098ad911622b7a009cadd002602fc1d04013890a004c5728aeb0f9e2d5c258801115ae00dc0458ae315be2b6c048844101421974346853b0aee02bc01a808f005212fc289851500da01c403e84b100222b8c56b803715be2b6c04884410116005c0478029011201540c9826307d102260098ae50aee251c2608aeb0f9e2d5c258801115ae00dc0458ae315be2b6c048844101421a3401a865d099a145406c81b308fe08d404487af0f4a106a044c5330aaa02341ea83db018a033c2f9407d919a0f741f083d50686098c1de845b052e0bb40c986ad00aa036403e406d96ae2bac25f84b1099a2b6c2bb8ad7006e2b8c32e8adf0d1a02d418d80110116024422080a10a76004c57280af011e00a413f81970006013c06c807d128e130423f8001032601b41ed82710a4501f60e680fb0ce22b8423f83170bad00de0098ae515d6096c0098ae515d612c426680ef16ae2bac25f84b1099a2b6c2bb8037086a2b7c571868d15ae0c6c0098ae50f9e0ef421e807d0bb202fc05784cf1192) (ReplayFast.packedGroup 6 0xc261e28adc856322041ea429d8d5e2b92143ca7f083d08ce08e83a082a70ec4575410d821a054a089c11315c508b62808ae283b7107457741c788822baa0e2c80b1012142a0c5cc6b000e090445d8d7f048207140ec81db0d022b6c39886450459001e6bf8241038a076445d81c7000e21340c5823283b7071c143418b9a0a2b6463e86570ffd060e0c58d8103b6060c0038d3d109a352c23782411175062e0c58e0b048222ec14e8d050dea2b6463e865718d61ffa14ec1db038e08cc2be888e850f001c143884c8537283c3ec89f2850f3534351425b85ae25d423f424b83860712119cd4d1a92126a105cae11aa6129423241fd904a08743cd8436838f002c6a6824e831709040e281d9001634f46a5824f047222ec23741838016093c69e8d4a82db106c56d401f803e008400d8759154e018a0a1c30915c9044e3988822822314d456d400d801a2b5a06cc7e10dc9034e2ec847f0ea61b92044c7f110060f5a03bc2a111660a6a006ca9902222b6c575878f0bb2220c49b83f109f208cc0b682b30306225c27680d315be0034346807710061854536818a801b02fc56d8aeb11062a641f885d5022213e449b82330566225c089818302da11fc000820b01b217643c780890f5a003456f868d00ee18545358143066e23fc4808497105a07f2069c897030609c41a88adf01a61a3430a8a6d105a062e0fe8287092e24b20a1c89709da09c456c83ad06560da41a7836106d6050c104837115ca117c22d87f515ba22cc11d818b00ba016c420418b95ba2b6403e81b3090e1ab20a1cad9032e09fc00186e101b606645728025100201f40a1833515ba079c11b824a82271cc456f41118112003454c80bf15d6175456e8aeb11060c3c04c893712e6067c3d687e305ee044414584c715ca28bc42187f90c9627f2088c69f021a044456c819f075a1eb40898a2f0266016c56d863f03162b6402d83310b3e0bcc32e88e48317064c24680f715c904ce22c813282271a7c32589730bfa2b6a044cadb01122baa03ec1cd128e01f2007c7ef054602bc572400d801e00345758936801f2b642ea8aea801b021c006800f0a3a022c139819d031602642b084b915be2bac570896b11061bdc536825b0d322a643d682b107e20e0c14e83550d6609c40898ae509f2071c19684cf09b9062e5758087033a2a642e881c715c21a644b5888308fe1bdc30f818b0a821aac56f451d92d6022c006800f04e6067454c8aeb11061f643a98ae50d3e0df453486b315bd0a3e575828f05260f5a11dc235047617ca255cae50a0612ac13886d0805300a419e404b95b2065c13f804b01f514663be8adc8a232b740ea84f08a03191413344f195ba08dc31044eb808a142a266c4cd15dd0c1e72e858f060d116622c883889c7107400883b709c504b61be812c89d32b7402d848f0951139e13e876c89cb0e5c001863c8837106c28844dd8e8201ba26cca71018d0f1602d8324821f021c1e240f395b6043c0798a1b0ab60bb226bcadd15c21214056410b9926042c648425984d611841d1837105c209643e244cf945228044fe44cd876e112a25fcae1076e02b220ec41d16ae0b9a189c0990625129e2fb84a70b8106c60d8813c815b2b741dc82d9015a015a21dc43b1d090c3e3d6830e80ef256403b427b84f6104c0b444b18ac615942c88e2c88cf090423344a995ba05442d5418d9afe21320c4c18d0306062457d42a795ca0a9c37d44a78e8e17da1e8c5d90bb6082c1e8449f836e384a016c02d15c9120e575847f03d50f5649b87a311a5083e10783d488fb1e643ba87be88cb35846bb44299c3e126442943d5885216220d6c79b07a9015e5708151004e1a9445a805703591166095884288972bbc27f825484ef2b7c346842684bb097413b444380ba18940e044418a4a2e74293437f86fe2bba21dc06f1d0d10de3e1849f0dad0fce50783f2886b1184324443389ea13b4129429b88c2122422c4221853608820dbc66f1a7a160412086310afa2b7c2c281b7104a1b5c00282bc82e705cc56f443195c2054424140c195d61f8c060442f8bba088a214c591108d0c5e7148847062e38da1cec825073910963f785e688372ddc287441995ba05e402a826e882f2b8c2df85d515d5102e57784090eb21e9a1fbc0bf0a350e7625286d715c2000c3e1819682a703cc1ce815287e71f641f943f58b5a239c46f43f38c8a03721f4c5b311a50f9e571868f105608b21eac62f10220af21e8c1950f461efa1e4c40d0b490dfe4af837e87771344001813c835b06b40a38196876324dc436844a87430a343ce886d00250e7e2e4829887331d6454e825486ff29c4129435f881a206a1adc4f509da1d2a1a3c759173e0db21a2c7590b690cb6570861f0ee61aac2a1432b84d20d941a7408595de13b41d28084829313fc1d2814886530ef406e84608637085c18f4221953208845bf84f0862f211c2c488551c690c1e30c8e9082a7190c0a943018fc20dfa063caef10fe1072061c0c3018e0d42176cadb0b7a142a15fcadd090a1992154c52f0a622b740f3805b03820fec56d41db83b2076c677429195ca213c195428795ae2b941be892883ef2b5c02281f6836f06dc21b83f6831704340c542838b8a2b6a119c23315d509e64448ade84eb220c30140d38cba034a137c8d715b908061008ad884cf))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec346818081032b6c1fd823709fe0544242820510d2020450481970a22118a02bc17715b60fec24283b7077208dc27f81510e622b9441e85d504ce10f4228883b0c9e0814434837d04e622cc02b80810151099e56d83fb04ce17541db848505b21cc40c0868f103d06060a882950c9e06021eac18f15b60f54570850f090a2b6c1ea8aeb15b203b62ea871f045a13340768455097d0f561ea8ad8897f079c25f40d38bb616cc069410f907a09cc08786c30106109a287cadb15d61ca202bc48504be0994459805689c3387c69e831680131d1c004443795c2354c252843689b3188c42087af0a310a9e572826b054d08c645184a504610f6613483d907c512f67048ae51c3e12643ca44b9832a16f42ad823d11ea0ffa12dc74904b6044a241c483103d02362a2808d0d8616f427741fd824e07f220ecad90cae31f423543d58d021d1420b41fd8f9e207c2ec838a825304a4234856b03f90e2e3228a0f07150496317879b024902ee1ea80bb083904763228a0d01b904663988119023a2432240c731103e049c445848083f3387c44681f889532bac3f1885688fb1cb445c4117822e04643f4411b823604743f4441f802a005c20f437f83ce191a0fcc6950fba0d32037c06f031f2bbc346837e825333bc12041258f1a0af208fcae1094a354c3e58d5d103a34f425e406f824a1a3c56d8645023e2bac037411f87ce2b6c3228763023e282439886130a1a04bc09481f915d6145c3ec84ef103e1d5c0af85d90a8e063c1e4435f8d1e02fc40f43478fb2191440f85d90ac101be56d845d0252049456b847d0d1e2b6c0a986450ec6047c3f1845f06be28c451588310e622824309850d025e09d41db84d90fc61914504873109de207c0f387410952140448285b3068e0db4270873b0c0a13ec2bb86cb03ae074c3e08659063201bc1ac863a895324dc2ce850f09071cec23f447d95b619140948763023e08aa143c921050d0fa61cb88d4830f1ccc502818682532b6c398861314121914097812886e71a04398861309de1afc35d423f8f9634142344129847e142a092c129024a0fa2094c12906e62b6c39886450cc208fe08f823f03ed0dce56d8aeb0fc6117457084ff0b020dcc40343e988fa2b6a1b9c22d0999084657086810b5a1ba4254412995d608443ec812915c213fc2c0880715b508460948ae1099a2bac3e78a710d1a0edc2428ae102a213fc17b81eb0dea084425c848305662b6447d86ff0c1622fc1028237012a02040cb8adb006a0dcc363857682532b6c398861301e608ac56b812884572bac3e7864508be1582094c3b70732121457589370f9e2b6c309873101e6286c094868100ba09d4322845d08be118c29781f906be15ec5158831045613bc0f387410bbe158c2c281e702fe1f4c1d7873b07d116160bc8273067d087e7ab821e88bf2bac2ec845e836f31ac56b86571aa606da2c0c3c312be09520b0c119023a0582107c587041d15f65708aa70b8515de02e81210d2115ae19a8cee8acb05fc0cc410f907a043a076c64501d907f66ae81fc8ac7068c0e7867a87bf2b840ae83df0e1d0e2e517838b13f914be05f852e8ac3281c20689f28aab115416e402b807200ac164454d8c8a23822a4c40500c514e669e846e887710ec268427594e209d21fec26b09da01821b4c37d0116127a0fec76703fa0da21fcc4f50bba0f821d8cd550a722b8218bce0b062d0d3670983b0842f35545708e0b0f76085c1a6862f06d2384a186c30d07de1f2218dc3f907fa070218bc31b062e18bc25e431b9c162b947148317108e0c6c25e40d990de03622a1cae504d60d64062802d00c21c2a287c6cb0d9a234a21dc66d087504a609481250a1d0ec61d8834c8a83183408845399a7a174c29c42319aaa357457088a3046207f469e84bc8a730da40fe87668a6b28ac50189f48a67177c14541f183e2076a298c74510d10d6613584ed06b1127e13584ed06a1042e63e8ad91c160d34085849e8a5b02fc40f452795b20254081834a8a4b2b7c34086ed0a89148e15985288a3b0a34189450789f613dc57c4501910e2baa025cad9017a012a21cca2f087113e602a85a089bb100c5aa840689b3286c53f89210a0d133e27a84d889731de42ca417b82f62b72258cd7f1099107e3d8871c8837227c05d841a869b1a5420f80bb8b2238a2012c02b004a06d204bcad9012e016c13f80bb069912a629c87d30a6d125e2ee861309da1f32246c3fb0951119e41488270a55090612088151a0a119a1b4cd3d15be1d9c1b484a51aaa12f2243c69d0e061c344288afa826724dc099447d8c8a1d8a0b1c55d02c511ae677835488cb065c0e7811082fb2b842d088be82eb05d40be850288c7234456d4225844a175a22fcaeb126e221428d43e187c22cfc1ee44418f920dc433144379aba228a205c1510772102a10bce0b15ca1a5420f831f1c52085c3e18e130f961c120e1c1c3102a341440c4435866a33ba113c24b044d107e7228816883b391443b441b9c8a15aa1eace4310ed0f163ae84b087631d7471743a18eb612c2118cd7504610da66ba846283b307646a5436183b23532005c1d900150d563378580866b19bc6a44241848211aa0e1c1c308d509661508258865b11f40ca40ad815a2b8202bc05715b90cae0bd84ee84430884577430f874610d206cc96d01b1) (ReplayFast.packedGroup 6 0x23e41b2839d035a178c1c240a783ce14c204fc7d105321362046c3bf09cd020e268866b087502061578443108501be5708aa70afa0e7a036c5d5017e186a02fc12702e1015e7ab8e5d00a6050c18381a500da0934738858c806b2b6c3988613006a191457587d901e6015c2b0868b0bb2207a02bcadb006a1cc430980f30c8a044402b864515d6063c3ec8a1b0e62117c04083c90d121cec2488a3109de053c39486cf02be147c076844d0ea9015e56d87310c2600d40798ae1011a2b6c57087310c8a1a04277806f091e2b6c5758ae108ba2b6402d87310c8a1a0429780351436184c09781110fb203cc14381e70e821d1c307805f15b62bac57087310c2600d432281110e8e1d0434087d901e60a1c1c685d90792061449b80830c0a16cc294891900ad020e56d87310c2600d4322811115d62b8422e8ad900de016c0f38681050e03cc3ec818f143604bc330804500620edc3a087470bbe11541c685d9081a0f240c2852f0c1e0ebc041873b0d9a1d1c3a088330f820c640cc88eb00ad020e13985b3032a0cb42dc85d7033220bc21383190426236202fc32502fe1f4c33c83af0e76017c2d98082811b2bac3988681068d020e57d8293123214a2037cadb15c21cc4322868109de2b6c3228ae10d022bac01a87310c2603cc3ec845f01021cec0908605033e063c1158729076e12141e483a7126e117456c8a1b025e04440f3808315c22b6c322868115d600d4398861301e61f6422f80810e761b2c366874103ce0484302819f074e11740c78a1b025e08ac14383c9146204440c28729076e121449b817908aa115c139806f05ca068418c87c10f5e0c1426e84fb09ee02340e781d703a607540cb8659014e040404588b2811b2b64348804f078d020e0e081bb004e110c02a81d703a60b9413981a108ca1bfc27d84f70cb2029c048869a810316cc2ce819480f306e415a812103ce035202fcae115261da2018c05b02f20ab4018403b883212d4043803a80af1a0430987310bee2bec53c842680a72b6432b8c7d1a7a0722021cae102a2204a01ac0350c8a2b6a01acaeb006a1f8a01dc3c109ce064a01acaeb0076014c01d803515d6010a029cad9127617542ac871715b22b8456d83e70109010e5708237031e13fc0a888490c4a2b6c3988a09100e118c06e83c312c2258c28883b90dfe11fc3bd820510d21fea01dcaeb006a2b6c3408480806b063c01a805315c22b6c309873115ca0f5424286450ec628240228463025e00ec57587e308be1a04322893710da1dbc0c384a906021d7c2ed873b0c0a0f240908a2b146219cc57d8a930b8d00ee01d837d054a1d8201dc03515b61cc4322805315c21a041ea803b09de2b6c24286451412118c0a68673033e079c0dd86790e8e2bac340893715b6184c398881f024e11fc2d987a30f7201e40098189084d00ee572883d032609cc1b4403588aa2b6c39883fb0c2600d450484eb15ca0a941be825f088a0b2a01ac03500a62b845758ae515b61cc4340832b0e8205dc1fd861307aa22cc2dd819d0076010c02b837d00be13d41a882650ec628243f18127008a118c09781f70792036c2b38a2b04fe0c742b1405f80a62b8456d83fb0e621a041958613084e1af435f86c10e622bac158848280af1a0456d86130e622bac5048056806b2bac49b8adb0e62014c5708681065605dc1fd8613076e2b941ea883d00be00041528a09025e00d456d873107f6184c097846315d62b843408a830466162c2cd8199029e1cec3af403586fa09cc1cc85a304be133c3d780350c22109c1ab86bf07d1017e572817707aa20f4459808100a62b845758adb00be0484398868107f6207c39d830108fd0206139836880bf22cc0bb83d515ca014c5708adb0e621a0419583fb0a1e0edc41e848501062b9457083b7010206741f5805e81031004040827306d1020e20384090f5e1d640418aeb126e2b8456d8a8310da1a9c46e837311361ee2041c27306d102063ac8aeb0d022b6c309873110da24dc3a3874115b6151402b86bf1432284c47640798d7e1b04469405f8d022bac1398255099e23c43794057825e24dc4368545048e09e435f86c10bf1014e2878485076e13fc0a886ff07720f5411b82d915b6184c3988ae5107a2bac0298aeb126e143c1db848505b21ebc27f8adb0c261cc457283d502ee015c340832b0da61b0c36a810f010e22cc052809f0d4e020c1be84af00f203aa02bcaeb0a1e0f54572883d00ae11540408aea80a704d428a851300a61a0415f8159019a017c26584af0b42000404f808d0e2a01841a0812c80bf025434083b9046e13fc0a88adb0c261cc407f85050dda017c2928427017213d41bd834f079d014e57283b7090a0ee427f81510dfe04d411b8adb0c261cc441e80ad0d1e132c25785a102b2014c0ad84ad0a8a04b20acc6b9119a065a056c485076e08dc056413582a2121435c88cd032e025409a81df03ba0a2c1874135917e1a0413a84cc8107138c27a842681032b6c39883b7090a0b641fd82670bb2176c27f81510dfe0ee430980830d1a29c4441832b09be2a5c04085a104ee0004504815d05da04bc2a381f703d21d42041cadb07f612141db84ff02a21bfc16c86130e620604504868f0b42118c285812f0656029428881f702be020c2b38135084e0e4c223815907be06442a34267871a)) (q (ReplayFast.packedGroup 6 0x2140ee80a1021a02b2050ce5d00322b940c58e0b15de00d463e824b1a7a076456c865715d602cc042868f0c8a31ac0798539031a0e841a4837d06b20ff43988e7109de35fc3bd849f01223ca474d8e1f01a202846828468821b0a8c33e40d18e621b4c36186d5056214ec303847e816700d400c8ae515de0df41fe826b0c8a13b43988ae10d0214b4046801915ca2bbc1be849f0122062c7058e5d1ce2012a046cad9011a19f408282ef0271023657283a515b202b41e382e109ee13ec39a846d08e20114356813905de0b8c168404b95c21cc434084a31a7a3a6c63580239c3e2b842528c7d049607641058d53006a0c8c7808f291dda03cc20e8d47086e35740b8881d069207e470981871c5215d42bc81610352055c24e8f210fae0944290818509a239e408b84c880332bbc1d28ad915d619142768731141e1f642488023003205440428149046e203c05983b9011a16841af861b078e195402584f101a20e241c384b281e7070c67740e78aea20742bc834d0349031e56c808f02060c9c058c05903921caa03fc34303720e5a00fc0b10e71006672e8aeb0c8a283c44a87d913e6008c0638e091aa631f41258ae1094a002c01a8c6b15b2195c6828311033a0d8429c8239086a10dc1d08349106e03cc413893715de0c8c7808f291d3613b47768e7100322c6c1c184ab0b6615740a081a70ada15d42bc81610352055c24e8f210fae0944290834d1aa631ac63e8ad90cae3414188819d086a357457084a5103a34f420e401995d6008c3228a0f112a20dc07988270fb2117c29a873115c21a0429689f3018e124457783a515b213b403f80e70eb2007c20282e709de09fc0f381390e560bcc01f809b0fee00640a681e303c1039e575883701e620cc49b87310d0214b432287d9141e12441d284ed030205ac0868aeb106e03cc44088330e621a0450780e704e2119c482881e81cf2bac39886810c8a13b41a88091094614ec10a80e6834f3a1c4608ae11d0e134446186e70a6d043608687150a7609c423389211232129a0c0cad900b60dd44698099039e23941e382f3080e051c0d340c795b2016c57586450fb2283c2488aef006a0e94398837d04d60d641fe829f019a06040dd8aef06fa0d641fe849f01222bac39886810a5a128c1d287d9141e191449b845f106620dc07980c70eb202b427780030d820e5c29d816b002506ee57084ff010a052411b80b307721684056835f04fe0734208803300e61f141c4838703a21d3a0c0c26b09da0c2c1618440818f1a041358aeb0fb20e9427680c7110205ac29d821501cf13bc1cb86bf0f81031e01a852910161cd40e783c6804731ac57586450fb2283c2488aef006a0c8c7808c7d04962b6432b8f291d3639747768e1f09323414188819d06c214e40c080231c1208e42b48349018e063425e80e7074a0ee420a8151141e191439883bb0e1218b427840e78ade15d42bc81610352055c24e8f210fae09447388520818f397424c8e1f006a31f41258c6b15b2195c6828311033a0d8429c81810046382411c856906923a6c794843506463c047768e710359008e57584991c3e31ac32287d9141e124457783a515b23a6c27687311cba0df40c5826b093e0d641fe856901220d2406381bb02a213fc04283b90dfe0d7c20a83c704fe013c01184f101f603440e880e70c7106ee72e84991c3e062c2b48349006a34f4577837d093e02441358c6b1a0a0c4463e8ad90cae067421a824b06c214e432283a506463c047948e9b09da1cc47768ae11aa610dc34084a51aba1074251881d1ce207e40c385750af205840dd81a8818f34f4682831118fa2b6432b819d086a00d412583610a722bbc1d283231e02191479487311dda031c407868f031a2b846a98e71094612946ae841d103a07e40c385750af205840ff81bb82ae127479087d704a214841dd84d1082a157439a41ad9c12397421b84bd030e15d42bc81610352055c24e8f210fae09440c28e791cca10a47098d7f0e0d0336276837d04d60d641fe82b9056e0aec11184410bba0414027807303aa143203ec8dd0bfe01f406681bb0359073e06681c983ce13ba0ddc08f06d60c9a03fc08f020601fc25541b9800615741e38734835b017442082990346069e0cb8365050106960b08521035217bc0ab41719c3e15a43ee83a082c7061c73c8575030a15e412881710fae06a4790849d02c5020e56d84d1010615020cec2271029064623a857e831f39fc74a41879cfa15c20c2ce7d1d29002e00585568303002c12741719eaa153a0b1cf550aa105867ab854e82b73d5c2a941579eae15420a7c30d15dd035630d80d480f30e4403c400f898e003a09ac60f15b904b6340847c82371cc40b041198e8e13ca087c16315b5043628086b48203046456f40f38bb60432076c241066903ae577868d01da2a7407540ed84d62bbc346843301d603b42158759078e04ec0ad834e81db2bbc34682530856152a075c76b00c1035607e8527128e13f2030c26b086610ac03082e081731a0405c40cd95b20414027807c817302e42cd87e88173045c08d831f04f2055c20a83f8815b123c2a440a19a7a351c6aa8d5d06463c047058ae51cba3bb41d882171c2639f418b85731cca15d40508e790af2094423a8f0d1e4212740d381a9067a113c31a8ef5034a0c1c7478e8711e6) (q (ReplayFast.packedGroup 6 0x13b4014803515d6003c5708e710fc6387c6a98c7d0496129400583231e022b6474d8e5d1dda283c24c80f306c214e400c8a0f15c21a0456c8aef006a003c1d684ed0e62125c230826b0412127c1ac8369019a13ac17087c90122128c16a801b020a013c06784e501960dbc031801306ed006670482390ad20d2400c827104d20a5c15e802504fe008c1a18d3d1d0a351c2b684370aea12f42bc852104a21f5c790815b0352055c16986351dea1aa473c8e650852384c6bf87068047397470f849918fa092c1b085391aa62b84252800b1c1208e42b4834918d6283c34087310a5a0c8c7808ad90cae036c6778045049203b40aa802309a212f42b685210aea09442bc87d71e42056c0d4815705a618d477a86a91cf23994214811f1c2500a6572846104d61f341b4821908a60a2c035833e804b0af472e8e1f0932354c63e824b15c212940058e09047215a41a48c6b006a0c8c7808ad90cae3bb40d184d119de15b40768575086e15e468284bd036e014c2908e13028609442148e670b1e16343eb86a9049a3c8477a815b0c6a06a416980288033397470f849918fa092c1b085391aa62b84252800b1c1208e42b483490d020c8c7808aef075a13b43988eed0e2a0d4469e80911a8e128c21b807f097a3a1c0c385210aea09442bc87d71e42056c0d4815705a618d477a86a91cf239942148e131afe1c1a009c0a30135003e575800f08ba2b842ea871f12761cc404287170fda1fac3db881e801f2bac3228aef00260fcc572837d001e0ff4012400f95d6004c322802515b200645708aef010e2bac00983f315ca0df4322803506b2014400783bd01ba1f8a031c6450a5a07241a5400f95ca09ac1be84ed001d0146572826b06fa13b43d68a2f0fc624dc42188a106520dc4220842101e1006601a8aeb00261914577802505821a041f98ae504d60df432284ed093e0d641b4809100a2006406e83bd001d014634086450e621eb451787e3126e04643d08459108604742ee82250a7500963f1893701de1c5a007c00f088200f418582c8801f2b9413583c3076a0ecc00786fa8033216426d875280272b643228e9b15de13b439880190662004c0a884ff046e014456c8013046e2bbc27f815100320cc45758887074a19143988a0f0fb212441dc86ff082a009404a808d01fa179404140258032009405f8724804b00d4575873115de2b6400c8013004a0e9432287d9141e12441dc83c7009e105427f81510dfe09fc16c80fb05e500961d286450fb2283c24883b9078e013c27f81510dfe105413f82370662221c27680e3126e0a141c183f7036a144401281ed03a216c428680d704520cec2ee80df07b50146572837d04d601440478103012a0d3c046834b09f203fa028c03503162bac4438f2900a214bc344868b0ea60fdc49b405195ca09ac1be8e0b15de13fc1d280af091e05243b680630cfa0ba402840af84d62bbc73883231e0231f41258ad909da39747768e1f0fc603cc1b080a1083e04143708569066e0d2469e8e850ada11bc2ba857902c206a40ab849d1e421f5c12885210d2a1eec6bf884c81430e941e382e107720ef4248408d817a02fc117817c8107023c0d08ad904fe08dc100852701fa036c02e8947008a055404f4023846234f4431401395b2191457784ed0e622b84340852d0026020c0098aeb0e622b84340852d15de00644438ad90c8a13b450787d9015e008c0d0808f020604e44a385e50e2e036c022850b02aa0ffc303847f02ce05941ba836b069e0b1428181750845020e572837d04d6023404781030105023601a8aef15c21a04572837d04d613b4046408381620d3a025cae515b2016c247830b007a19f4082807305920a8c09c81d108e205341c4838705d22422011cc7d04962b6432b8c6b01e60d841058aeb0c8a283c44a87d90026354c57084a5001600d439886810a5a2bbc00c8e71110e0c8c7808f291d36397477689370a6a1ee451888331242246468285f7014210d470484371aba08e41d083490046000c10e8cef0106160c2b680e68047341456c805b091e2bbc73883a506463c0463e8e5d1dda02b41e38759097633bc2ff88d3024a02642c188e5103a0bcc1a68407030e051c2ba813d043d004e575873115c21a042968aef0032221c56c84ed0fc624dc38b838301662b941358023011e040c1a7874306d609cc009819f01a1008e01a80b315ca09ac0c58e0b15de31ac3988ae10d0214b473883a515b23a6c2768e5d00960ef417081050dc2024469e84a30045012e0598ae50316382c63e824b15b2195c63580f306c2082c70f80350e622b84340852d1aa639c478086451e523a6c72e8d05086a10dc0b887bb0692042c08286e10122012a085cae518d62bbc1d2832309da397477683c719de0f842ee812f036215b42ba857902c206a40ab849d1e421f5c128810b0a4103463d1847e81672bbc00c8aeb18d6221c49b83830f7219143f18535006a1cc457086810a5a39c41d28ad91d36283c1788921123228c42fb80b30142023c08180db038a0b1c21740b39cba31f41258ad90cae03cc1b0820b1aa62b84252800b086a10dc1228171069200d41918f011e523bb40d640a1874a13b4135880b0e6a104c20a83c704fe00f402786e1047a0244039853b058610ba00ccaef074a0064572837d04d60ff41b480b309fe) (ReplayFast.packedGroup 6 0x7740028aef0006003c1d684ed101e121427f815107721bfc575893702a22b6411b8485075a1cc45078455057e0b740ac805d0342027c316400595ca0df4230826b05160862001cad915de13b43988ae10d02000c002808f0206001c02d8013001e2bbc198833311662bac4438681090a002a009cae506fa09ac0318059069d002e56c805b0206023c0d08aef09da1cc4575852d00c6283c3ec8139013201644a385e501ea0d3c06d817f04e209ac022850307fe04c40b7400795d624dc001888707062b640028103011e1c9c00e801515de39c46a98c7d04962b84252800b0d0200d41918f010cae003c1d68e9b09da1cc472e8eed0a5a1f8c28d8c6b01b633bc07980ed008a0d8400b849b086e07e412281710a420d24128856d0fae090c0c88f2102b606a40ab82d30c6a3bd43548e791cca001c50784290a16384c24b8e08800f2b94230826b107a1f241a782730c7a067c0688374800b003c01a8aef09da001c12c8ae515b2016c0018331066622cc5708681090a1cc4296800506720cec134801b04fe065c031813901b616c407a8033037e05341394005801e00d457784ed000e096456c8ae50006283c57086810e6214b402d8331066622cc24283ad09da13bc0f3847906120f9413984c7021e1fcc0024007801e2bbc0018331066622cc5758887090a2b6401a83ad09da24dc1c1801915d624dc00188870706003c5778331066622cc5708681090a31f41258ad91d361cc43e780f306c2082c2968a0f000e09c4135833b04d20a5c010827f032e036c0198273029a1b7a003c03515c21a04398852d001e2bbc0018331066622cc2428ad9075a13b427781e7000e114c21f82e107b6013c3f9848b04e5001e01a83231e023a6c77680031ce2397470f849918d62bac0038569069231f41258ad90cae1f3c0798361041635fc4268ae11a0a10d438381f9030e15d42bc8887126e0f5c2528d530026382470984291cca39e40c782510fae3c840ad81ff02ae0b4c31a8ef50d5201c47428e870b1a0d9439e82bd00a633ba00ccae508c209ac3e6883d05c209cc01e80670c0200e41e940179aa6357457084a515b2195c63e881d1a7a11aa009c00f15de1cc424b81c480072b843408ad9001e2bbc276873115d614b4009805b0006023c08180c7004a04e403182b315ca251c049835300b2283c3ec852304e2098c24a88810a1211fc022819f0062064a001cad90026016c575803515c21a04398852d001e2bbc276825915ca283c3ec80030566071c2ed801f04e209a42958509008a008c1bc8381006a13b412c8ae515b2016c5708681090a0eb43988aeb002e10140a3841509ee13ec203801905b617942d9860708ca04441908507046a04d2011c27f032e051409c80730bca075401485b2803f2bac01a8aef09da096457287d90e62283c159828315b20de401182ab00b62b84340852d075a13bc0f38005020a04e403185e50b66181c08881d5064a1154459803f067d000e0078013006a2bbc27682591c12354c63e824b15c212940058ad90cae2b9463580f306c214e411c8a0f0e621a0402d8e710a5a0c8c7808e9b1cba3bb4028826304d20af400d827f032e04e403180f51afe177c02b80030e623a1426883430c1a007a02bc23f0e0e21341e28e13069a0d240c385210aea09442bc87d71e42056c0d4815705a618d477a86a91cf2399410685871a7a1072028c00f002600d457784ed04b238246a98c7d04962b84252800b15b2195c5728c6b01e60d8429c82390e621a0473883231e020eb474d8e5d1dda1c541a88d3d0122351c2518cef086e357403f835507423a1c40e83490ada384c1a685750a4215e412887d71e42056c0d4815705a618d477a86a91cf239941068d7f0b0d00a6303850c800b121405681970f661d64002844504221592011c05b090a0eb4202837109ee111411d83e48037283c56c805b006a2b8434087310a5a12141d68405028e105427b84fb00320e1c00d808b00461774285804501b603a404e402385fe111411d85f3039606fa00dc147116611ec277401995b2016c09c88e50212041c07285f3013a0bfa009c0131cba387c01a8aef011e009457284991c12354c63e824b15c212940058ad90cae31ac07983610a7208e42b483490e4e0c8c7808e9b1dda39c42b685750af210d421b8d5d097a148412887d71e42056c0d4815705a618d477a86a91cf239942148e13103a34f420e401395d624dc3f18c7d04962b6474d873100260df4159852315ca071c4408a0f08fe181c07983610a7200641388269052e14242958045109e008413f8197009e008c039401998fa092c56c801306fa2b9407983610a722bac3f182b3038e24dc291888108fe181c0cf8a0f06f20e0457086810e622bbc00783ad1d3613b473880190052041402780630132006c5728ae1090a00d4088850b03aa01140398051087e1114326807880a30f8c1ed840f052204dc09f832e805300d463e824b15b231ac07983610a72006472e8e1f15ca12647048d5315c2129400582390ad20d241918f0115de0eb42768eed05c2065c09e8cef025e044422d843f000a15b41b684b10aea141c25e8d050af234f40e98521036e10746bf8d1704a2384c1078e6500ad00961be849e80470754088402195ca39c4012401995ca0084097802480272bbc01a800f075a)))) (q (q (ReplayFast.packedGroup 6 0x1ea43ac840308560bac16f82ce8013123c205827b082a002c1e3400782a22bac0018883006a1a342d38645000a2b94135837d15b21cc43f1842b100a001c72e8003000a060c7058c7d04962b6432b8c6b01e60d845758d05062210d424d884d07420d2444180351e520c8c7808eed074a19d474d8d5502520d3470984e11cca39c40b1400787c60024209802702b203ac03084ff09aa001a00acad915d6000c3468645110600d400785a70e620be40f38113000a2b94135837d15c22a743a387410cea1bcc1d289370fc610b421588050f560dc4209827f002a015402783c700c204ec2628273069e067c0a6836b08fe124c46e40158fc614b4441834b0132224c0c482f68017025c025400980062bac32287e3100a0014572803508560544441868d0b4e1cc4296826b06fa2b641ed83e300d2002402a804f01d609cc03040098a4e06d401583c6800b000c57580050d1a049c08988830bb20052002c0050006002c004801d0e622b64575868d0746122402d848d005e14bc30d8151024e0aa42ec801b003222ca00ec4e915b1006e0a8800104fa06540b48607078e1444088401995d61a3424483a304f6025c20a800f08150026575893715d6000c44184c115c20c5448c8008802b0034110400b95d61f3c49b80030d1a220c0938019001600741d58220801700640018aeb0d1a1cc4005802f000a0e8c00a801a803b0034392401582a2121449b8ad911061f3c1fb8383096e021c19884c509aa0ee445986ff01c61054142827f0092007400a808f0a4e001c06d805504d6011a00ec48502a21bfc0ac40198032000c00dcaeb062a24643e78883126e146c34681ab0e62191450782f9001e0f2c3d48a3114562a3c57d815f126e1cc41ff81110112181c1e8401995b2000c57587cf110624dc28d800d000a121400581510d1a0e8c27f86ff0772105413f82d90f5e0c5448c845f09da049c398802f07ee0e0c0d58645141e0be404180f7078e01f451584f10b622934181809102ba095a007c68d024e044c2ec81ae80172bac001831512322b8400580098c8a002409685d90bb61a340d780f70de628ac23b400b80062bac3e781ea800b000c5758645141e0a6c1ca897708fe044a001c03515d6003c001800515ca1184153800b15de0eb4276820904d60df42ea87310036007428088851102150c1b483fd06b216f415284510892064c22084d30296006200ec3ad09da2b94104846112761754212851b0736150c37787e50f6e132c25d8273082e052c053401b927617541f687e30e2d00660f3802680171174570400595d6000c49d85d5000a130428088851102017c3478084800b2bac001845d15c1000e5778035001e0eb4276873115b2001402d800b15b2001402d800f09122bbc2768aeb0032021c11b8003011e0254100806d01f202f44a384c10a02221444085bd037a1f6c0e384c30c2e1b42001c01f00061a2c344868f003600d43988aef001e2b640028019010e0eb4276880f01c2076c2898ad9046e016c24484c303660c240e084c703f6283c00e800104ba12e200ec5bb003a2b6411b836707b201ea005cae506fa118413587cd041220f4150829d0a861bbc13f8333066209cc047807700ce01ac1a784bb00ca016403186810409000e57580030015007e5778aeb110e003c56c8005003208dc02d84890006130c1398937033613042ec87d90715007626385bb032600c40268045032e09a414080b706c60d741ee85f30bba074c0b6401b806a2bac577800f15b2001400c8087046e0eb4276817902ee05ec459827310ce131c0008263087a09741b8801b001e05ec398803515de2b6400c80871166098c1d684ed02f205dc433843d07b617740888371000a09cc263825d04fe167c11b805b0912075400e868f03b614440fd836701f2030c17a401d82f62b6429783670a2207ec0f8401b832e023c03686d1037a1f6c0e3401995c2000c3408aeb00171cc40fe400595d624dc0018ad915de00d400783ad09da0014043823702a213fc00c888706620e0c459800b08321682005c01b1166054411b89370f5a1f3c260808107ae1fd449b87ad083209bc0c9805d033e002c17d401b95ca11841358209000e004c01b401995de001456c8237001e0eb400184ed15d6203c21c805d0aa9004e01e82fd0c01001e04780ff069d001601a8aeb00062bbc00783ad0e622b843408aa7000e0012005c9b107a1001e49b87ad110e234c04c8ad909da19143f1852d087228bc0e7871700ba04cc3888063034627f408183bd0f6500160018aef15d60014047802515ca1f3c570868108be049c1c54005800a003c01a800315d62b84340893715de0eb427687e3087217b4160845f00ba001c1b6812708a610fc1c585b307061bba003c3ad07de001c570868100de079c18d400795ca11843e4400595c21a0401a8003001e2bac57783ad0fc61154222812708be053c1c58ae48007191456c8aef001e000c01d8035001e121457783ad0006054427f86ff05b22b6411b84ed15d624dc0028887066207d4144838f000e003c5778ad90006021c002833111662bac44387310f9e24dc1c18485075a0ee420a815109fe1bfc56c8a0f07ee020c0ac400795ca20f42d0844b0a2a2b9423083830fc6114c1fb80c50dde032407e400595de2b640018087006a003c1d684ed010a) (ReplayFast.packedGroup 5 0x117c3b785db15b2195c63e8cef01da005c7098e2915ca062c12580f306c2082c21b8171111a106c57086870f723a6c39883231e02128477681010172211c05d856f0aea15e4738852104a21f5c790815b0352055c16986351dea1aa473c8e6507520dd2007c7470b81002600180c115d6000c56c8009001e016c0088201012a08dc05f80f912261fac3f681ef15b50046007800315d62b6c3988ad90012040c57086810a5a191409c894700b6018c04c886d15c21cc432287e30a6a1ee448e868110da13bc0968747051e11cc54988d8801f2bac0018adb0c8a003c077876e801f2bac56d86450fc614d43988ad9000621b449b83f70012040c0078011012a08dc0a884ff06ce015400588b5040605f4347821b00021514303875e8023000c5758ad900121f8c4368adb02a62b940c58e0b03ca176c22f8e9b006a216c1918f0118fa092c32b8c6b01e60d8467780ed09361cc470f88251e5212847768ae11aa610dc3438d5d02e21eec69e810101720d5444f881d1c2638a442380bb0ade15d42bc81610352055c24e8f210fae09447388520801721b43dc891d0c8a1cc449b800a801f21b412d8aee8013000c0048aeb10da0b34577897505ae11fc3b7400d8fda1fac341872e80132b6c3228aeb00061f8c00480ef03c9002e340886d025a13bc3a386d30daa23b2004c003006a2bac4368ad90fc624dc1fb8adb0c8a14d439884ed074e12a43dc8ae5113a247445588ad04d6002449b8681094e14fa004cae10142013c0828367062605cc3d1875e800b2bbc346826c80072b6c002822d00050016001868d15d60014136800d0225001e0098ae4800b00d40028ae504d60df456c80030d1a2bac4418731000e0e8c2428015005e054400482a104f60aa4016806d04b20d14055400995d600540a880030d1a1cc40178007090a00145728ad9107a00d423083a304d60df4441800f0016169c1ed8011006a2b941358aeb00061a341d184611106169c1b8837d0e62115c004802d01d5004600c8011010e0c3c145806b09ad006635c80ea802b000c3988ae106fe2b6401a800515ca09ac57580030d1a001c1d1846111062b841ad83e308260dc413f837d0e62005412c8645011e14bc1a780590e5500560038ae100172b6401a800515ca09ac57580030d1a0e8c230888306b60f8c209837104fe0f6c2ee8a9d107a0df439886450a5a044c00782070fc60044004830f001601740278061027609cc06d819f09d611fc4f080b4801714cc1a5804106d100260bb845704e6150a003cd7f000a2b94135800306fa1a3457587310c8a14b417c800f03ce00540a88007091e186c00483a516a2)) (q (ReplayFast.packedGroup 3 0x1d400682c110ca10e43af89370f5a1ee409580d912da18dc1fa88a5114e046c0cc400795b60024242800315d621b442d8ad900ea24dc3f183f70ede1e443dc845f0bb62b940f9885d107a003c11b83b909fe0b6420a87af000e21b43f187b9126e0dd444c889b02360a3422c8a2b0015001e02180070f5e2b9423086450e6200041528261014a1d7c3b080a90c0e13ac4f080d4800f168445981930862048c1e68006801f2bac00187e308be1dbc2ed8ae110da12a40088607022a24dc007868110da1cc429e85450dd617c410a879704f10046004800300ea2bac3af87a31c3e24dc01a886d10b61e447058c6b0fc6) (q (ReplayFast.packedGroup 2 0xc575815315ca20f443687b9123a001c3b78711126e1f8c00682370f5a28bc002873100ea002c2a6886508b2000434486070abe1a14146851d024213fc10183f10a8a2a8424340018ede1c4443687b90f5a2b6411b80050ebe034c00088970b420c4c45a400d80122bac001800715c22b6c005caa710da) (ReplayFast.packedGroup 0 0x56f8ad715ba2b8c00080c10005000656d800915b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800008080000000400010000000000000a0046000000410100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800008080000000400010000000000000a0046000000410100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800008080000000400010000000000000a0046000000410100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 58, 85, 86, 90, 101, 103, 156, 174, 207, 215, 235, 250] 0x4000800008080000000400010000000000000a0046000000410100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)

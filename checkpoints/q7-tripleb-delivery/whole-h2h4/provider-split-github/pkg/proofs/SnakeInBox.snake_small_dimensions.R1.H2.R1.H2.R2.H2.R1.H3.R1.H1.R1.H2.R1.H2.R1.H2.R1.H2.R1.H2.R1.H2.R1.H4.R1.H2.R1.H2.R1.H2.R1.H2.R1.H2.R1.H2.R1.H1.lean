import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2dc53897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10a163) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc5789f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61d439853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622b45288d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c470881)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f821) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023c440871)) (.fork (leaf 0x1ce324638c3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722dc5a839) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822c4568a9) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e26c4781f) (leaf 0x132834))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1a632c61883) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1622bc5382f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2402803004003004)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea2f45a895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d232462889) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1d22a452889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c69893)) (.fork (leaf 0x104177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x131832))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2023045c8b1) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10915f) (leaf 0x5a034)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce35c678c7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722d454839) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2d459893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca354628c3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2bc5382f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722644b889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12222408809)) (.fork (leaf 0x1822fc5b89f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x19e3346588b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722a453889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023c4748b1)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc39853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2b45288d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7)) (.fork (leaf 0x1762cc5583b) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de39c53867)) (.fork (leaf 0x14e29451883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1da3345688d)) (.fork (leaf 0x1ae33c638c3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762b45588b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1f22e45b899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c456891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c27847)) (.fork (leaf 0x1aa324628c3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11620c05803)) (.fork (leaf 0x17a2d45683d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be36c6989b)) (.fork (leaf 0x15e27c4788b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc54831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19631461883) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x73066)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043c861) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b232463889) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0x11b806))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13625449883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227c4c821) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2bc4782f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722dc4b837) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1da394668c5)) (.fork (leaf 0x1d636c668cb) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15229c52889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2444688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439833) (leaf 0xba56d236))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ce38c53867)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce33c648c7) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822e45b899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1622b454831) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xda19426845)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1622bc4782f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822f45a8ad) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d234464889) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43282d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d22c454889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10a177) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822c4578a9) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x10d19b) (leaf 0x105603262))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1622b41882d)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6789f)) (.fork (leaf 0x10e195) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x6b056)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x2022043f879) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be35c4f897)) (.fork (leaf 0x19231c62889) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1722d44c839) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2d459833) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x1822844f899) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca334648c5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c234466891)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e29c4782f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644a889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15222414809)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1b6334658c3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1622a452889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2444788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635c698c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121812))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822c4578ad) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xde19c17827)) (.fork (leaf 0x2023045e8b9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2944682d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x4e01c)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e62ec598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce35c638c3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822e45a899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1aa334628c3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225c4a889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x14620c11803)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d452825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1b633c668cb) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346284d)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762bc568ab) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b859) (leaf 0x122894))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e22c457891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea39471865)) (.fork (leaf 0x1be2844f89b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf61cc1d833)) (.fork (leaf 0x19631c61883) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2102202402803004)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x12622c41803) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a232462889) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62ec5588b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023f478881)) (.fork (leaf 0x1f62f45d83b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca33462845) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639471863)) (.fork (leaf 0x1b22844c889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1be35c678c7)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc29833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a626c49883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023c460881)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x2023e440879)) (.fork (leaf 0x1ae33c648c7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ea1b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3b472865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20230440841)) (.fork (leaf 0x1c634c61883) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e2c45782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4b893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x640a813024043084)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1de39c578a7)) (.fork (leaf 0x1b234464889) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xe21b43284d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722c454889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69853)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1622bc56831) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e63ac71863)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x7e0ec1782b)) (.fork (leaf 0x202304588a1) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ae33c63847) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1762bc5588b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1f22e45a899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xba16c2a853)) (.fork (leaf 0x1aa334648c5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de2bc5388f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1322240c809)) (.fork (leaf 0x1822fc5789f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2e45b897) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19e3346584b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc568a9) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x15a29416825)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da2b45288d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x87)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x134838))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce33c638c3) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc35867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x123896))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622b448831) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca324628c3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32855) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2ac5382f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12620c09803)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2b452825) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x19e334658c3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346288d)) (.fork (leaf 0xda1942682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b869) (leaf 0x122814))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822c457891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d239471865)) (.fork (leaf 0x14227c4d88f) (leaf 0x106605262))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a631461883) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3945686d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2644b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x79072)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220438861) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722d452895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d232463889) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d62ec558a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16625449883) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1822844f891) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd219c32863)) (.fork (leaf 0x1aa33462845) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x130830))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x15623c45883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2dc59897) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1b63346588b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1622a453889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14227c1081f)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da2c45688d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x85)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c698c7)) (.fork (leaf 0x104a07) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de39c638a7)) (.fork (leaf 0x10e1a1) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce35c648c7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c456891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xea1942a845)) (.fork (leaf 0x19a324628c3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1de2c45782f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d236464889) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1d22e454889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c177) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63d479873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1131e3)) (.fork (leaf 0x11419b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1622bc1882f)) (.fork (leaf 0x18e31461883) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x72064)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c69897)) (.fork (leaf 0x2022043e879) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2e45a895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1a232463889) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d62bc5588b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2f45d83b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844f899) (leaf 0x133836))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234466891)) (.fork (leaf 0x102175) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722644a889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x19222424809)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13623445883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d6334658c3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722a452889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x129822))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc56891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xee19c1b827)) (.fork (leaf 0x2023045e8a1) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10615f) (leaf 0x4f01e)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3785f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2d459895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ae31c61847) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca334628c3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422644b889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x18620c21803)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d633c668cb) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x1be27c4d897) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c631c61883) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345686d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ea2e45a895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b232462889) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13625c49883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023e478881)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2cc51833) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c718a7)) (.fork (leaf 0x14227c48821) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae324638c3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x114a27)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c678c7)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112612183fb0f86215a222cb5707460eac03083c704810976132825c836b237c0da88e4887f04541da443d8d421a9c1ef44398492177431385d4886f2d543e688de83b7076c5ce81d4886b239c60088e488671cac1fd442f8eca10ae3b38b668843214c5ff885687f7218c42e824287eb12dc0c6814303a10fc64048a6f109d0fbe15c8b5a87db1424431883487d7120c22a43df91de0f7a1f2c93712622d9a1f1c32906260f8616182c5043d0f7e479824284bb097410f43dd8d122f8c34143c18906121438843b381aa035c12043af90f621fc11b42bb85760adc10f43a1969a0ccc1cfc06d01550e6e2418b5885ff097c17f4399969a0ccc03980aa872f0b0415f821e872b3fac7fd42b1856238b21c9c2b11c550e461588e28871f0ac4713438d8562389213bc2771a8d0e2e13b8d44871309dc6a1438784ee35021c1c2771a7d0a3e1478d3887030a3c69b437f851e34d21b1c28f1a650d661478d3085270a4c68d4357852634621a8c2931a2d0d161498d14864b0a4c68942a38546330218fc2a3197d0c3e1518cbc86130a8c65d42918522328a14bc29719250c1e14b8c9085330a64642428d8532320a13fcc7504fe0a34633430584fe318a181cb470aa5045e5a48116810f2d2404343018fa2273217fc32306250be63448bcf0d0d0b7e2fb868685a31a2c2f18658859f2d5c3da89df1359013e027804b0f02169a02cc059043d0b260658b4e856338840008e22855b34742f58d1e85531c6438d871d0e3e090c43a887716cd0a7610386010e190a560368066829f053c32d42939a1e0924688428f9a5a180c69742899a3a2e2c68f427b9a92188c6a542779a76093469e400b998a002c14f82a319ee09dc6598cc119a2002c67c8cd719c109de6748ce719522e14655400b85520ab41518cc3053e32d414e8ca7052e326414a827b05120a3c149827700163fe47fb8c288017002c61b427784ee3112149c293189d0a3e1478c5c85130a24636427b84f631f214ac29519150ab66628cd48553335c672427f84fe31441228c5284ff09fc62a42a3996e092c65c429f85220a746524291853e0a8c148828d04fe31dc63c8c7118ca319c6308c5501de314a151c299190d0a7e14b8c94853b0a7414c829519110a7614b8c96853331fc0018c80852f32341238c8e852b09ec1488c7a84f70a2413d8c6a85130a3c1448c5a851f0a4c1478c4c85270a4c14a8ff71fea309a14ac00b18690a4e13b8c42852309ec1468c6884f70a2413d8c5885130a3c1448c4a851f0a3c1488ff51fe63092148c00b18650a3e13b8c40851b09ec13f8c5684f70a2413d8c4885130a241468ff31fe2308a146c00b18610a2613b8c3e84ff09ec623827f05123fbc7f68c1e8513002c616427f84ee30ea13dc27b04fe3fc47f78c2084ff002c617427b987a09de5a48c3880172d14615400980122f1c005427580122f14005426380122f0c005425180122f04005424f80122ee4005400780122e8c0054005800a2ddc003424d800a2dd4003424b800a2dcc0034003800a2dc4003400180022dbc001424980022db4001424780022dac001424580022da4001424396962d1c5b1424196922d145b04237968e2d2c5af421f968a2d245ae421d80162d0c004421b80162cfc004421980162cf4004421780162ce400442139652002a108cb270015082e57e800a83f32a2c00541f19506002a0f7c96b001507964b4800a839f259400541cd8fce001a0e4c7e5000d071e3f18006838b1f8400341c18fbe001a0dfc7dd000d06e63ed8006836b1f6400341b38fae001a0d8c7d5000d06a63d18002834f1e7c00141a58f36000a0d1c7970005067e3c7800a833b185c003419b8c2a001a0ccc613000d065e3088006832b183400341938c16001a0c3c609000d05fe303800682fb1814003417b8ba6000a0bcc5d1000505de2e7800282e7173400141718b96000a0b6c57d000d05ae2bd800682d315e400341618aee001a0adc575000d05662b9800682af15c400341558ade001a0a9c56d000d05362a08002829714fc00141498a7a000a0a3c53b000504be29c8002824b14d400341218a66001a08fc531000d04762978006823714b400341138a56001a087c529000d041e2938006820b149400341018a46001a07ec4ff000503de27e800281eb13ec00140f389f2000a078c4f7000503be27a800281a7001c2798004818b001c2788004817b001c2778004816b001c27680048153001c2758004814b001c27480048143000c2738000813b000c27180008137000c27080008133000c26f8000812f000c26e8000812b1334004409389960022048c49d0011022624d8008810310e4004407f86b2002203dc357001101e6127800480ef09240024075848e0012037c21f000101ae10e800080cb08640004063842e0002030c1210009017e08f800480bb0474002405b8236001202cc0f50001015e079800080ab03c40004053813a0012023c09b0009011604c8004807f025c002403d8126001201dc091000900ce032800080530164002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8860008220849f093c4b643a387462d5a36ec24901f10d6e127835a8c33093430c46db848e019a059c0b3169902ae0558b4c815b02b45a640b181622d32015c24500550eae1d58b56874f0e9c5ab43a5874a2d5a1d4c3a916ad0ede1db8b58877f0efc5ac43bd877a2d621ddc3bb16b110ee128843a8bab09242ea4215800e085236cc9ad16ad1b5e4d78b568dab26c45ab46d384ea2cb2367c8e516a91b3646f8b548013002459b46cb8dca2d422d7c9a716ad03260648b4e88af115c5ad45ad8b5a2d3a21ac43516a9151612385448b4f169c5a745ab8b5e2d3a2d4c5a9169d134e2d58b4e87a7002426943cd879a0f4c5b246c98c42293c32b46bf84921afc2fd85d486a3301441a430f96ae29642b8853c85330d441878d051a0e33f467d8cd7169a03746738ced19b6331414c430f861e335c66d8cc505311b1e0fe81dc8d833b8c2958ee48d7b09a4137821e8d7735ec3498d7c86d30da410f40cd819a2d3a16fc68b05bd1ace5388a39180e28c2305c60b18e512ae2558fbe8d5312ac7de430f861e33ca2f9c5f3193d177e2ef8cac8d3f2d442a7869d96a21c7437442ab9d220aac749469b9b961c846e6469996a21c6c2f186ec82fb2d4438d86ed02fa1c4a34bcee311ea3b9234aca5910711a3670382071c091a266ec8dcb173e3732340ce9110ca3a4a33dc0ab169919ce08a83bc8cdb29242e3466b90ae10841dd87d316a9174e1fd85d3048519a625c81dc8a9b15345a683270155197618b8bab0621192e47888ed16cd0fae1f58b5a8aa31544324cb4d01662dec0574643885a04ac1ff463d8ffa18ce28388308c5f189c3168236840f081c3c48b4e8c2f078c0e9461583c6074c309c18f031a087a308c5690b4d183e300867e8c1b2d5c1b2840907450ee61dc8b588a030914280429f8c6e18c411b42938fde291c41c429196a21bb45ef86e8851f17e438d870e8513221c441823684ef291c4be857880170a243068277051e0a5c6958293001633141488ccd19ae337a005ccd7053e338467a800b1a19183613d8d548513359c6b2860d0512355a306c2971a4e0e041c5835784f6354a14bc3570c1a0c3c67a8297053e338a306cd0b061e33c46738ce91a1233f45c38cfa861f0a5c66b8cde853309fc664429784fe0a44667427f861e183430782970532182c13f460f8be63282306c5df195d182e637852118e1182670980071c29181e72680051c9d181672d87f31cb9133e2678b4f1e360d2478e44cf9e36133c78e45fd9f2229447c944ab89563eec2b88fb889572d5c255431f9fb609d47ee42a39fc600247f2429f8522334c15185df053e32ca148c31f0bfa17cc14845fd8bbe32c22f9cc9b193a01cc5a645ef96aa38fc3e98e408bdb17a437245df9952112c65545db8bee1a122eccb57037206c44d345d38f6620e22e8c833107214240d8824288db11b422f45cf8e3a1c6c1fd45c98002096c2e445cd909e216428a85bb048621a45b345bb90ce16ea2e5ca63148628da2e4c22b0441171e51c8c09146517163758b508b7b17a437545bb90da090a2d8ca49146d168e3f78a47146d16865a7855d0b5205ac388459f9ee20f447b9459d8d0615fc09282428b372d5c4d68bfb135d16665a7815902da16a22cbc57d0e5a12022c9c6e316a115fe33f817f0d0515f6397873307f515ee3c085fb0cfd15e65198beb147511b6236857116ad116e22d8b5a8aef2d3c2c585758ef6169a2b9c97912f608da2b8cadd16a115be1d98037015915b6201840d16c915ae3e888e88ab7200440382368aaf2d5c1b083a50aa70f1c1e482408a930df41bd821e8a8710142078b648a83133c5a74155969e16ac0aa85a68a7f074c0ee8ba10eb114f64d48b568a773dc44f18f728a73040c23745378402110e09381da8883110c22081d08a6b0efc5c683b88a6725144a98b668a631aa43538b668a5f1fd411b452d8e4e1c8c5b3452b920a23fc12145298f9a2d62016c02d1699149e4718b548a4b261c4c282368a4736046cb44ff8aba1c4227ecbcd0b61033e0678b4e89f71f4453c845289970d7c26544f991d22f5c47341a596aa1f240d288e689ef2d543d381a50486158446f44f5890220ca068cb4f04020342279c5df0ba913c60a9815b0b5913be7d182511f4913b60a9815b0b6513ae5cc81d289d307ec24544e786ca117a272cf711ee627bc4f882428413082406844e381a22d3a270cb5512a210d226fc31517660c4226ec621146d136e75a8ec889b33ca41278f2a89af29dc51e44d19f8a1342065cb4f0402032a22ecbb508b913561b284568937126c7e744d189363f32267c95f16a913363fc8830899711ac22f4171835205c2262c4c50b59131e0e281c9105d13165e585ae832306442638b50846b08d426244c78e361c52262c7bd16ad065632a81950ca512ce3e188e689332bd424c42eb85d62e9c17644b18d1a1a445b344af9ee20f2c7b944ab9f7211cc7dd44a190b22f3c42b449f9062300c417449d92022d9a24dcfc904c63f2a24cc6010e1512463e48236891f2d544a688e6891706140e844898c4228f2242c67f17ce1a02240c85f10c22d9a23ec16d048511de3298be70ca105c60b8823688eb1f24427446f874e2e9c1d4445390a2300c4274451949e188453b844f8fde28d2226cb210ff228d2225c56b16a9021e5aa856b010d) (ReplayFast.packedGroup 6 0xc9c18b48a98a7a065c36a48a583a22e440eb489d8a1220cc44dc1250ca914162828500913317d438d8712912f06740c98712912b178c38d8122911f0fac5ac488b948e22263dc811d9062047441c485196ae291c4b78850910b06d4388871b0485190e2058642910715942a2441f883e0ffa43ec1e103ea076a43ac5f5032121b612181c9037e16ba0b0c6cb02c21712428cb570fca205a423c75f0c4a1d62422c11f0ca1210e2fc8712908306142b8482d948228ea415c75f104718743ac40eb81da03ac5b2482194d61a44341481f909e214c0d9859c8c4b18a43128236903b141c280481b96b60de61bc898916b1206608886dc8f8b090c1fd87c510b1205e5ab86d50dae1ed42f38242838b1b5c0e2853c902b173c1fd88138bce1b9a181c7e3060520464b98975046d203e3d7872690131d7c3158758900f157438e87e98e2a2f9438847e788d62d6a3f2c9df13c2090a3f1c07316990da63158a4914790d9e1b383688fc308a411047df805e04a401544cb89962d6a3eec18b0312087a3edc22d04411f661bb8375043d1f5e23584608ae307ec0f1812703b914d629a8b5888e715c42398b568cdb18ac33647d58062050401547cf8b0615123e5c27104e6087a3e0c7c90e4d1ef65a680b3170202b23d9cb4d01c61e9603880ae8e833d347b143919e7a3c441c844ef89de3b6239fcebd1db11cde75e8ed28e673a5c756472d86123a02376ce6d1d0118267368e868c0b182430246eb9ba23792346cdd11bd5182e1c18dba8c0f369c6dd45fd9b4e37021a9c3531b2d09ee13d8d728be7356c6b945ef84f635b22efcd5b1ad9176e2b787411df915be2aa873f1dd5155627787371da913be27787331d7d13be1c6872d1d5d0e361bf868d1d310dfe18486071d050c26277830906fe0e3471b44ef8bde39ba184c49306121bb46fe449389261bac6f34493872a182c6e94395870617f46de4383870617cc6d4438386a6177c6cc435980021f2c42c88190f490d4e1a683831b050d3613d83591add0a561238013072e0a5213dc32504f6357200dc01d003615bc5a6430589ee0d3213ac76704ea24fc52e8ad91659083e5918554811f083c047408d86a60232045c493011509fe13f8ced060a176c681432584fe0c941ca8cee895713bc255474f89de1d3a3a1c7430e9d1ea67b68f808f4f3dbc7bf47a39eda3dfa3d0cf451eb51e7e7a28f588f3b3c1c26c479b9dc23bda3cccedf1ded1e5e7708ef48f2b3b7c77a47939d6a3b2a3c8ce8d1d451e3e7478ea28f1b3a3c752478b871e39e2158cdf105611e266f982b08f0b37246ee477d9b8e37723b9cdc91bbd1dbe6cf8db28017002c6c7476d8016363213fc76d04fe332a3b6ccc719b90a8e7e982a287173f4415143819fa63f5a1abcfd11fad0a5e14b8d76860f0a5c6ba400b852e002c6bc4299860e357a14bc76d06ae0e2c1c08299052e34a23b6c3071ac51d561838d6085473f54151449b9f8e126a255cfb709551d3e7da84aa8d533ec435444ef9f1e13ba3a1cf8d09dd15ae7c5856a8a833e242b544d99e3215021c9cf170725133e78a84d9099e3c8a26cc4d91e611d06773873f9da21cde75d87339d561cb674a868d9cfe181e2f78e6a871f38f41c743899c760e221c3ce39070d181671a837e8bdf0e3430286071c6617bc72146078c0e3942302c6051cbd0ac670182b086c738041b143459bfe0d12304cdfb06110e36376838d0c1237e43468e088c13182470b46ed9bc61bae6e7860b9b7217f66d285f39b2a177e6bf83839ad60d6613d8d58864b3404182427b8bb609ec1c183591a4233fc192427b84f635322edcceb072b331c66c428d98c20a3218fcc5f05190a8e1ca82a3063e3f82151c2a31fd10e561ca85db063e3f7a2edc2a31fcd13be2778fa10bfa3e62277c4ef1f5515ae2b58f9f0bfa3e5a2b5c4ef1f5115062a084cf1e4d150626c8f3487270e4c2678f248727136479943918722133c790439189b23cba1c7c38f072217bc72543918c0e39621c7c6051ccd0e261c4838f0bde39221c7c6071cad0e263028e64870f0e1c1c485ef1c8d0e263038e54870f1814731437f86fe0e1c2f78e44870f181c729437f8c0a3982158c2b106fe1a34708437f8c12387a1b1c39306c61a3470743638c1238721a2c391068a1a3470643458c12386a184c38f06121a3470543098c123862183c30707120a64692837e860f09ec6a84305860a0e1c1b183451a450c1613d8d4e851b0c242ef85f3060e0a34182860a89ef256c5aa41a3834613da243c483090e15ac5ac45398266185a279c68b0bb5113e527844e869313cc1a4854089e7243c18b4067848e020c03344e796b611ac27344c7849213ca22fcb57079214e207cc249026e044407c4191830a064214ec1fd05390d460e281c906a2131a0b3c1d31726075a091cb510dda2f443754103849a0f2408581670206048a22ccb5b08be2e7422c44f189e22d3a0dac1b516a911be2378b5688ab11545ad472b88be2d6a1dac3b516b11ba63748b508dcf1b9c5a847298dda2d42393c0010f491c961288a8c8e4726ac5ab4709939e2d62383c9d716b11c164e88b588e07098c58146fb800a1fa237cc9cd16b11bbe4ea8b58899309d426440af815e2d322c0c24b0b011b964738b548dc723845aa46e191d22d5208bc603022d02162258b490109))) (q (q (ReplayFast.packedGroup 6 0x2b2e183800a959305bc6ab4ac79e6e206c79c42ad855a2d42562ca771f35262e4c58b4c95873f641514ac185320a5a55fc5850ac615124a1c621128500ee01e803b015d2af60988a90837f141c31e81bf10652aee0998ab9884e0ffa55bc5890a32207255ac42707692ace0f4831f0d952ac60988a86808306cc0e386e4805b0104016802a93ff28044ff82428d3b05fc32b415396a21c7434e81530e212abe09e813f14652ab611b829f1557162428c8500955333f406e8cfa954f01244aa8b4e954b2d5c3da8839039216ba551cb510a8e1a7235fc2370bc20a7c5a882370ae61afa550c32706352a7e5ab85e70f5e14f2078c12f01e208da54ecb4f153716142c482369533071c0d986e2952f1a3c364c6210d912a5611b85250bfe10e23ddc9350f752a4e053809f05cd2a460258a86951f2bec3954a8d838e06cc3704a8b94ee213a16ec2dd05c602ba544c2370c5e177408d4a87805e00aa08fc107023e16a2467c0f101de169a082c5ad020a169a0dcc1b9119d205e5ab8243102e1ed40e48838919715744654a85853e207a0afc42907fd05760af815d0779204e5a8871b10252a0e5a8871b0bce1712540ca4f091111de52c85e908ed29fe1168a5e94f729dc28f884e94d720cc0df883094d3188450b4a5f847a088252eca4716ad11862318460948b16dc2da8b66945f078c09981d492af0fec4ab824285f31a2c2fa82f8944f0fec12187b5107125de4bb8838944b120c2304a178d16178c1688bc90cb523562008b6482d707ec46a415782ae05ac2d44a138d16090a0acc6cd110a1b840ac8242941f15a43664a0d9ef63df42578f5d1ecd282e0ad81530b5128267b38f769407105c4f349ed96a21c742a789e493d32d443b287190245279e23884c893cb2d443738bdd0dd113fe1fd85cf09fd09fe66b827e93af142c055431f8bd22d42146c31f0a160a324eace711d09274e7b88a011ee500a60578029015505be6bd816f1af9274648683aa939f218c47049cd921a2d62377c5f70dde066c34349cb96b20ee45d483bc9137142444d88dc8d4b178c3528658939323cc2af86ce93833d447b349bf928a195a4a1c1e903c6250a4bec60f0c0225f24decda31b5526ee2fa868703321c524dbc5f50e26066434349b590c623724d8c0d7169d26be10081d48baf18bc2eb41878e22061c38549ad83ee081448647bb8f7604724d5c1e903c6293c168418384da099c10f41818302060c10f49a983ee07524d3c85317fa21524cbc51510a526562ee82369327078c09381d492d72d4438d896a93232d647af84af0f463da47bd890e931f38bc11a8e308fcf1f9c5aa498d8aa60eea4c5cf0b066e3c32486c3c51219262637081590d99260e3dc89b29303079c0f08b648baf175c2ea497f8c0229c4307897d820e1a1a4b2c71912c925de5e4883692e3147c5a748438e36210a2dec7b90525084e0f485bd16a1067e0cf821316cd25b603980aa92d72d440f485e30b8903a667e8cfb01c603a41204197832e17124b3c967169d25a62b985a291d7090c1ef87c311d5259e10080c88fc71f8c473832692cb1c7c5b3495f9db63bc2034c0690db5237e7788f028b3b02d4052810f0b391f8e3f18b5512be2ff446f495f8fc6218c45f48e38402235609e81d08fbf01343ef423f847e0882089c113020216a2469c3290626098412d8612911f2514471421184222d9a3f1c7e311ce0c9a442cb550f861b840e388588fcf257c1ef86ce8fc71f8c27b88ac8fc7221422b8b5108e62d545ad87e7111e158452788ad064e11ac5ab85e90fc6090c4b18a110389221644284f71159221653b8b5b16aa2d4448481850fce23544428af515f62b945798b5908da132c5ab8a47120e258c38e87150bf617a446986e704261d942a38481046e1474429408181022d924b1c3fb048625863e1885892bf2d545eb85611171256e193831292af1ed441a48d382c2234c12147e78fce2d4208dc653023619624a9ca43149a2d9a4a5c62f14651b26364894597ba19524a1c509149e1a3c32a49319ed23dea46fc86311bd24763e88a6f10b1246e17b8240921f1d0c2a0849b0d520d5c268838a921b0f0c5b2490b821e04842d4453783c614da484c18511322f5c43a48d396ae234c5aa49078f921ebc4bc872692031c7412148fd8902298c39248e984da099c30948e7862e2eb418947e78fce239c4318b5511d22ff446f48e990c622fa30dc61b0c3e08da473c8e7175a22b2473c313064d23966d58dbe91c7194432b81e90c46076a470c8bf17fa237a46ec50911b9237e28b8a7710a9237652788d790662fdc41a48bf8a2e29dc42947e796aa22b419384f706262eb43f38bad09ee2d545ad8185117e2f5c44c88d4917f2d6c0c7818d0f96061427b8b55110a2bd457d8b5909962d5c52388be8fcf115c447856108e61f9c5ab88d70bce1f8a46bcb5507f6090c3e184a091ab15841fd82430f861282469c7c30f6a16bc467c1cd0dc922f628f84fa8fc715a438d8b4f0b8a1b9c0f487e3117a075a447cb5508aa2bec36688850fa2223a23ecb55169e15a436781b508fa16b2466c4650e55221644288cb8e3a1c42461c3fb04861ed414948c18a9e231245fca770c4228d245ec0bf015d22ee38e85610e2122d65a78959116922e65aa83df04861f0c37048b5969e15a428f85a6915b) (ReplayFast.packedGroup 6 0x115c40d8bbf16b2180418045298a1602c2243c51d103d0de62fd814b8bc21752067cb5b0972116a012cb5b169a033c25c8b510162142c5aa8879150a1b8436787d30ad22d3c012824501ee03cc57e80af03d207840f38b1916ae2e640c78613036e1b2c11080cd09c61164343809316fe24345d0402596aa21e454286cf029615a437080250d6a1abc22b845b046e2efc294402596aa21e451284870a162d5443c8a25150a0de40128613000208dc5b78ab30dc21a7422c829f015e142c5bc81e903c2079c0db8687019a2e4404989cc97631a3c3424bad96122eae56c86d293a32d5c26489d097532d5c5018b65121a104c1d5497f8f8e25fc1214ba795ea2ec45ac4ba187e22d625ccc4570db61b2a5b7cafd015e07a43178b1895672d5c56d857317522acc057469d831e1f643e88b58804b142c0188025005e138c49a8a4f040e18845358a9704861c6c2f1869d0e252a165aa8af517ae2d645d88b5715b61ee45da4a2596aa091c0a5812f11061b3c5d680af15f6009422d81b709c51a1e1d283ab0bd62944329448f830a2892243cb5508ae116c5df8afb16b21b843e68435972208da1bcc185090e116a067c93514ee2d5443c892f16b6130c5d0818f031a1ad45a88bab019e2d5443c892f16b6130c5d084350ad2138437286cf16b22bec54784cb06f20dbc5ab87c9173110d61228b5b16a21ad40c284c316aa21e45a78ba7086a09145aa8bd70dc222143e48237091e0094058448f81a2138c10385fb053e26dc3438b6f0cfd10d624786cf086a1f2457d8b5909961afc5ab40cf843e00045d68bd70ad21b845a787d3174e1f445ac87d904420c3406680cf16fa081c2908a848d970dac1b6821e81cf2d4407386ca97732d443b485e901ce2aca2c9cb570b262c643168572976b2d54367843515f62d645ad845917620de45d9c59316ad2ec657d845906be2d6a5d6cb550d9e10d454787d916b12eae2a58b4297532d5c56d88b70b252e9e4748ba386860c6a5d0cb5b16aa115c22d8afb177e1b843e88b58973318bc2d84b91813a02643578a9496fb2d3c0668b7d019d2e362b9857897171e743cf412982522a1a5c3c53b16b12e165a780cd16fe138a5c1ceed17032c3c77f84ce96f7013c10f49f793ee3dca5bbcb4f00a2032a509c68f14251b0e36286c3046d2dd60cd824296e73b8c17e8ee491bf3b6c46f839289cb12bc2728b5896e306541fd4b6f820e090a159ce9117623a4a157c2af05662d925b6c89316a914be3fd852e96d7255428f885296d3163c2c6852492c325344b04b63969e25542d343f18fa20fc25b0c71117c21c3a086cb59079204344e5430194de0c025afc12d0262087a57ecafd16992d7614f8a308b2717a4524853c81cf2fbc2c940e1921a0384073855296a736dc34d8dbf1ba90c965a68cd706492d2e34585f50d0d2d265a8871b13c92d1e082818708f92d164468891046d2d0e44885670a892d0615f822904a6297a1e6c0d901b60f341d948d5880e2352344cddb0d1236dc6df44c5898a2d3a59fc02b043d2cf61eb8b6494af2c1c7aa47618ec2295c36949e396b210a41da43bd96b210a41de43d987b2278c5ac4b3b8b1e163411b4a8d951a128240cc44b0d9904e609c88189673253436642e985de2e041744b378eee1c2a039c07316992cd64ff800304812cce3e687269663253427d480f8fea203a597c16113fd2a0653887f915012cb65238816965724ec49a82e696531fd43934b278c3a19624d8c58b13622d32592c2c9007a0322591c6811d352c7641c811d038e090a441c5851105011605580450159107e200841e89a72d3c2698bd30b552c6e06c80db16c901e603c8240963317a4524865289ab2d6c23584d4864b09fc1928aa919cd2b1e2c38629158b146c40e499196ae1ebc18745ef855a35a41468cd70bde1aec291498b958a2642487cac5121d1e764c5879c87232b1c4c58390899f262c2674755855a1d52302c98f0c090c26156898f051a0c247434387931e0e1a1c4c98f07111e2e4c7878a860f0ab41834299855a0a6213dc28d055a09ea14bc2ad052d0dfe156898f051a0dfa396c28d055a263c396460b855a0a343054395855a0a341ca4555851a263c1568554871b0a34156898f071a3ab258bc28d055a17ba249c2ad051a124a1a9c2ad051a0d4a1a6c2ad051a0d32192c2ad051a0c9213fc2ad051a09fa1c1c2ad051a0e0c6e0476f80161dba277c2ad131e0a342774743958a1d0a255cac509551d3e562874e8ad72b142b54541958a15023d0cac70f411e7e563879e8727262c1c944d993163c2426c4b0f958e3d02583cac71e852c1609b813b043d1cd60a18145043d1cc639a873104852c0e1fe8f8296032d44356871d05212bfe152835b16c92bf60588b79015d2bc628f8a79109d2bbe5388b5895db096c130821e95d715842934ae9825a185a573c32705d507660fd81d895c73dc44ff8f7295c307f40eb42a7851a0ab41a686bb0a450a9615282a716c92b7e40289c9929a24ba286c9c916a9140e28685030a012b761558e851cd239c2561c49b0d5213445614ad18e1a2fbc38547eb8fd61fc411b46b58d6a2d424a5ca4f12952b3e38e855d0e1d2b363f78a369597278c1ed8b58809f013c0154ac1948e28ea3b6c7b10a79137e27b894d09bd002e156876d159635a45648ac10015)) (q (ReplayFast.packedGroup 6 0x3314617860a872b331461783948aab30cc6178cc5160e155258bccc5162d124e6628c2f09250d4e6628c2f06a50d36662834c84ff331413f4523985e148a1c1cc2f198a0e0a3b7cc2f0edd002e617800b1b3e36d2277cc33185e331458384ee893730d424d44d1986a1342625cc331d6131266178d9c988f30bc6cd4c4598663aca27ec4fd0b59310e4ac851512c531061fd89a68b2f256428d884e8867165c219848097372d6c3958b9b08ad2bde57b8ba092031c6c4804c3f81fe1b7261ecaf50f090e364ac8a7a86ff30bc6198cc506fe1ccc159838c958730d43a78ac293ff0f6412589fe9877147c0aa881e8d07147c53b86828d1b1a341a24c398eee1ab4404436784ba0d9a61bc509048504260aa8c0081f7042407d86dc85670acc73e4c359f822a747e14c339d4e0af475446899b8a1a220cbc19d032d30c627b8858985f364435a8d92985b2d6c23582b908ad30ae5ad84b50572135260cc0990a3a30625decb5b177a1152614c4bd0a71201652b8f688fff1ffc402823689bb293c26e46b3963e18d4359460d96ae08cc3064c278c4228e2375c6eb0c0930965ab823308d60eaa611c1fd0266078c25b81dc86330c645d78316862b0d0c18a4c21998a2d3c6748aa90699307e25c895a98232d542938c110dc5307611b8b450e4d30662ad89a6982b0b1c1884325998a0c9242dc51f12b2216a609cb0f1d11303e235836509aa2e6c3954b29911a2ca2606c327062d1ff63fb87fd046d2ef65de845a8d731adc35c8236956f1fec55b4a399472302c51b4c0994e225bc51b40f98fb203e24c7cb4d01ae2fea2b7c3451baa37a2267c60113b10ab607f83a2808f0b9c02382ee851b2c1c26782ad131e0a342b78f00868b2c1c1a2438f960e0e3a302cb070c090d8e58383628f132c1c3c442b1960e0ac21bfcb0706fd1cb6583872c871b2c1c1c64c0596ae11ac1af83aa86cf0d9c20483fe954f14840268aa710a5300e024802a9803255440f4bff88d213220b5c4b702d52fee5a680350f792d7653b8b5c97ef108428b87c497eb2d3c02889668cff028404e851f0cfd2fc64bd814a97df1a5c76749bd9bb21a2434d89bc97630fec2e9850911ad0f661ec8acb048126ee28b8bb08e631cc45a849b793762f5c4db4487900a121a361c7750d8608dc2fd871491df2d543e188ef09f12dd628f877b0afd21be748886f1d252ad65658ab4916b046c5ba8658915f22d43c08b4e915722bc45585ae97d7201428e884e97d32d6437c8c150e112f2632d88b9979219622f5c5eb16a11d8e28688b88ebb1d743b18b66966b145c3478682956b0f6459a442796b22ad4213805b80b60efa030c0610755183e28c860e956b2ad45ac4be789c6112c3874be5827e13a25f1c20703ad23862f1871b0d1618622cec59d11c110fe5ac8431087d2f7656d8bb880972d3c1a1804b0056028c1644b079bee1da46fa4297960e0a5c5cb8d70852f0a5c6c44b979af635f45cb8d6897b729bc5ac4bd5896a2f4e15c895a979f2d5c2f487b9178f16bc60a853c82f316e42df8242829b05340bc8236978b1f2428d8236978715a4082407780ea01dc176439f969a0e7c10f4239847208825e0c7d3047a213a21fcb59090610fa548c7f912de29c45238a3c826b04d4548472396ae1c8c5fc86d69777160c2c38236976b2d9c38f8ad50dd12e865aa86cd181a1b8a494c9290fe60c4a5cfc4f706212e660f184eb89d60752144c7ad05121c9a33fc29f0cfd23e610381fb0e21122653b8488893b23e424e4b918d16179432c47d38fa62d523c2cb590c0229c437c460f8f02183a3b9c7850ee6372c6e68dc3173e36da5bfc6cb08d61162570c80d146522560c28ae0902b048408785aa8f4322545a8479f902a2d423cec79d0f41136626c87a0870f13643cf4345868a0e1a183c3071b112c1e14b8d8a8f432c1c3d045db960e3d5a1c8c4cf1dd23c021c7c391131e0a3415685da87130e244c7838f1cf52de61c48e76961f0e2473a44cf899e2c3a1c9cf050725053e285814e953b2bec5aa47698ed22d4252dcb3b03aa080454e486d96a22d5c2f48a5b02c219642e28125033221b2029c57300a52dc65a680d701611bbe3778b5892131ad4484488390f2152c4414a7f84ce0adc53f430186022d6255bc61f156d07a60f181e9063e19625b7c1e303d20c7c3294b4186c229fa469cb9d11a5241e3fb8906908312e442047cf8d72152c3e747d584ca1f52339cb59090619ca14ac00d05290dc61348370967b02845c84129809204a2501c37516811e96448888286e73dc47b9859f167904e61b981388ab31ac42a385590a890cc61988a028e931ad4311874903a117ce3aa85f285a7081c3bb81da85971e945a64025804a12e45ad4025804a2d5416982cb14492ace10381fd15a12a16406880b046d289627b894d062d1afe35f8b50939b105c2098b6489f313e45aa437186e2297a34ecf0307250bce28f867e85b3206c22b42d78276033e026802a804b009440182cb05a600943f98b5b09720c4a029c237053e17ec357814a807f2d3401880b0804b0b5c16982d905fa0bcc023803f00a60b2c1258025019e1a744e68053008e0b4c57e49cd8c422d3405781e90162142c4e688d316b510565ab841507860eaa4e6ca4f16e2235a34ecb9d16b5033e16582d916aa2d6c06784b915f6) (ReplayFast.packedGroup 6 0x17bc30343818aba1c52151c381054522fe3fc8b1f1469049645f85170249340e3678bfd0a4d25fe58f858b12fd2df62258b7c9a03184c6504cfb84e233ea67fc7750d5a0a1a67ec04907c533ee309861699f3158c2d348bd92b222f2578c7d112b22bc2346c69b0d1933de1fd87c50a2a108267aceed072504265a7877b12aa042244ccb791d11062e777839280cf062c033467b83da2ffa143c5f50e362262140c287050219ea460c8f3118133ce1fd89630a2e269a678c199048533be5eb8714824b04943424ced8d5a2404091438b9506204c3b480730cf50d5e1ab838a97d32d643008be899d717dc38448998e2a2f5c44c4ce596a631ba671ccfd02f233ea670c8cf0ae5337e2a785610b0133760c1822099b72efc22b4cd9903630b266ac25517450d56182808f06a91ec64bc87b09943078c0938ca0833f067c2c04cd384fe177a668ce89199f3a7c60c4ccd85720c8c1894c9585860b1464a4ccb87c20faa0ecc12703b1332654d88ae998f2d3c0bc89010a2a16a23a0cf470e8131267348c4897d32d6457a87d117d1327e76e8ef0990f269c08088d698cb2bcc23d4c498c121a0464241eb83d62432623c8f30dc931165af81da956b3dc455a8f728743280c1d0821e94bf0b0c52f47899b420dfa025c26d009503e60c6801301f10a263fa80a105110e263c4838885630ac41c4478b8f121e2a24dc2b10f150e0624d838086af126c1ab4793988a1e4a611cc451d8d30666228ec4860f0c1c6244297852e31221b1cdef06c52dfe6c38c468d0f2e243434ac798ca2d6a556cb7f16b52a165428aac8f6321ec3d84a7f830a308a4bac0971831221e1ae812b0816057a437c887190d12962528c9e8fe325d443746318d5e18c20a7c5eb029d0d861b08a7e829b1fc456340f781ee05323fec5250ff920de3658836998b0ae46064cc3926a2722066cb4f16360332362c6c50ace1dd424c46c783c61b1a381c9eb0e05143e2ff8b368a0b143c28246ef96b22bd43774cc185720c9c4734b378ad22cda0c4c18903162bb265fc6ad0eb12c5e58b8b58997b375434646699d9a3b5a0fec18503fa19a2603cb57148e1ee429e483788d60e5c5cd482f906e301c4174cbb8d96115a65cc94d1239156e3e8855a95ab03d411b497f92a22b52377c6ef12fd0a7e14f81db0ace2aca65bc96f16ae11ac1cb82d8862312e40c688e907c20c421f4c7a307d11ff63fe8c59046d17f63658b9a8a47148c2fe4cb583fa06144524cb392021c3a658c96f16ad1e165ac8af50f9a26143c244c58aca1312657caf50ad21e043008ad098973a746254cad969a00e40f180ac9317295c4c546c796be1b1a655c58d150932a634d8dd4994f255453d467f8f0219fa652c9010e21320e67e8cfb190603a2651c80d1016014a5c4cb5707562e241d24c9f8832119c64f4ca18402077264fc32b03da1322145c03908360ca4576828a993b201c4218242993711cc3954bb5976a2d4264cc96f1471325e28e85249813291c6044c9596be074a649cb5b030a12e45de4c91900632222edc5db1ed131963658c2c90df1abc632486b9d223a4c437886a96472c8c6254c8f9d0a321233fc5fb0cfd058e0b18d6881cb03940704abd84da2af2646cded06c50f667b883d91ee5322e6c28c46991328d460b8a30990f152c55f4c859d36312a641c24d02f10d166ea83449903142c01c8830957f1ac455f43459d0a37a41a28e7098ff28dc5f68a3a98fb291c4b7860517da28da635c7ef18d531ee3cd8ef117161a744984c798a4636b263bc77b05e531d6291860698e739cc7424c719d36312c7604ac194ae3ebc5604c6f9bd20d12561c5231b5a36fa560cf691ef61504561460592de2b02249c4930c0924c63d18a5707d324c448743e787ce0fa41204c6d92de168a635c96f18d629bc5f68ac098d729bc2d14c699036319e2d18b5693ff3dc44ff8f7298cb17fc0a5404980921f5262ecbbb046e146c2804a958fde2b1c54a457d8f72291c62e44338afa10ca631cb590bf227c43844c618bc6048a02ac0550745317e35a880916a12b5649a87f9125d1f3e56c8ad516cd1cce11b872d8aca1f3a155c72d06fe1ccc1558e6898bb179c4d94c5b8dda1cca62cc7ad166503c632980f101cd1b4e3b386d292ff2d6457a897f0f09315e3d685978d5e1ac411b455b8ab6165a607cb5b0572303a2f6cb5115b617b262acb4f12b215a42d645d58bf61752629c62114922e423b1cb5512b21d8a575cb5511e62baa61ec20703a12fc65a88adb0bd2039a288c511048525766b4895c8c6318c42fd8bf0962f1f4461e495d962e2572628c51d00a5313e28e8500989b21e43f347c1828e08da3d8c7b10f8130d652387ef1479257635d852288f72574004446188f61182619c72d0e6515ee28f857a97ef30f45ac4bcd87f62fda42ac855179a21625cfcc3316a927be4a68b9e935327bc121486b90d6090a0efc1df135130ce3e88c3288c72d6c23184790e5521a638e871b12ca21a41214c3396aa25642b48af517411aa628e86be89a31aa42684c2f88c6119c5b24b07846e1f24250428d986630bc662828c871f30cc6628c2f071d17be6628c2f0bdd0a9e6178cc5054d262e61a898a921f30d4487473398661cca184cc2f198a2c1c184479398661e4a26dcc3309b509ee662827a8e5b3314617872c8c17)))) (q (q (ReplayFast.packedGroup 6 0x17e44ec4cdb8ad2233a27dc51d09f520061358ce28c5318a440e47b190021ec222dcb5b19b6116a663cb5706be1c2e5ab82410aa6331a08ac603022a1c2a68bc6211ac933be312865299c70ae46b04b9596ae102c22f4af9969a0ecc6a3824094bb04ac0af468d818a02f45548ce3169d12361008d96860f0c1c6bd82970532355c5ca8d7c87932d6457c848c83d70f240f545d78a5e29721e9c68d16a10e0e12a83d286a702742eb40cf86a60e0a008c011019d33b61a98d76982f305c6934c9599da2d425dbcbb7192915f656d857c8633253418c455b812e156a633cd5916b1309e53b8c2692e725cc6bf449f8452127a632c1331acd225e0c9889692ff21e44bf4c599a2e2d325eccd23169d297e1b78c668cf70cd433d445d90f6316220ccb5b08ba1152033c2c100cd07b60f684188e2733bc38945a5840e16923efcbd9169d1d2e13687de826b09bc09a472d8f0e3192374c37514bd15d643f872c81f3003c07c428981360a221a4c32d0691055e2ba8ee282ab05540ab87390e961ba2530c6210b6120b6530882c849f24cc127498b96ae3d244c54da58a1602aa037ca6f18690166037802700b12bee35a847308ad11b657d846c87270e4c7768eef0d2e368e75c8736971f1ad457d8454941f2d5457a8a0e8f830934360417b82f61f02165cb59077e2e3c1dd41eb969a0f1c1d982cb03da07aa6b7c7cb17a9190e1b2864295ab1cdc6b7417382e62b52355c6ab0ca90c6627b8318998f08c45c4491b846a0b9a2bacee516e6246a28ccb4f0a32161c2ba40e584520b9a070c71b198d037e07080e501be154a165cbfb0596154a0d8c1b1036620d26cfcb4f06860144592446f96ae0d74486846e9b3b03541654c4194ee31026cdc32700da0b9a2ebc5f10bad089611282389b33147453b84529b2f2d3c4ac820703f616840c384488ab729bc2ad487390e628d25edc81b06ca0d7c5ed8acc9b2b2d5457a85611741364e4d380ef11ad36462d380dd0b65363e30988e280cf01b40334d8d92ca1ab43f44d8b9ef63da452b869d0cd23bca2f6c5ed16a136262398b9a8af3291c2bc405b80b60ed203bcb4d015e01dc1d94d879dca3b8c3b287671b05361625d84569b0723ec4818b669acb25bc6b24d8195f611526bfc7af166535e62a589e499872d6466182408447088c11c4037969a00dc06b80ac9aef0e0c6374d7596aa253427c4b718fa61f6a1decb590482154c1de42d585aa2dc240cc81909c535ce4a684749adf3bbc5c0443792a210da6a3c07115f901f635e8d4680d301f403442ad855a2d5a6b6c06d15f935ae3bb8ad0832f05840cb8242899b1ee452384cc88330cd420c444d89761134439cc1b146521c63f68bb0855321cc43882a89acf18e46b2ca711471110e0f18442819f2c1406749bd9b5637144de4c4583c631125f4cb5914f22fa26b1c94d10061f444274a5d846e2a6c40e449f846a08b452e849e995313dc4a8831685e308cc1784383864a1d546b88c8b1b5a0e0c6548b508c3b187450b4d61864e2e8a45cca49146521a622586ce8d1b0e54346475d9cd221a232dc4b10c3a196c3ae88b88cb71874258865a9abf21e45aa4d5d90360d7c603432d865a2d326adcb510a962fc26acc36f13c5253e5aa8951129d169622585a5019135560df824293cf1fbc53789e695ef2d543e88af693cf1f444ac884e883310644f34abb88222aea6a9cb4f16aa2bec2b48d489aa3180c3e983b48e8328243a08f78874709ac1d14bcf979e2d5a439c96510e60aa265fc58b197d353e52c88309987154c11d83be87470e8c5ad497f8fda330a3fec3af0ff90e8e4bf8b4c80c301841d1497f92fe0ae425a8b4f06862a824bfcd4f12fe2d526a7cb4d17a913d63f784f49a9b06d44804afb95f62d524bfc87912fd32fe3bb8cbe9873162c61c4d4b89b61e521e9c32907c22e8a106c20d07a53526082847c9a8f04d410f4897833a33bc44b45ed8a9617b26a2c75f0bd219626a1c76b0c9535065ab8b5117e217a456d854f0b36071445a4d3f8d1e195a69ec8b50b35196e3ae865a9a5723c46954d3b8bba1cca575cb5515ea2baa4d9c8b513652f3e56d8bce9a732d442f186590332048a69bc5e319d934d645a86d6979f2d5c52c8bce97b316ac5ec85a89a6704f425e83fe87a30f5c1e88b649a5723b41ef85091a551fee3fd86329a6321e44604d2f92f22cea504cb591ebe12bc5044733875e1cca150c2a10fda21944bb4d2d8d46192a1dec10b077934ae298865497e71c345f9870e93ef27dc7b8456d88fe11e42b64d298226047c32b4d278c7a15ca692c503046d15962b286cc9a471ddc3084d2196b2042c1e489ca8bcb2d5c05e80d30bca22d42d74d1f9baa0d8a68ec81b1461143e57a850e99a32c3c6684d1b948e1fbc63f4d198ea61d5c5184d1780720ca40564c21969a335c6104d158d6a229267dc27319f5344e74f87929a231bac34d8b508c172d44305869b0dd5343e3b8848090631ee44184c978f7220ea5aec803192e2d72686c5610e1d316e0c788a490d339f43408c5a90cf219c4344d0b86520c4a633c81b18cd3426190833d062d341e190890c98d32ef4634845498cf0d7c6334221831e06343098aed0441341610388a496c7206c22a4b539b562d4a4a7c5690d9d00264a78af30f06002252fc26714bd25c64b88b628bdf) (q (ReplayFast.packedGroup 6 0x1fae5a7895917b11c3638a8b8f0e191f5e15c87d68e9b141c6a74629812e14bc31443dd8a261a3c1ee473b986e05f2393c9f119d51c2e6b58c3d15a11b1e48083df19be090a22ec98508b916863fc85a0802300c400845a18c562c7c439443796aa15a457a84368a7b26144058a3a89f72d3c28f89590f0215a42d444c9868e2c6a237c18516a236845a9437983ce1322197c2370f923072166c57306d10ab62fd877504df2404389426982622e620f6cb550f862e820c0cd0316a905f63108a13137d04d6360800302ad04be5ab85e9149235ec3178d3481ff081c3ba81d481fb2d541ef87c310f235d2034cb5b03022d641b784b700d20614241841880d306045ac836f096e2d543a6873b0e8a01a40c08b5906de12dc5aa874d0e8a09142c780fd01e62fdc5a68bd304e2184c5a8807d19fe22ec620406980d2091c2c6812f17ee2d345e98d6f04e6063403e817d14ee13ea034c069026a06045ac836f16aa1d343a28753169a03fc0f684b7169a33042c58b4f04d6338a0f6c2370f92000425b87af0fd62ca43938bd3058e0c9c1398b51144a184c67f84a100fa06a645d83fa81ff0de45a8407d953a1062034c18116b20dbc25b853d02662d5c5ca840b08d606a40108b4d03c607b41568cc11572162c134826f169e184c57c81dd065e08140fb89ad08de301407f82cd00d201f2156c18116b20dbc5ab846b0a7a102c0d4824b096e2d5401d874d0e8a1d4c53b87ef136e33cc38584f7198904d65a6818116b20dbc25b8135030a120c20c413583022d641b784b716aa1d343a285a103022d6425b853d0d8e330409a858d0b1e15cc1b784b702662d5c5ca840b08d62ae40d48269004226e457c8397059a0ab2363c18116b20dbc25b8b5500761d343a28753102229dc363481194ee26dc3858bd304e613ea2d0cb4f0b16161c2c1856919822f4c1938271057209cc3f986131b02289428f8b37030e16842fd83fb160d1c2e0c08b5906de2d5c235853d081606a41258a7716aa25344018cf28d8f12dc363874500761d345aa8753136e078c39d87f30e160034007802f1ade25346798b0100e60c9c055470b8e8a00ec3a68b550ea626dc0c08b5906de13ec2c6858f0ae51b1e5e9858d0b1e15ca27dc7f3096e331413882b909ee184c6798d8111762d420c0cb5500761d343a28753169a2d6c25b81810b1a163c2928757150106066608bd3064e09c415c87f304e6123453c8a2515e22d5c27d8b4f14fe060440884988d8b2d144b9467792022d4224cc4990ac22bd430089b712fa090c3f287c713b1060612386c503021b1a2b8ca7702a514f65aa853d169a078c193802900da263c5a7826b0f9609244ac851f17761f2453b84528a7b2d340f18bfb136212f45e98b5a89ab12f45ad82b9091b2d6c30984d486fb22ec4b141538ae630d201dc03b06fa2d6425e888704e609c40a98b5b057226e222fc32715f106a622f870a82a711ac5ad414b94c629cc4b241399a0204a6139812880772d5c4cb8b55091a2d545ab8997097a15c43a6873b0e8a2a744ad803b0b1e246448f8b5b168a052c5a8815316d100ee4ad8b57132e12f42b8837d16b20af45ad847f148e2fdc5a681e3183e09c413986131a022d3c01d87cb049204e45dd85eb0f5e06a429e448d891a2d5425e837d16b21d3439d87450b1e246448f8893168a2d6c1b7814b16a211642f084730b8a173c25088d911b512365ad82bd097a0df45ac836f091a36040c6818f1ade2d32246c4bd057a2d345fb85710e9a04cc0f18c1f115a1fcc138827309ee184c68081dd169e2cdc2b4851f0cee0b9424649e388e61caa46dcb590fa6236c08a89e297ef33045a6495b969a265c4ad4b69953a33fc2fd83fb15a2236c250495b88e612f41be8b59124e0af44ad827104e626e65ad861308b5265e4cb84b716b5265e5aa8b57132e163c2c689b916ae265c0508b510b1e163402949b9920e08da0a5cb4d0b162d3c650818f031a2d442c7858d0e9a1d4c03e80010ae62cec2fd814a84bb104412e8a5c932f2d345ad82b906fa2d641b785710266078c60f8cc1115a09c413984f70c2634045aa81dd169e36042b482030d9a00ec3e4821f04922eea2b8c571030a2d6a2b8c4bd0ae22d321becb5b096e0df40c2857116990df65ad874d16aa2da42c585870b06143c5a6823717ee369c5aa8b6916b6162c2c385830e9a2d345fb895915ea2cdc2fc8603096e1d14099837d031a30fc36e8b5116ae17ac40388111b2e1fcc67b82b91372265c22b4da79b2e00045a681e3096e04cc3e58273031e34040ee820300770b140c78b4d064e0a5403688ad007602bc042807f06a9365e5b48b5b0b162d3425b8bd297ef12dc6604b6996d22d343a98b5b096e2d3c5a88b570fe2365c0c7818d0f9604a46808001167635ba5b4cb5b1b2e063c0c687cb16b612dc5aa87d117ee2d6c6cb818f031a12dc5b487cb169a2f4a5fbc88717ed365e5ad84b7169e32845a6499788e61c8a172c863132d08c611882f705c9362e15c84b51b1135f60e282429af72d5c2f48a49038935de5a680af0162142c5b7410d96b2120c1af810c89af200c26b4d67949207a26b2ca7105bd35665af8616996329444398a3d081232c2487cec11dba1e6c5c587a31b16243a6a3cb4f040e15a42d34d2794de28c20cac76903c60652691c3fb0fca) (ReplayFast.packedGroup 6 0x1a6c2b74b63897236745ac848304c20f8412f81890fe629dc6d68b6314c136b60c484b904c20f846ce8b5909062d5c5de4d9d95da09543f98b5515e22d3c0334c47929a05625c0c23308d6366a355c5090d552b265c081351dd9251e6458ac9043924be4a38933125d260e63a8ac9054d20d65aa855f188d071e52c8982838307040e388349a8f165c3874d4396aa25645d04cfb8bbe31d2433c86712012e963dc893510710f1e5aa8891078d14b64a68d26875323b4325852d0d42186203cc3a9174a0e92030cc2500c201e2545c803151504265a7858b0211087610e8c8b16fe2e5c6694c0795b615cc6034ceb9b2e332a663c5070ae5308e3b78cc69833181c3aa87731ae236e24b8c6af12e109ee6cb827a96f33a8460c4b0f9d42308a3c9cea10f2528fe74f8c228f1b2de43c64a0b96f23a2a4adcb0f0f191ffe5878e8a860f0c1c6d747ab860e36c2005c30700150a5e14b8dae8eab0a5c6d84607852e002a153c2a70c0d17ce1538dac864b0c942f9427f864a1d5210ec27f0be508663d5823682ab282c0aa42178432085c10e84810fda25da2eac5970ba91ade25c8cea885b28fc5aa43d384ae10b21aec35d12b50cbe3ff832e855b1adc15640cf819e0f4a5d7cbaf19f5341e6a18b549933063c6834c1b94de3262542c88d150927c660d8b4e93b327c45aa47f793b22d523b0cd9d16991c9e56b876081fb034c07e46298e4e2d62037c96f00dd09661008d46802309640084353813218a2050c0a106a513f627e8b4e8b0315842c0456596aa25442b2445d8fee11722adc0990ab51cc60548730821304245a74d6d92a22d1449749738fea22344b949c98fda2722161cda90972328468082c311a5336666c8b5699fb18ac527887299f3097c25a8cfc96d729dc5b54cc78ee6331a5ddc7c91775336e0f18cda856333e46f08d6d1b620ac46468da1137936e664682b0998f331c1584db594ee168a6d9c63517bd36a6018813b1b4f09846014d9784fe1d526b8cdb70d362da261ccb1f187135b60058db10ee534465a78ce9155209ea213c4270481237e13088de872b0e54688498b9cfa3a1459148df864e096c01c839e89673d243cb8b8b11be262a19bc4b316a902be5a68337015d0c56135831494cf12045b38a6710b1056651d815890330b2427b88189ad712e46604d4f84be0f8a595c835106608d4595419d8326067438a46538a1600e43294cdf99be2d6a6a1c56912a21b32696c5090ca92ae66b68b4c8eb71ab43ad8ab8947728ec4274d278fda33ca2c0c54f0e3a23cc2c0422786ba09c41138238990f2d442a78bf0900f1ab43bb88069897218c643443396262c2c21945d5846e17742ea46ed990a312c15986ec911f142444740e5866603924b8c5fb087110fe5ac823d087d158e5a785850ac625c2308cb4f12a21842683c4b903b916c64b785b09a0714ac5aa442187f6108453c85170f8933e614b83250ea92cd612f84b507fd13162628b4e93772cd45f089ba99df026c04b8a590a0e33ba67bc7690ebe075a675c34305720c6a260c35709820a8a398c0d30e61337e1b789ac9557147c3c08c7e8c6f18dc4068aaa99b704cc2754ca79006329a0d9c8030365332e6b486bb17f1331e4de8c8c8b6f16dc2c04c1d9b4226f20cdc19b03261a125f5cb5115ae2a0a473c32d11cd109638987791a85107620e842516c925764ae860690571ae44154b398f9a30723e0c7c102ad25f63e88a7917d5224e4be8ee281df03bc44943c796aa1f4459c42cb96b208ec1e382ca8f1f2d6c22d845716b2206c1b28d268f1b1e343c782b31d1132460c18ce2991f36844de45df864a177a63fc56912b216ca637c46d150530fe13882730c2530f65aa87c30fde213a61bc7ef19e530d63f78962983701441a180c886230d0c18849df8572132a287c50f16891a565ab87b513be1b5230dc61b0d2911be6f0846f18dd06ce6538a7703662daa5fccd7119152eee5a78bbb19f208da58bca5f162d2f1e5768aef86520c4a1b1c46f06c51b5636a8b569047206c5198a3d06de2bba1fbc81b06260fdc53b8c7e80471dd4411401d8042008c00e8b5708d6331a0ecc18503b107fe1af848e83e707cc0ff8b648e672f1c5ab432b8656341a23ac95908ea1cca382cb590e0a306c3844bf794ee200c51a4b8d99462e32542c94d0f921b323dfc09b169e1e04542895119b51eae3df87ab18392f7e53b8c9097331e042b48ad0972b1c6c5b04b699b8637625a9cb5b057211ac1b089b8965b27d44fd8b66965315cc45c48e18bea2382583ce7d0d02323a580cb5b030a26b2308cb4f0f021842179ca7705e52ae63b58758899f29c426746058ff218124dbc9b716b12a060b48290947f2d3c2af85ad02da1b8a51dc10f10b127c62b48951036927664a88a0e8e2f090c48085610e2d26fe3bb8569030d26de2fc8b5913c225bc38249b180e61ca22b2c8910ac926b65ad848308311b166658b5a8a5f08dc29786c4932f1ed412146d994ca28fc51c46d58daa2f7c36c463b8c761fc24c2cad316cd25f66c18ee48213147c08445a1949e16824adc40902bd10b6204842d07fd247e21e8d2c923317e46a448db901a14021eaca590b5d0f3e5a8875f0bd90f361e683cf07aa2c6a449c09701321ffc4a6884e90232cb45ab461b97f220ca2eac61b0ba9202e42781f110ad))) (q (q (ReplayFast.packedGroup 6 0x2bf4124806d1add196e5ad84bf0cb62c7c5ea82710271196e25f86ad16aa28ac50d8b1316160fa44d3886110be173c2f4875f0b8a2b4c32d482d8eee17a43af86ad16aa21c444b882d1195225e52c85e90ebe2d5403787770892046c400875118fd21c663789be854308d41504845906223342a1482d88da0582415cb45120e08da406c8630202215a400c50910891e6e03e88cb137e1122398cbc9023606641f484488cc718d458f8a491a8a199c3318a39191225e44bd880d195620aa21fcb590fb210fc10f46f58a563042379c6f30dea1b3236ac6d50dad1c9e5a7858b17b111c63408e7d1826344c7af8b57095e3d247d78e71160e007c48786971d9a12ca0d0cb5b05720682203c96f1a690cd62038471066a0de2384ca4f0d291c1e7348e7d0d02334234ac93510e119ee7388b06879f2c341e7440f881e19ea15ac2b50875182e66b860a88bf2b4c298434d8c56293c48d42b3949e140c6aa4021869a260a00fca3f05662c3a00cc021003e006422f8b4c8cdf18d453b8c888c871d7c05480d31a6d145e73e88990a2d123e25c848e8c771bac302ce731d0a2c8a2f3c681186515f66e687311b95145e3408cce87d301bc5ad40f58d3636dc63c8dbf197a368463a407790861694147406f80de1d7c2f48a49164d01be570818500ee01bc5a68cc080ef03d43bb8077148e01bc4b78ae10d6a2d342c583e90c8609ac34a8ce316aa254457a8ca119390fa658f83cf01ea01dc2c5896f0ff21ddc523863b0c0a2b1c4168a6d16aa15a46b689331b190f3e49c872681eb03d45a7806f169a200207acc6b00ed01be570818500ee2d3403787ef14de25bc6628b5509ee1f4457a891d14761c24691406f80ee2c7c03780f516aa200c31d8a6f12de25343e88af519721c1c51d8d231676378a1b1c755191e0d8a079c8970af901de28f8ae1030a2d34079832705720c4c5708c3f0a2e19bc7d78f830d020f3c75c8e69169a03cc5a78cc11cfa2b8466b827f1a2233a44a387551ae20d8c6098ccf0c0e1dcc3c5895b09b60c9c7668edb0f362d5477c8f5f16b21ad42f38ef10d3a13640de898f0ec20fa466082b906be11ac547867900ed0fa61ec83e88bcf2d343e086c101ae179c38d8afd0ebe26c2337cb4d01e60ae44698ae0879f2b845aa87b10d6a0f3c628437d937e0df21f4c3e91e8e295a1c0c71d070103ce28f80f289af3ebc49840f38ff22c7c33784d701e6163401d8a3289af19bc5a78a47163e2b845a686790cfa14745ef84d70c6225e45aa894d1212378c15c87231a4d09761b7825c96ff280c5bf4c97948e24d464b4deb86520f846f54db18ec22ad2650cdb1169d2b865708b4d0a3e32845a74ae18ebe29242f48b26825710a41b7812a958f03d45704385985a11ac56383851b351c2635685610e3a1c226f9caf50ace0f1a6f1cb451bc537c65a289d89bdf206c20c4d6195b61ee4454893510f2222446088169a6b1d7c2f481611a6901de45d80768e4709ac6b04035806a0e2a208c723038a065a095c12b082137b652285ac9bd72d8c1894d3596ae18ac52485e91af634d26f4cd9507f5379e4e6843a891f0d7c2474de5969e0d0c06e80ca9bc7156411b4d7f8dda3b02421caf510851fd635a8c2c8e0f1fd44468d7e86032d643e88a6f0e0e064c1804ddf82fe090a6eec69b1a3d2c9e3328b269bb72d6c1b784b50d89190e13584b50c8537261268dc89bb31d74761418397d62cb2019cb4f068600cc0c1453f8c2614fa6ebc7c31201123e15c846b091d37566428b0e806700cc064491b94de149451e4827904e39a236ac6d508e6246a690c7f91ad917f65ad846b0bf928ce52385731465330e6908cc29ba736844de4dd184b61f82083c1070d81083623f83470419373e119846b008d372617b82409b8f2dfc6c4c33300da2de254bc899152d358e3518724917339c445c4cd596c60f8a291cc790a45041e35188928203041c08086508ffb15d43fe4c0f8f960c4a45cca0b117130362f18bc8921f3ae44874a4394c6290c51a42ef846611ac1774b79846611ac1734b658ef21dac3e74a31903618e41fc8a3086470ae41918cd495bb12d46074ac995923d4254bcccf15ba2de2428c509152d20c623f847916c91ffe0338b4e8c9329bc6b140af8c9202cc057850b10610ee673887fe834311ac5cd407796b618d453b8be914be1fbc4e782b9181a2d446e3877516b60ae41268dc10e360a1c2f38483135a2e6c6c484cb034211a42e2881310a21da40398b4d064e331403b8afd068e0f341dc4c0d986e13dc6064dc78d5a2d421eac3d516ad0f4e1b283d2934b268c4d288389b8b01cc0574dc3897236b2606cc0d169937063af861c9b7b063c39a4a0f96aa256450746099ce618226ddc2070eee07421aec61303a10996132814106b9311e6238b54977f2d641db8bbf077536e65a789510b1636c63bb8bc28da729645848ad712721b4a685c47308b50aee10f82bb04712fce12f8d0a966b2aa413d89471a3e0d8c6df8ca11aae17ca4fecf7113fa3dca208c41116692e5e68982b30f2522e66678b7905670acc742420991722d5a041cb4f010601441d9820896ff004410f49a98ed21d7c0e947098e2219c45f9460d8bd617a45ab846b0c1918a65ac87090c5226a2192c32519162dfc5cb85de9b5f2d542b48d429b5b08040e84d9d96a2) (ReplayFast.packedGroup 6 0x1484405410385ca0df202ace6908e100ee0118b5716b20d7c3fa8055003a1d7c3158bd3020609cc13883fd03c600ec29f4103803a114202ac4b900462d5c5ac848f00462d645ab835f0fea0c9c15c831708d62d5454784f7009b1d7c3f7861d0eea273c53b88bb186900762618cc1149e00745f684c300462d5c15c832716aa1fbc5ed81a10fea0c5c27b891d0e8e06a200ec4c31982130c0118b5716b20d7c0d089df153a2d543fa81bd137e01543bb856907821c840818135003a03a445d869b1b6e335c13f86070efa0ae4235845b009a39a40b78ecd095e3d7c7d78bed064e3ae477c8f490fde07ac673827b19161d546e983630f161c1c4ad8edb09b631ec7c18a1b188623320f5cb5512b21ddc45d89bf064e2be4001837d0cfa1122026cb5706be0ae40268aee837b130c0118b5716b20d7c0d0869b1b6e335c13f86070efa01540b789df08fe0ae4235845b16262c2c1938eb91df22d545a78d110626342466287ef1916330402681eb09ee1d546e983631cd22e243c5870712b6293c11a84db07da06f47c18a1b010106f65ab822d1d9a3ebc25986131dc61f0401782d480ab2d54261802316ae2d641af81a10fea277c54e8055169e1ddc45d89bf0ad20c9c15c831709ee24a466087570b4e19f4621405580462d5c15c8d5716b2130c1af81a108d6116c3fa875f13be2a745aa8055064e0c5c59b80c117da293c0de87bd0a16198432a42858f922a2202accd719d2008c5ab8b5906be06846db8325155217cc6df82b905321d546e9869b0c0e1df4235845b06c60e246608e7d17a63be45aa86810f22013473481bd0396080464c818d1b4235bc0108f83197a11c2026cb5708d608cc142805500dd008e0118c6b00990d4e4548816865b3ebc7af8b591d9a3b6c63d89df1e8d01360268023163e36ca026c023009a1fbc337404d864e2d545ad82b909860c5c27b832d143e28441bd8b1316160d4c6848b5509ee0d4c1a3832d10362d6c15c804d108202063ba86ad16b22d5467f8cf30e3a158445d871307822b9454786030cea11a42328453134e1f4c2408535076a001c040437b96b6130c6604353969e15a43bb86310a320e3428f8bba865b008c53b8d1a809b2d6c25c802316b601343318cc0809b008c5ad82b9009a206c33684c3163e292419387ef07ed01360118c6b00990b3e19683290e9901365ad8b59009a12e40c289ac809b008c02687ef0cdd066627b894d1989050637b81ec809b2d545ad8b59009a2a7458f84c3064e1d7c35682b9062e13dc524862b1a8a17a408d83e919fe29dc3ba8661187a1c5a083c6c10d42041a085ce690cf501be15c8d89178d013658f84c3064e1d7c3568b5b05720c5c27b87ef16262c2c52485e90c56046c39589df08e634d42e283e91422219c4294023804612d45ad40238332008c1b28b5a80472d6c0cc836f16b22f3c5ad8571064e06640858b4f00462d54037837b05723304654804d0e9615243ee8295089615da026c10b169e0c9c32d857104d60ae4203819916aa32a466084bf00de206c011875f0bd20f3c4b98a5906a60b3c35c862502820134015850b08ed18965a785490c4a091c3bf8b15108d18962f4875f06f6206c5a785490fba091c03682950c4a1b5422588b513b6277452287de8cb706641b28b5a8ae315c40378b5a8ae3042c25f8b5513ce2d3a25fc19916b20dbc5ad44078b160c4a0cccb5b0046210401181a116b606643af85e919de29640118d8b0e661ebc35c840687ab2f2408d8cf08333008c0d0802316b61ab452c85e90ebe362c2e281610c562f2408d8199132e2d6421485e91b1619cc59783d487df256442b43158236058469c824282ab22d4455410b96aa042c5ac83e916b60c9c15c872302520c643e88a6f109d042e5ad810b1082008a085cb5b0bd21d7c3568023064e2d5415c836f0e46362c0b085c506321fbc52c862b0e61008e01184b516b5008e5aa802302162d3c32d895107d21c9a085c26b19c62d6a011cb55064e008c5ad82b900de042a094c7f30fda0c4a085c7d1063229bc229402396b6008c5ac810b00d22d541f487ea82170dbc5aa8b4f12b21ddc2b481550d5a1d7c2f4810b0fe609cc1388a5907d216a440086130f35042e3af862b197e2f52011c3e916b6008c034810b062a04a4011827104e61fcc5ac8a590bd21d7c5aa832705720c641b786ad0ea6184c08d807d1a1622ec5418448862b1d14011412997a62d6a011c6ad02aa1d7c011410b87d22d6c18a83ef0eea2d641b781290fda0ae45aa894d064e1ab40f18d01044a263c57c8cff14ee31040858bc10e3a15841e08c6687df0554356875f0bd218ac67787750eb216342b8431596b609c409c827104e62d545ad82b9129a2d643af8a590bd218ac08d86ad0c2612346858d3502c22a0c50a8c3482ab2c7c25f865b064e2d540aa8af50d5a0c545a789bf100e2c7c25f895907de0fa43f5875112522d6c466889683532bd442181a8862b2d6c58f84bf064e0c545aa815505722f4c037831907e1055658f84bf02aa196e6608b5a82ab1fbc32d8b55097e0fa43f587390ea22d3c4ac8b59064e1ddc58f86ad16b60dbc15c8871105a233423681550892286c172490f969e15a44ac88cb09fe112408988d6919b2d3c3f5858312b215a43ef87770d5a232c27f844910ae044c2df87c918ba)) (q (ReplayFast.packedGroup 6 0x6864e786c080b31fbc0d08b5700b229bc4b78a6080b33be40d08f47169e007425c8ecd1d7235ac67485371aae08741588de11b2e1d546d089bd191a146426d8b5701721c1c23a8b8b16aa2f4c5ac830109d20614033848300b21062180cf5f043a365c3aa89bd191a3ae43838e6916ae3d1c6d58f8319ca39c45838ec11dae128c34e88050f5207fc2a084ab06ae0fda0ffcf5f16b23dec7be8f711ee6274c7b383db159102e600e8a490bd212e45e9832705720c5c10088d304b6370c67b813f160a194c14a806d017202c20d0c01d149e12e40ff81a117ca2f6a0ffc327057200745a784b9062e13dc6b58b5503fe1f443f78a6f147610fc48e8bd307e23b3475c8ce90a6e355c10e82b11bc2365c3aa8da1137a323428c84db0e0e11d45278e691b563be47c1820119ca2bd42e78e71160e3b0476b84a30d3a1e74321881b06be2f6c18086230e921f1436089af0ac22e0c3b486e3150212a2321cc2d0d6a19e40d444a99e9212a20ffcb59095e3be45a782b9003a12e47668eb91ad633a429b8d57043a0ac46f08da10a3210fc6d5846b03fe339434d8db71f062aa42aacf5f09b6355c10e8d970eaa26f4646870708ea39a47388b071d823b5c251869d0f3a1e8c205835707ee335c2a082a71ef61bac2ed875d15a910fe25c82b900de234c09b8dc285e315d452a864a8107020c21f40719e922d5c5ac8f5f095e1552012c32908d60ae4038802505e118ae53b8c368c4b2d6c3a584b916a5187600883971b8d17ce09b801114060e5c6c48b048b43112c5fa44d18d4a13422a4c15f06360cf446a44d58fa2283a25ac40b0a910c661fb8356820719e4545402386662de200ec01d18722d3c18c8b5b0572008c5ab801d16aa13540818365096a1fd439187f90c9232e433c81a889ab168400e4319803a30e45a78b5b00462d5c5ac835f05720c9c2358b550be6040c25a86ad0e462a3c18c84d5110e0132303c2e905ce01cc34c8d031822112c2b084e30a42112226ac5f300462d5c138827309a917ce00e8b1f08a112a67a884a885fb01c417e82ea8b37102c2bbcf7b0a9315241ab45759a56178c48f8bc88ae329bc0ac4555895a2b022a4c54107ed15166f4885889533d245ab84a9141a15041fb8357095614fe3d484ad095e3d72293cf510951146673e86810f2113463558242897f1f9c1ef84f717fa2df429344b38d82041c606428d8aaa3bbc14643919dda0e42256ca570f4d12a652b8f6a89473b7477944759db61e62229c6070ef9002e005877c88671dbc3be44258c0e1dca207c00b0ee5102e7d78742880f3ebc3a743f79f5e13421f4c0730a890cb61968b5a856718b41594385870a2d6a1dac59b0da90e8e59c8236869b237c5a6433593be2d6a162c7f9192d0836256820c84370b145c042178436085a04bc09701321efa15dc4a906690ade251840e829b0adc6e8410395ba2d6a03cc07916ad03f65428b54816b02d407e4011801a004201dca970a2d007600e8b5a80432bb415d401d803a293c5aa803b02060e8c3158021029a261c161ca6f159905360a687fc855b293c44d4103803a2d5401d80210ebe11742ba855b14de1f443f787fd069a1ae442a85dd0866048a01dc4b916aa00840118b570206007401d88410d5a25643af862b149e053469c82ad110223bc16a80a5106a32543e48d3a855b2d642418c928077008c5ab8b590076040e0108103173e00720c4ca7710b5040e25c8cc1058606245aa8021003a008c4ac82ad0fde2d5401089590eee1ab454e8a7702050ab61da888111de1fbc0a6851f14ee273c1568474876b2d5c5ac835f0fde2564356875f149e1cac32184730d3e0fec5d888dd11ae24f449f8c350c9a052c09142c383122d54010801d00460ed41618188876b2d645ab84b90652277c4ac85690eee1ab454e83c103da0384656437b8bc61c6c5e4817f0e290b563f7837b04850a1641a8d51070106265aa801d004215d40c4845d0d5a2a520c4cb5900462d5c5278021029a2d544ac801d0ebe12e42b487770d5a15d44ef8a9d07822e840f68285120104e65a780d70086206201dc48306be2f4c0c487d68043008c5ab8021149e12e43158bdb0341008600e802105aa00ec09c83a30fde33f209cc01d04ea2d5453787ef167a293c3af86ad0c8609ec1d78d930352217c43083fb0ed61de42a78bb4804312e45ac8b4f00462d5c01083b5110e09c409c43b580761142010c02105710df65ac843119850086011802117a609cc138848d16ad00865a787ef1b6e33a46cb86070d361df416a8e691aae08743aa8d710f16293c0118aa9003a3be47c18021169e2d541a18b7701ba160447386431761008673e86810f22335c59a821d0be636fc5ac8e690d362d546d08021197a11c21bdc3fb11b90b5615c84b900762fcc228407795ea01da13dc7ef14de293c62587d115d6117457a83fb07be149c6c981eb8ace10d2040c40b0f96297201dcb131616130c356801d16aa0c9c15c8cc1198a24a427b803b15ea1f44040403b969e130c6608cc5068e13dc15c8d09064e24a40118b5716262c2c5ac835f0075020648e8ba11b2a10cc0d4885f10c20fec38084250ed62d943818a66807729dc040401d9ad600ec00e802316ae07ac537862b15ba113a0f5c4b916aa00ec35687ef033224743ba81a8807712e401d41bd9b06) (ReplayFast.packedGroup 6 0x746f08ce91b2e2d3c29b8d57043a1d546b88c8d1832146426d8e7d1b4236ac672803b08ea01644a6813b026e0e5c09f88031ebe2d6434d8db7011e2d5c7a38f831552335c15386eb1ce6262c7608ed709460e1c07c8167031e184c3ec81391d72365c6ab821d0eaa35c46468c190a32136c73e8dab19ca00ec23a8aa91b6e335c153869b0dd639cc4c58ec11dae128c1c38f5f16b23e0c199803704521d841ec87a3081600841ab824107ee09342a08f7b100a068467a41398eba1cdc0c588050f52102c1ab83f70a823dec7be8f711ee6274c7b38acb020504d61c38cf509ad040e7a88135072103e65ab8a490bd21da40dd8b6f0236342c2838bb901221ebc3da80d98b2e2404109409196ae29242f48bb30b5e206c4bd89790ae605ec6c08b450ace06d40cb408f96aa023a030c23308d6340c17d800300c1023e00e8091011e12e4274409f95ea19243e88a6f0a42027a047c621003a2d3c1008059037a02440478a4f0ff211340e8818d031e3242047c69b1b6e00745a78da10a6e023c6ab8aa919d2378466b82a70dd61d740478e69003a37846748b4f0a6e355c10e8d970eaa080404881db1b4226f46468eb91b56339445c8e71160e3b0439f84a3037a01643fc8cb910c619242908a6f0fa22bd459e84250936256c26d876908d63b3423a87370316136406c862d168a027a06cca6f149e1fe47c18873089a31b45848b11095212cc1c8409f813e029c40c4091864e0242049cb3d027604dc1cb8a4f0ff211ac11a822d0c7a2c143098b45048e0b6459984348123023c5a781bd00b2293c3fc813f089a2cf40488873027604dc1cb8093031e3242068c6e1182213dc2d040cb9206340c47d8531111d024e52787f908d6361416c86cb048e01b417382350746245431e4091837a016452787f9027e113409d8137072e11ac65c894d0fa20b0c5ed82d917361ad408181a8811f023c00e80d1097213a2047c01d169e080406881db0126032c0088051057208cc199846b169e0bbc6c48dcf155a2a4c04882c909c60d2c04383c9011e125a068cb4f01260ccc09b861d04a61ada065c0510a6e080421885f31406076c30e8769022203e431081650bd61a4c5e44093857204e40de80590c921484119833308d600745a7820105de36246e780d9129a29bc40187d114761924290846b027e04ec2d88aad0d96032c04980d1030a361422740d983b62a4c271844b0ed201644a681bd14de200c3e88a3b0c921484119833308d62d3c1008b3d15ea027c1e38c1101fa2d14295862f048a03bc4db8c630d961a1a065ca9d169e080406580c901ae112c3718dc90a550346048823308d62d3c1e48495011a021c4b380d100f6035c06c8061939a018209cc059129a06f453788030fa228ec65c86490a420ccc235801d169e080409c8b6d057e0b04582809f03b504e61af846b08b22a74241847f076211e4310835f14de200c2358b4f0b6230945288cb10826105c51c8b091622361458d89c510ce1ad45f3409f8fa225345a78af509f2206409c8c4701aa027c126823104810fc610e8dab1b6e339434d82a70c7506f625c8b55169e00740de820107e22d640de813b16a50fc60e8818d031e32421aec8931b0e12cc353888e837b06f400e8de119d22d3c29b8d57043a365c3aa8da1137a323475c8707056239a44ad84db1b562d641af84af1ebe3e0c5808ecd1b6e339423a869b1ce22c1c7608ed709460d745a7801d0aee06f400e8de119d22d3c29b8d57043a365c3aa8da1137a323475c87071cd236ac5ac835f160233947388b071d8211ac7668ed709461a6c158895b09b611d46db84af1ebe01647c1813702760e5c22d89b9174e0c9c35a822d05ce011c17480730b7600746f08ce9169e2aa475c8f831d9a36845278d57043a0ac46cb8755137a3234734895b0d3636ac6728db716b212bc3838e71160e3b0476b84a309b611d47af8cd7054e1bac3ae8737031613643d1840b06ae0fdc2a08f7b0bb60e44772890511fe0bdc1f888d1172a1cea2ddcf49070e1e8c205835707ee15047bd880503161cdc3ae86bb0dd6308463a4577935e06f46f08ce90a6e355c10e8d970eaa36844de8c8d1d721c1c7348dab16b20d7c5808ce51ce22c1c7608ecd1dae128c34d82b112b6136c23a8db7149e12bc7af8f83155217a431087691aae046c66b82a70dd61d7439b818b09b21e8c205835707ee15047bd85db07222e44360435d9e920e1c3d1840b06ae0fdc2a08f7b100a062c39b875d0d761bac6108c74837b2d5400e8b4f04022d640de8011140617cc1ae45118f46166a255c5db0aed06f602c8803129a00745ac835f08d608cc1998b4f040214dc15c8c2d1b520cd45d389b908c61ad4110847f04b61f4c1d6831b067a12ac5a782b9003a0ccc2358b591b5226e412d831b067a373c1af8233185a063410d8021066a08841d687d3004601cc23f86b508c60bbc5d385370402016409f81bb07e230945d48a51000e03645fb8803129a2c24588892509f206f440c44ab935e21f43b48a93139a293c60285e9101a181a1f8c13f100625342f48a4907e229242f48803129a2d3c1008b091622249409c898909f2090447f824d0486056408d8a630eca360a1f8cc89155e290c539899d12f6266c4cf80e716921b9c3b287670e3a052c6c185bb09f21bec42b85111689))))) (q (q (q (ReplayFast.packedGroup 6 0x8746cb87551b4226f464682b10a323e0c04780af02ce36ac44a8ce500aa04ec309818f0d6a36dc09b802100b22d640478b5706be00746f08ce9169e14dc6ab821d1b2e1d546d089bd191a0ac428c8f8316aa02bc0b38dab112a339402a8d5f0276184c4588d750fa61f6c5aa8d57043a365c3aa8da1137a323473e8dab19ca22646db869b0d2e3b345ac8b57095e3d247af8aa9037a335c15386eb1ce6007c4af83870f46102c1ab83f70a823dec4028cf51dae096c6ec402193da2d645ab835f149e2d5c11680b51aae08746cb87551b4226f46468e7d11321a6c5aa86971d9a2d642578f491ebe2aa466b82a70dd639cc4c5801f12be0e1c3d1840b06ae0fdc2a08f7b100a33d476b83271d861d843ae8021006e0904126873a839b1a0468941bd9b4239f46ab8cd707e101565ac8ef911a60152057c13b026e023c5ab81bb07c2028e5ac845b08d5023e674801d169e14dc6ab821d056237846cb8755040236844de8c8d0a3236ac73e8059155217a456d808f03b6122c0e887691b6e339435a8c870d3622644b58cd710d60a9c68986eb1ce6262c73e88991ce6007c6438d5b0d6a29247c18f5f16aa3b3434b87b10f2a257c317811b062a2b8c05a8ef90146111c196408f803a2d3c29b8a4900b22b6c2f48b59040204fc09b813b015e063c0eb8cf717ba321c5aa811b0332229c04788ef10360d7c69e40af803a04ec5828137027e01646748b4f0a6e355c10e82b11bc2365c3aa8da1137a323428c8dab1cfa2aa45aa8ecd0d2e02bc00e8b4f0a6e292409f85e90ed2046c0dd805902762d643ec813715b62f7404740af912a059c6db8ce50d36226466b82a70dd639cc4c58b97003e1e544af869b1b422aa466b82a70dd62b6c35a89ed16aa1a5c7668b590fb23e0c7af87ef072e066405780a3064e36c209cc13917063d1c2ed84af0a2102be05a8adb13da24d405782db05c2275c24f40af815e090c1fd8509058902be49a8b5510f2292456d824d102601cc2a588b3015e13e41d9823905022e943a6883d12d1028e77c88d30d3a1d7426c8ec30f463b5c2058b830955027e5ac85530a6a11fc23c8831139a108c15a408f96aa0e5c0cc807d114e22dc22d87e708d6179202cc059003a2d3c100813d03b6250c047801d00b204f45a78201096e122c1fa81db11c6063c04f8b5515ea1af402886011ade1ad40de8b6d057e2cfc0518b851032112c3e38cb2837b007404f81cd169e14dc0478059027a080425b848b11c6063c1fa86bd03b62d540de8b57167a293c1b2841f07a611ac57a80510c0235bc35a81e70ed221f4273883103fe0d9457a84b70fa61f1c3e687db1202363c387824503d507fe38281ff05a208342858507167e2d141168a93103108361a889011a1a090a0ffca29143a1be20e6cb4f067e036c5bb41bd80b2007425b813d169e238c0c7820107ea023c6b786b503b6122c57a860101de159c38789430e3a25bc57a89010fca1f1c26740ef92e618bc0e6409f811e06f45ab8b550fa2016400e8b4f04020fd425b88e3031e35bc4a6813d15ea37cc401846b03b62cf45378a4f013e28ec15e888d168a18bc12280ef032a184c4b1822d0ac21bd417441bd811e01645a781bc839b29645b787f10a0e14ba0decb55003a08041fa84b711c6063c6b7813d1be6076c59e8a4914de1f444b9852f0c5e03bc5b7408f80b22d6400e8b4f027a12dc471820107ea063c43e81bd003a2d3c02c84b711c608041fa818f1922023a0dec06716ad023e0478059003a2d3c10083f5096e238c0c78d6f16aa25344018537149217a409e86b503b61da40de8a29142a2dbc08d850702a606842a38b91186906f60478059003a2d3c10083f5096e238c0c78d6f1006292424441a18d320a4438e896283171da44b5816112c5040e3b4896b02c210441fd8101134d023e5aa801d169e14dc02c820107ea12dc471818f1ade2c445848a49027a076c3b485e9145a046c0f4808f1446286c4a688030d6a104456984b10cca217c429408f803a2d3c02c84b711c604f45ac820107ea063c43e8066809301241b3406786de10a415c8327041a1f2c231854880b300740818185169e370c0478b5700ce016409f8a491835019e00e8b4f0206019c0c28dc280cf040c5ac8b4f00ce061409b813b072e1f6425c83ea8207023c5ab810312de29246138058820712e400e8b4f0402040c0c581db02ce04dc0c78c9083172d5400e8b4f0a6e08040818b59011e01644a6817b03a206340c78c9082f72d5409f813702760e5c07c41038972040a0b2c62117bd04e67668b551ebe3b5c251869d100a1ea40ff84b482073ae400e8de119d2365c5a785371aae08743aa8d71191a39f46d08dab19ca00ec60c851909b63b3423a8b550d3636dc0478b571e8e3e0c55481030572188409c41039cd239c45838ec11dae128c1c381030e6e1d743758cd7054d040e7af8b59031620143d4840b06ae0fdc2a08f7b1efa3dc47b989d31ece0f6c0814139827200745a7820103a21ad45aa81db0ed214dc0478b57149217a402c8b6f0236141c414816508e60c3c2d7819712f61f0c0e68b451ae9059600e8b4f0a6e023c5ab8a49040204e40ed87690bd2194c08d81d100b2200c5ac8da70666063c35a8b55129a1da430987d9045203945478a9300e6181c6eb829082732d5425c8ecd1d72) (q (ReplayFast.packedGroup 6 0x8644ec86f7098d017e174805f05cd01760e68b5700ba2d64310801d0a6e08040e8807500960e5c35a81db16aa184c0c787d9149217a400f85690ed2046c0308473042606cc48041cd803a080402e81d100ea007c6d481bd96b20d7c02c861281cb11ac5aa856900462a3c03980fd0f4a18ba02ec13b027e0ccc5ac801f00ba2d5c52480e506ea1f64309806d052a02ec6bb40e5803a014402e8b57149217a4100804b02760e5c09f833316b2007c07280590c2503960eb8cf71a16194c5dc8073016202ec36d8059160901861148b5501ca0ba4547805f80e6020a02ec01f003a0144100804b02760e5c1998b590a6e36241778023160a01cc02e8b5908d600045aa835f151e15a409f813d0fde17a4524845b0d6a1e9404187650ece043451a8a43155e29cc6c1897b0ae626746088a9b0a06375c4f2405d96aa0d7c2358a8f06660bbc6e7856908b6132c23181bb08fe0cc4119846b06be0ccc01b84450aae104c58d87bd05061f6c11187d304823044126805f00ba0bd410a8060821b053449287d31a0d03463e98c1081732adc35f408396aa046c39486990a5624043e18c1080b305343e98ca680a3007421f80b916ad012e09b818d03a1007e25c801e804b24dc3b38baa803f007400f8b4f0402012c00e8b4f004a059c0c7801f026e3242025c1db00960742012cb55004a2bd400e801f039a2d3c29b8083149e04f43fc813f10e62c44584805908ba21e43b482ad0aea034402887c701ba1b1c3d08195014f141c2cb4083803a007c5a782010106007c0088b4f026e0e0a041c1db00960742028cb4f04022ddc5c284f710d100ce3258765087a1962012c4b9003a2d3c00f8201014e043400e801f039a2d3c09d813700b224d45ac843100a208040198059003a2d3c00f81cd0ff204fc0dd813b026e293c0128aaf103604f451a820113e20f842258d81010500ce0b38613047a2d3c1a1803305421ba2053c1db00960742041cb55129a212c5d04025821a007400f81cd0ff22d545278059014e00745a7801f040207ac086801d003e06f45aa894d00b221e43fc813b026e020c09f8b5906be2d3c218805104020d0c4f88d9f1bca0f844968b770896160401280d7049a1c6c2a9837d07662a7411d8ba101fa2efc4268603103a351a0f5c1db00960742053cb57014e35820e6cb4f040206f40ed81cd03a1029e4bc8a1f0f722b6c527893516122c445d287fb182e0aa42cb8d78809706345a7805104020d0c02583e100662ddc0538ba2839b2d3c0258310837b04ec09b8b4f04020c441a183e103ae0c5c0538b76821b12e40de408396b20d7c21882cb021a020a0dec01d003e00445a78201037a2d3c00f8011031a0e0a0dec1d1026e0e0a0d4cb59033311ac1cb845a803f12e400f40f78f62012435780f70bd22b6c52487b101e102be3d880498bd22b6c2f680a48087321c52c8889144d007e00f801d169e080402c8b550fa2010c09e88e303b61ad43b4808f15ea012443c894d0ff215c2024c059003a2d3c02188e30402007c1fa813d031e076c3b486b5011e01243e58a6f16aa1f443f7827b0a8a13dc60a404996aa2bd43e88cf910f229bc4018c46808700745a782010092122c0e886b50fde010a047c71b18c101d60c688d31b520f82024c13b026e04fc00f8a6f0fde01243f786b5030a010a024ca4f146e32da021c01f14de2d543e88199123a213c33c81a8804b0b5452788ef06922ec200fc059004a0b1c00e8b4f0402007c09e81db0ed2238c0c786b507ea14dc5aa81bd19d200745a785371aae08741588de11b2e1d541008da1137a323428c801f11c611bc73e8899039a01645aa86971d9a1e5409e80250882111c163848b03b61da40c786b516b20dbc21483f51ebe12bc024810b0fde1a045278a3f0f42257c021801d169e016447186b5040204f40ed87690f420fd40c7804916aa321c3dc83ed011e090a021cf49070e1e8c0578f4916b212bc5aa86971d9a1a6c6db8f5f1b4200745a78201155233a46f0824b0b021c7406e81230bd601d402182c919ae0a9c375875d1d863b5c67a88051ef6101c26083f70ad628247a88b8306163be2057c04907f6235c3e580af07c106f65ab85e915b606f43f78a590f7216bc1f6808f032d06f66ad8b5519f202d43d880a4815f142c601407596b2154c1de853500ea0e92047c7cb09be23ba012c01d169e14dc100801f11c604f40ed8769031e1ad41fa8b5900b2023c5ab85e915b62a0c6438d5b16aa1fbc3d88a49014a009405a8cf8814b18bc5248314811f2d5400e8b4f040204f40ed876911c6063c35a836f08520fd402c80490fde293c3d08025014a160434f871d01ba11b409184bf0bba0ebc44f88a30c65009634a8bb11282303a00fc2b916aa00746f08ce9169e14dc6ab821d1b2e1d541008da1137a323415885191f06023c00f81d11b56122c6728055129a016443c8b5716b20d7c231818f031a1ad40ed876910fa132c2358a9d08fe009402c8b5510f22d3c35a8bd111621a646ba81810fa6158438482331b520882012c9ed12d61c243f383330466000c576802506360cf44e6844480431a0451f401f80b22d5434b8ecd19d200745a785371aae08741588de11b2e1d546d089bd191a14646d58e7d026e04ec057889519ca22640e6879507c201645aa801d1bc233a45a785371aae) (ReplayFast.packedGroup 6 0x7c4ac86b500be00fc0ed802b06de026c3138a29143a02745aa801d003e076c02c8627168a0b4c52485e909d20ae42b4833312b200040a6862f14b61f4c1f4810518aa01840ce83b4813b184c3ea852104b235cc54d409b803a007c5aa806d000e00fc0ed805900562d640c6818f15da0dbc0af8403081a080c16986b5149217a42b4880300a22564694809b00621f5429082590b521614493892d0f7a0e642e08573147a03ac2e181cd14e6298c131842a8137007c015806d0c262d641b78b5512b2200c0a687d314f501be0b38d0b08b607444d48dbb00ba11ac310806e812315343d2406f977229242f48b5516de34a4414809080c31b34372846d02da35f202cc9590b12146c12c402b8c42007c003803f05a601b40c6818f15da2d542b488030666256402c8245006200ac05683990a42364405d806080b3063c5ac86130fb20162030c92d165100fe028806d000e017c00e818d031e2bb435a8a490bd221f415c8b5916aa007c2b48803066625643b480d106de057c01f862d0c4e28b45148a1d168a01bc39687d50a422a9c61e8d73046e2a6c2ac83e90b4e16ac40a8243076a1dc40f78182807f0dbc0f38769031a0ae40c780d50d6a29242f48b55003e15a40368803066601444ac8d6716de046c28380610faa148401f897b12f215cc5118a15168a2a6c2ac8d6d0e5a30f442985a7039e090c0fc886d0ee22fac4c2403f88060dbc2f48b550ad2026c4938b450b4e131c37882910b8a01cc4f1803f00fe20c204dc36f16aa29242f48569039a01cc01f83b500fe06e40cb856d193501863b486b505722d542b489590c2601bc0008061013a25ec04d40d18c4201440368b551492007c5b7850701a2161445740d1949215cc613409b88e601e60b0812e80df2d545a2818f0d6a0ae42b483330c261f640008229029a08dc54d87d307d21b3437282ed08da23fc10989010de6041202fc01d031a0ae40c780d50d6a2d5452485e909d221f45ac801f0ad20ccc4ac846b04660bbc1af84cb08c62e9c03d80e508fe01d44e6876917fe0b4c418890d022a34a40c384230776340c068400785722d645aa801f0ad201b4401833312b204f409f8127026e04ec003801d0276049c09f82b916b22d5400f806d12b2017c5ac818f0c261f6402c405f82ce0e1407c400796ae11ac119821b05de0d7c5d38aed160a035452787e1021a01ec3e98a43146a1b8c53988fb12060bec265819908fe0eb435a81bb175201e400385eb16ce1d9c02f406d86663ae40288ce71b2e2d5400f89591cfa3b3400e8de11df212e415c87ef17a60bfc6d088d31f060a5c0b381e31aae08744de8c231b56323428c84db01e233942b48123003a12e415c88d300a2007c04d801d09720ae4469816703c61da45e9826104b619741998051027e04dc5828deb00de01b414a8b571492342c58c8d77007a01fc042808b069e0c1423f8def10522eca04dc1d11b76053c5aa801f0ad2007425c82b911a6059c0f1876917a609843f789590bd229246858bb900e6008c02e8099048e05240a3809a829f2d5c235845a824700ec5ac8f5d08ea1f445378af514761b8c09182b909720bfc09f81370b6201bc5ab41238e1617e4360852b12be0bbc34e8b571e8e1364402853b0a2103c625c81fb00962d8a04dc7d90fc5026652485e90ae62ecc0e280990b221654107830302c205a40d28596813304142788243153e04ba02ec9590132026c28d862d01e20962028c01f00ba2e7c00f8b5500ba156c0288b5509aa2cf45a2405d8972017206ec7b101af18bc59440c18b2e08dc0bb87148177224455f409f90360d7c10440758bd2292402f405d803a0804025805d1b520f8202ec01f003a14dc100805d013e076c3b481d100ea36a45ac86b516aa02d40578b5706be200c04788830c26000431780dd08da27b412185c90a2a1f4c1fd83ee81632d54441856901fa18bc06e409f803a0804025813b07c2027c5ab801d0276007c29b8201009601740f58b5906be030409f8cf702461abc0eb81e7016a21bc4018b5510f215a44ac8b8f15f62ef46d7850d01fa253c23f87d3178a036c2cb8a9b11ea090c19488db0bc6039c03985c90a522c141e68329003a08040eb81e119ee2d5c1af801f00e61b6c05d80c301620c6c285827d050609e434383a706b630bc0a7842301ad048e06e83e11b010376047886f10062d5443c856901fa253c3b188f111da036c04c85dd151227a40918a4d12a6052c588878708f5036e54d8d2481af05d421d40c18376184c1f08b550d6a200c43c856912b2035c0c785510182035206bc5c90fa620d46a184f901ae2b94579846d11da1d943b389e51692052c2e640d7811e02d44018b5510f215a44ac88351a8613e41218ae515e611b4476851514762794405871902960f944a98bac81ab0ca40ff409f80ba07ac05a8b5510f2007409f801f0ad208045ac853712b217a452487b1013e007429b805d040207ac05a813b0096007c35a818f03760f8456d89ed14920ca4576831b018202b4285817c813f075c67b81e703c22f7464380f7015e046c03988b50652165c1218d770a36093435280d501ba035c06d85b307661bf46d7894f0fa622ac1af809e83ff2bb418d41eb803a04ec00f8201009601d41f183e115da1974061829480bb36a402e41cd96aa1e9414885731202))) (q (q (ReplayFast.packedGroup 6 0x378425d805109d21a6c6d08db70866126c3c884db16aa007c77c8ecd1aae0a6414b8d71191a1c1c23a803100d60804673821d08de042c01d8ee31dca2dcc47f890505ee2ad4641855480d73b3475c8e7d0d0239a46f0869b1b4236dc219849b0f22136c6ab8299052e35c4646870708ea063c0c68d6f1f062d542b484bb1df2075431087691aae17a452386b51cfa2d546b3811b064a11bc085803b1dca1b04464871b00d900c66ab8007003a007c25d805109d201ac0c7818d1ade3e0c25d8eb91df2075401882450c421da47668e7d0d0239a46f0869b1b4236dc219849b0f22136c6ab8299052e35c4646870708ea17a452386b516aa15a425d89591ace046c019832515ae11bc085803b0d82041c3c3837a81372d5c2358ba70136078c16988bb030e18aa04ec09d16ae0d7c616409d800e12ec00e8617149e059c3b4801f1b7607446d68b550ad20ae44ac831f1a16039c02f805d0066052422d846b0131026e15c801d09d2063c0c68d6f1f0636846f08d5705320a5c6b88c8d00aa0c94237408594f6147c53b890911b213fc4d3406f8fde206c53b8a6080db05fc387406b9d9a3ae473e80070d0239a400e8de10d3636846db843309361e4426d8299052e35c4646870708ea063c0c68d6f0d6a0ae477c8b590fde2d5410382010fc6339c1af8f4717160c02018c18f031a35bc7c1803080a3001c00e812709762f4c581813b172604dc09f82b916b22d5400f89590ad200c40b38cf700922d5c0cc4049949e12ec2f48d0b16de046c5dc8507006605240cc845b0ae626442cb841080671fbc5aa89070b2e084c4b5816103161c7c38c8901118629cc531833711ee0842018ce7d0d0239a46f08d570532368414b842509361e4415c84bb16b22d540c2818f1ae21f6464680311d9a3ae473e86811cd237846ab8299052e109424d879109b606146b88c8d0e0e11d477c84bb0fde2d544ac832508de042c019803b1dca231c53d40338d6a0ae425d87ef0f021f8a018c055064a11ba003c01f000e2e7c018801d0066012425c8616809300cc018801f000e2d54042801d016a2d6425c81d1135201640518a9d007a2d5c19a403d8f62165c057403380a2001c01e8085006200cc5ab84b9013900ce5c98127003e2d5401180b512b229243d8802509720122018c01d031e06345ce81850d6a021401e800716aa007c43780b5100615a45ac805112b200cc01881e30072110c12e82d30406016406e8b5706be0ca457684a518b201b407080df08e61c441e0815d0a6a2a3c0358b3e806300cc00e8051010a001c5aa801f016a00c435a886f0bd22b6c3d880af13da1da4037403186522d645ab835f173a1ad45aa8879016a15a44ac82b9066a08cc54e80a501621b3c0188769116201b2019c18f031a1ad400f8007010a00f44018b59027a04fc093813b160a027c05d880314862d54011886f10f217a452480dd13d200942c48adf07ca00cc04d40bb96ae08ac1f080a596ae2e745ac82210fa636bc54e833481372b944a74085807a2d545ac8007003a12e404d81670ed2078c0528051003a12e404d8167000e0ca401e8b55003e15a45ac8959027a04fc09b813b19aa0f8c1f087f315da197404f8d811b5e02ec5aa809f1b0207b40f1876917ba2c6464480f700e6212429484550db616ac07180ed08fe021205dcb57035102960e880a50972007c2f48adb14921ec46ad805d0c5e15cc11b85c71a8209241328d4e814b2d5c1af8c2c810b0d5404240a396aa15a407e8597016100f6028803d16aa24b4457409d827604dc1f080a2807b2d6401e8b5706be12ec616809b91a60ae2045cb550ad2256401f82430d8e2a745728835148a1f4c63385ca80df18bc524856912b2076c16980591a5208dc2b980a1048500f65ac803d00a22d5449688ae8093007c437862f16aa21e452485e90ad200740b38cf716de07a46438049116a046c2cb8243119e05fc35186fd0752253a01dcf5f16b23b3401d895f0d3a13647608ed7027100f65aa80070f62292456d85e90976007c2b4805112b200740378007003a0ca45248adb0bd212ec5aa801f00a2256409f8127026e2e4c09d8cd507c60f84576865d11a6059c67b8bdd190e01cc6bb86db00fe00f4042808b069e0c1423f88a7116e37bc47789b280df01bc0e981d10c2e26a402e8d5b0b2e18bc11b8573042602940a084c680df0ca456d8b550ad2256435a818d11a60b1c1f088ef006201b43b481e3015d01b616980ad12da03844f2400780da200c5aa801f15e212e4003406190ce258202fc11f0226194201fcd4d11f100ae5aa856910062564685845b042611ac48087c31af6206c4bd807d036a2a645a2851b07dd008e5888a730e59001e15c801d16b20ccc003887d00562d5c235823304360bbc1af805f031a008c06a899303c6106c03d820313a1008e0158b5716b2001c1af82b9004601cc5aa801d08d62e9c19982ef043608cc43e801f00da063406a8a4f00f600fc0ed82031752118a02fcb5708d60ae422d403f8d6a2d5405d856901fa18bc5ab8769037a020c1228994805700740038b5916aa007c036802b0c2e264c0f180390d6a0164048803f0c4e20aa01fcb5500b204ac4018959165224b428f8258805701b45aa8a490bd2007400382b916b2007c2b4805112b201bc003801d16b201b4401805116aa) (ReplayFast.packedGroup 6 0x2c4018801d16aa21e425d8b59003e21bc03a8b5706be028c018892d006200cc05a890116b22d54003801f10de01d45ab801d030a0d7c35a887900a21d943b48569149e24d43f78b11161212ec4ac808b016a24040c2818f031a1ad44378b550ad221e43f78959027e04ec5828ac507c2000411b846b151e143447585f10e1d022e4d781db05a62d1c02c871515ca180c24084f512ee18fc3d680c1046e028404540a382ce1da402886af003a2d5443c84bb02ce1da400f886f149e2c445848959125a02ec3f7813f026e04ec56283e11b02028a05dc1d100b209642cb8bc509f20a24510857481631fbc4da407590f224d43f78adb0f621ee43a68573065e23042cb80a10e1100ce25d801d00ea00cc0938616806700c4492807509762d64058807500622d642f48b55003e15a425d800712b2007449682b902ce116c685876908d605ec6d681d11b760164082803281632d5c1af8c2c815f00fc5a38d290c4e2a6a052c8af16a901d603a8031003a14dc5aa892d115d023e5aa856913b23292042c563017101d6018892500ea2d5c2358b5906be023c003801d006212ec5aa801f12b202945ab86b516b21fbc5aa8959010a2864172846b06be2d542b48b11161212ec49682b9066a118c547847f01fa253c4ec862f12020fa41e08ae70ee20bd46c18251130102165ac8b57036e1da4235835f149e1ad45aa856916222c2425d87ef12b2245415c8335113a2a3c4a789d90d9a02144808235078220e410b8771090220fc24e820b12d61122052c9af030a1ad45aa8569097624b415c82d3151e2d1a04dc9d9129e17a45278b550ad22c6408d86590a0e24040e6870f02d2377a03ac08f003a2d5401884bb125a02940188007149e007c5ac807510360dbc61340758ed22d544928907064e0ae448a892d0bd2293c0c286b50ad212ec3f7895901362d5449289070572245449685e9030a1ad42b48b11161212ec3f7895908d6132c54789d900ea18b43138a191bc60b940c5824315a626946878186813702bc3168627144228643178de305ca040c0d083e9118611b436f809b076902be3b482b9124a17a45278b550ad212ec4ac8b6f0236141c019847308da01d422c40a5935e22ba04eca4f0fde2a9448089e50b8a01cc3b289d709e9026e0c9870e80eb24944ec8769064e0ae448a85e9149e1ad45aa856916222c243f7895900ea2dbc08d82350a0e00cc480883915a6343c1e0408f803a063c0c6803109762d645aa801f027e2e4c09d8b05072e1f640478a4f00022d544968ab70f0206cc318890900dd023e5ab846b045a2a3c042c2e9149e061435a8b550ad22c445848925064e253c1738903019623ec039871b0bc6061c041870f0ee210bc0bf819311f902065278ee31dca0d740658a6310c227d46b1406f9bc61cea021c5e9149e2c6408d89d70a0e01cc0e6403b949e1ad45aa856908d608b4547807505d2253c3b288fb0196360c5968a6310c2358a018cb5900762d5c1af84bb185a39f400386811cd200746f0869b1b4212ec02184e91b6e10cc24d879116b200ec5ab835f00621fbc5aa801f12b21ad40c6818f010a05bc29b81e30886020467382d31f06365c14b8d71191a01bc5278a7b0a3e242446c890e810b00740c7818d1cfa001c3408e691bc21a6c6d084bb008613a46db843309361e4443e8b5900762d5c1af80311df22d546ab8299052e35c4646806d1102118c042887b10fe18bc4408d57003a063c0c686b516b22d5c1af8ef909761fbc734801f12b21da40f3808f055a0c9423784711f0610a43e58a1b062634cc61a8321080227b441889e2810b26bc0ed8ce70406087423784711f0610a43e583131a660c8446a406f8d6a2d645ab835f1df21fbc5aa89590fc6111c238846f17f2058c53b8909050a30da036cb59000e007435a835f0fde007c028876905a61f8c15c406b880e0c62028cb5512b223bc527856916b21fbc04782d50a9e143441a871d0b0223cc4f685b50b6e1ca454e8ae515e61f4c56c87cf090214d453188d707961904392404396b200ec5ab801d1df212ec003813d024e04dc09d81991cfa1a047348de11aae0a646d08297084a126c3c88f8316aa12ec5ac81851ae23234192846f08e100ee0038a4700622b6c00e84bb0fde2d5400f89590ad200ec021801d000e12ec01d84e900622d5400f895900a2078c169806a808736b430b816703a236ec18f876917ba017c02e803d0066034c450804280d71ad456d8b5513da29dc4848c3680a31ad45aa85690f72291c56d84bb0fde25646ab85e907da27b40108f831446286c0e3818b186a0b4c0ce40498d6a2b6c4f6818d16aa15a43d887ef12b223bc057890104861da44f282d30a961f8c07983e1048a030201dcb55003e15a400380310f72291c00e84bb16b21fbc4ac813d027e049c09b8b9302763e0c6ab83e107da00840b38cf7009100865aa86970d0239f46d08299052e37841928c230f2239a44de8c8d1826344c56d8ef90d6a061423789ed02162b8c010832d153a07b44808b60806312ec5ac8051013a39f400386811cd200746f084bb00a213a434d8da11b6e10cc24d879116aa007c2b482b912b21ad404d801d031e06346b786b50976014427482b90fde2d5400f89590062078c169806f010a1f8a018c007003a063c0c68d6f1f063ae473e86811cd2)) (q (ReplayFast.packedGroup 6 0xc6c20281510f7a01fc422403b949e1ad45aa80230ad2078c3f78959008e16142ac809107d22724497810509fa2d1c2858afd12722b944ab85c1165a06440bf88fd16cd00ce52782b9173a1ad45aa801f0ad22d643f7895916ae0d7c2358a8f007a1b345a388bb030e218c015c9170ba1008600e80030972049c30b8031031e06346b78450800700840038b55000621e405884b90075000e0108007149e1fbc01588630a1220cc489801f000e00845aa802b0a2a1fbc43183ef0f92293c284883307da08d44ac82e514c6000c0188b590972007400f80330a2a2d5401187ef12b2059c49c893312ca2d5400f801d0572245c12c81d1027a04fc0bd809f08d6123c02e402b96aa007c0108051111a2db401984b90006007c0108b59003a116c2358b570056059a028c4b90075011e3f7890701ad00ee00e80210006007c5aa856916b2256401d8003003a00840b38b5916aa007c4838033057200aa01dcb5706be01f407e8033007e0744025813b033100ce35886af0b2e18bc28d85d68007007c5aa80210046001c0188b590fde1ad40c2803b16ae0d7c001827510f202c405a897f00a224043b2803315ca12045b5403396aa21e42b4895901fa1f9c38785f11535000e5ac803b16ae0d7c0038185173a1ad45aa801f0ad2008452787ef12b211ac01980030a2a0b9443183ed0a1229f41f78235106624ec49c8933029601545b688d9008e1c3c2a9806480ab298c5ab846b16b20d7c35a8b5500460ae402e403380622d6400387ef00422d5402a8891111a18bc5b6801d173a00ec5ab846b06be2a3c0198ecd0d0239f47348de10d36355c14c81851b6e114c24d87911b420a5c6b88c8d1826344c75c870708ea3d240c7818d0d6a007c2b48927122621f45628d6d064a11bc0858ec11dae128c1c3806d00ce0292036cf83129601c40bb8cf50e1e1c6c36040658c0619aa02ecb550ad22a3c174894f0e221dc46c140558076008401ecb5708d62d641af8b9d030a1ad45aa801f05722a3c3c0808e806700ec5ab846b16b20d7c0c28007031e06345ce86b5003e2d540108023149e00c43f7813d027e04ec5578b0514860e5c1168a8f00662d5444882e90ad20c9c493891305ce2b146b6807302e205dc0418acf0e1e1d943b3871b0b9e360c2e88c1080672c1409e8b550ad22564193894f0d9a00cc5b8403b8042001c5aa801f007621bc03a403b807617a435a801f16aa00840118007149e1fbc4ac801d007a145417288630a1220cc48b8939126609640a581db0ed2084c22f8650807b2d5400f8021007a224444680b8807b007401d887d064e0ae42f4802116aa063c0c68b9d030a1ad400f80230ad2293c0188b590fde2564483805508520dbc3e58d33063600f415c833508d60aec200839d106201ec174403d807a18b43138a1d0c5e28a454d8de307d20ed44e4892f12c624e40ce8771165900f619382b9003a17a45ce86b5003e2d540118569000e1fbc4ac805d173a061435a87ef16aa25643b4803d149217a43b480651452285408d818a80cb1da42f485c502c229246bd8103143a0f5202ec1d5135e0b4c021820300b200fc3b2876715ca11b4547809d08d2119448b893318aa2d9c1288a6301d6054c6e287a480ab00c4228404988da1b9a01ec46d013500ee76680070d0239f4734801d1bc21a6c6ab8299030a36dc229849b0f22368414b8d71191a304c6898eb90e0e11d40108b55031e06345ce86b5003e008c52780311ebe2d643f7813d027e2e4c09d81bb155e2c147c18a43013e0e5c4bd897915360c941938ac508de34845a2810b127224cc0218ec100760d742178ed7193e3d1c4fe8134804312e45ac802116ae0d7c616802116ae2d540328e7d000e1a04734801d1bc2355c14c8da1052e109424d8791097206140c6818f1ae2323401e801d1bc2355c14c8da1052e06146b88c8d031a00840038b551cfa1a04734842509361e4425c813d02763e0c1f0832508de015201ec06d11020c9423780551f0635ba010c06516aa007c2b4801d0972293c01887ef12b22b6c3d885e9007a019400387ef0bd22d6456d8d5d0f7202c45aa801f0ad2007425c8a4f1aae256435a8185031a063c4f68049003a2d5400f85690972355c4ac813d1f060082024c049110221fc0108f830f960c4c4a082cf0ba6305c05083ae807b059c3b48d5b011618bc0e8805d0ae608dc2cb803d098e05041094065897200c45ac8065006206340c78d6f08a10196051801d0972059c3b48b55003e15a452789590bd2019408d86231b5a36ec02f4065803a12e40b382b91a162ee42f4876916aa007c2b48a4f0fde25640328149011636b40e88dbb00ba02641af8c2c80cb007425c82b91a1617a40b38769149e1fbc5aa801f12b2241c22d846b00ca2d5400f8569027a04fc04f8b6f00fa141c0da80d880cb07446dd805d0b2e019420840a396ae0d7c616408b827a04fc5b785071465019640d87e2806704fc5828a4300ca0b9c1748073120623ec681842f0d3100c600387ef16aa007c4ac801d0066022c29b8443040e15a401882e510c6044c50288d680632d645aa8007006600c449a887909760074045812709d2110c103801f00b2185c35a888301462d5c1af8b111612023c5728a4f00a21d9432784f481471fbc56d8a470f72222c2b988c101e6174a045c0070066) (ReplayFast.packedGroup 6 0xb9c1f4862e80ab001c59e8b5515ea007c2b48003003a35ac60584bb12a2184c0e8870b1b7608042fc803d111a2d144888923056610b44e3889116da18bc4e1848d147101463008ace807b2d542b48951007901262358007167a2d5457a801f0ad2000c6b58c0b066608cc0288001057e0dac12982ef1b0a08fc35a856518220a3c317804880a311ac5aa801f0ad212ec001801d1ad6254400386130c3a07446dd836d0402361415e803c8093036c295403d886e2a6c01e403388d6293c5aa800715ea007c2b48003003a35ac5888b090666187411982ef06d6094c11f8d8518221ad414780ca802f001c00f80031ad612ec0198015002e00fc003896f149e04f409f82c2807f35ac59e8b5512e62a6c2f48a4f15ea15a425d8951124a32444ec803d1b760b4c35a876901de0a3c2ac824310020404269403d96aa2bd448c8ad0806717a40038b5512e6293c57a801f003a184c0b380ef048e22443588b05007a0742003c4b9000d00ae3b8878716cd008e0288b56800f0074011804903a20804103802b000e007c4378b550ad2254430b8167007e008c5ac835f00fa0074011816703ce01240e881f5040608040fd820716aa007c2b48007005621e44a8800316b210c43858ba1129e180c3e988f5177e0f141e1832b01be243419d8aff06b60abc3fc8a4f126a235c4bb8033119e315a01fcb5715b617a4524803f00a325e43b640498056001c011813f024e04dc5c9813b00a204ec09b802316b20d7c3628b59004604dc09d835f00920f846c0405196ae29245ab85e916aa21e400f801d07c2059c67b8d4117ba321c40d8d81129e27640aa4049826e04ec1f0801d0046059c0f081e71726049c67b802b16aa007c2b4800712a22e843e9887913b2253c286813f10de000c5ac84310ff2293c2688049055a0f7c3d085e3032a1abc32c8507046e10f40bf81a715a22abc3c38b0905e101265ac835f0652095418d8341067624341df847910620a946f340478ad601aa01fc62f16ae29242f4876916de233c2cb857300f100ae00e802302ce078c3b482b9003e2d54003895116b215a40158891111a249c22d847308d62d5c5dc803f004600740b38b590572001c015845b08d62d5c4928921027a04fc64486671acd00fe6d68dbb0c5e13c458c8ce1025d00ae00f801d0046011c6dd8b591b5a07442748b550ad2059c0f187690572001c4a887f9149e00ac00e802302ce078c5ac8003008e293c0e88203003e36ec6d684e916aa15a40f081e70ed20ae4003895108620954550833b00a209241bb81110dba01f42f5870b1a0e017c3e9803f07761ac457d890d07a22d5c36b867512f20122028ca03003a059c0f18a4f0ed20ae45bf861d048e2d5c685802110521ebc3178b6e805700ac1af8c2c80572d5c18f8d0b00be01440158411103601f2028c6b10d5e00843d7862f046e141c5b740498c5e175a023cb55003e0074011816703c60ae4003895116b204fc09b813b01f20662019c20716aa15a45d0850d007e061c48585d08047008c5ab803316b2000c3124043973217ec5a2403b83621bea019c2b900462d5c235800716aa007c5d38a4f16aa06142b486b5156e1e0443a8b99117617ec6f8873a804700cc5ac8a470046000c0038b550076007c44886e9124a249c48982350ff6348460b8970807b08041038b550ad22544057403b8006063c0c68c91000e2d5400f87810075008e00186130e96001c0c68003031e00cc3698613048a291c3fc8b55003e06142b486b512a223a464882d70a16008c448888d124a249c4898b450ae618bc51e861b14d610e405081f1102a19c448082430e2216b45728af31489008e001801d0046184c47482d70a1600f40ed876908ed00f6001818f031a32440038b55003e081c01dc907010900ae1038b550ad22544683803f168e061c45d890b005500ce5ac818d031e000c5bf4023831e2c145ac813b031a000c47483e100762d64001818f160a1ba411a818d000e2d545248023112224944898921155e2dfc60b402394922d64001818f160a1ba411a800116aa007c2b486b5000e254401987f9004621bc56d89350f762e944f687fb182e010412180a1046d008e00e81851b42049c6ab8299052e35c434d8db7086637846468389006639a44ad813f027a335c192846f1ce2282c5cb80070ff22d545ac8003031e2c143748235031a04ec1f088e9047a1f647c181bb17261ad42188f5f1d9a007c75c8c9106c2089419388b919ce3d1c02184750eca1d9c011808112be0e1c01e89f713fa12045b38933052500f63d1840b06ae0fdc2a08f7b100a33d476b8ec118921bac15380e91906016c54e89d880772d5c5a0403396b2000c0c7818d16fd00c67a389c080432ecc6638592800f35ac001c01f16aa22f40108b55006600745ac8b6d000e2d5c1af846b08b2120c001801f0ad22a740f1812708860b4c02c8ad10bf62d12003c00700622d545ac8003004200cc5238b6d111a224400e81e30a6e1fbc00f89590972264c42089271226059c103805904b235b435a85730ad214542f0803b0be205cc46185c70e3a232c278836f009100ee35a81910702230a019c01d0006049c01984b90c2d00ce0038003004200c415c801f064e00745ce844303f62d5402c8203040e049c43e81e30a6e2d64019803b08520dbc5d782b71a66)))) (q (q (ReplayFast.packedGroup 6 0x14cc250407980f235fa0afc5090d1e25140af417b8eea1ab4404858d0b1e18d46a282cd013a197c1374175929a04bc5988a710ff22d74292888d06b214f20b9c4b702ce053c5e6416b8d762d3c6748aa902d505c652c8ab70c3e141c5a78b6f112905be5ad818519bd052e07f814a82a3291c0f1896f18ca054209ecb5b072e11ac06c8ba70279026652387f915b60262083c95f0d3a20143d480f306ae0fdc00386bb020e27020a8c00314e225bc3008caf12e62bd45a781d302a203fc35a8498820f2e0c63a8106813324d43dc809882d736dc6b48d570c1505a66758de10ade3684472416783c604cc29c80ff1211058e2fa8b990f0215a443a807c82bf142469f415d95b624d43dc8d3082ab2d3c5548ce91bc21e220a9c78105f1046e3108a710235054631c829e829f32bc5a78af50c0215840488ab31a29052e48481d2828f2d6c4528d59052a0b040d68bbc807b1fb41c68781156e147c2bd87c9007a30020a0cceb1ad2355c35d8cd3158500466ab82990a2e15bc00888e4827f2784470413d8d6a024209dc14d0e69041e3758106822b39f444c811482732704045c08b1e9104de3d5840e826b148c6ce403f8d3a176c01f410f9d9a005a042c95f010a1a5c087401781be021476b83928027004c0c68016825f25344be41158d0203b2085ce7d18e60452065ce7d01961a04085412b86ae2c8415141278c1235fa091c0f3000e0c62077c0e917de03ba038ce7d00e104865ab8f490239047e39789eb0c310476293853f01e60d5c1fb80f9000e12bc7ae89c0823713cc5e582de820f18246bf8ed6820b304c4ea8dd501e204145c58eb90f461a5c08340fb825a03ea082cc71021a021408241158d023752088c68101bd00fe26c803e821f3ae463841019eee0402021cb4f0f022544235835f1602043c48482b9066a2e9c0218d52821f2d3c3c0856908b601f415e8b990bea3522086cecd01dd042e6a58030820b2e2c3d1810481ef304c667895f070e1e8c079835707ee03e4402869d19ea3be476b8b1f18e237841a240498f4633d4024403f8f5200fa018c0f7199e257c34e84d918e631c476b8b830bb61ea4079835707ee03e40188006820f257c082c0f30d3a0d5c40280f907ed028e76b84a30d3a201402f80f306ae0fdc07c8007156a028c4e040cf819e0e547398308809b1ab402641039efa101a003cf7d000d04067be856a81fb3dec20340f99ef6001a07bce73141503ce7c1840a81e3344c23a40ef8f2611d2076cd130f2903ae3c9879481d31e4c3cb40e598f21a22071c6ed161d03863768ec281bf321476140dd8556019a04ecca3013900360068b4e811f1ab4047402180422d5a06dc83716b5005e00b8b5a81b306645ad40a5896e029206bc7751a09035625c832280a301445a8401f803e2d3a004cb11001103466f98b54804b293401240cb87121462004ca75001103065aa894d110a311c12187c90177165c04840b99a16039a035c18d031e2bb403540479ebe3d4c7b38f7d0e82011a052c36f014902c64d1899d146d02be766828c814b095c55d40a396e62e0a050c3430b49027e5ab835f08d606340c78613072e2ab4116809e813b18c404e409f87622e2204ec5730431016e40785d48063016c018409b867607ca04cc11d06a5024e54f80528123158438e8b60811f2bd430087750e2d022e02d8f46810b19a42514083949e0b0a03fc33d00fd02066f086ea80ff0c7418d40759ad201d203dc6351482299445f40798d76124a03acd570d7633ea038c6051d8101b653b8621137501ae25c8ccc80cf39f42f3406598762d3a02fc4ad0f5214ec7af405d883a0ffa02dc4af170d01663008a790a3e1e04242405584fe332a028c71d02d22792025cd87112612cc3538d2c8007000c5ad4049900a00fe7c1859a807b2a6c6f1403388ce0de2012cb090049007e4a88bc2803b292468b40118d762fe2007c765085e1204127400d8aba37b2003cf830a81000e0038003173e007a001c01d002206140fd800d000635ac00387f9149e003c25c81d080572d544468436802f11ac65d4011803e2d546578006801f04f409f8872801b0034008800d000635ac6058b111612291c007401196ae11ac5aa8007003a12ec0f181d915ea007c2b481270a6e000c6b589510c2e110c16986b515a223e42ff803d16da248c5a28105048a240430a87c7045a304447f82e8801f001c5aa8973003a12ec0f181d915ea007c2b481270a6e254430b82d30d6a2b443f485ff0552296c01e810512222d1448088cf0f6a20ea006c01d000e00340c2816b097613a40fd804b0276188465b8a4f058500360018d6b18162c2400f8b55000e15a457a8b3d002e0034122800f027600445a2843709c227645278a9b046e378c2cb832707d20a3c12185090056007c001803f000d00ae5ab846b057215a44a88b2b05d621dc090810f03ca240c01585b2802f001c59e8b5515ea007c2b48003003a35ac6058951149e005c5ab846b0092005c5ab813f026e2e4c1cb8033026e0e5c23584bb000635ac0038b55003e249448a87f701261f4c6cd8b050d963372024c04900aa000415f836b045a2a6c6c286b500a2081c10088f9007a041433b8b45122206fa028cb550ad22bd41478d6b167a2a6c6058059168a244402882b280b30ba45278b1116122d5427083270196) (q (ReplayFast.packedGroup 6 0x60c6db80270d6a0d8c1c485191b42011c47280751d7232f46a5851712be005c5ab846b174e024461a402780062d6c3f78a7716b2003c0c18b5517a6004c15c8aa10022009c4d482b9064e188452481870bd202e40e88073017e35da013cb571859005e00180131552005c01e8ce8801f2d545ad8bd300120c9c15c8a250c4229dc5ac836f02de009c35a852d01222a74572846d001d009e0018b5900222d6c0b78b5517a6004c15c8aa10fde0c9c3108a77137626a46158b57149205ec0e880bf0bd2065c05c401394ee2d3c33f805080232d640088b5b00622d54001862114ee26ec19382b90fde008c5128183008e2f4c013804d16ae004c09e8c34809b000c3108a7713760ae41938b55144a292456d804d15b60c9c5aa82b9144a1fbc001862114ee26ec3c0851f187a207c363854f13da05e45ee86b505ba115a026cb4f009a1ad44f68c34809b011c18b8b55144a115c6c082e30fce35dc45380bf19ee2fc2023cb5501a202d45c7846d0486056c36340318006188453b89bb16aa1b04766869b16b600447af8b591cfa35a46ab8299199604dc3d586bb1d720c9c15c87ef0046368451281831b6e35c44728d1f071214646a58047169e33a45548cd318ea32f428b895f00623b34001862114ee26ec5aa86c11d7235a46ab829919961eac5ac801116b6008c6b8869b1b4236dc4728d1f0d76011c6748cd318ea32f428b895f169e04dc1c485191a961fbc0c182b9064e3d7c0268ecd0006188453b89bb16aa1b0475c8d691aae0a6466587ab16b200445ad80231ae21a6c6d08db711ca347c35d804719d2334c63a8cbd0a2e257c5a78aa9026e0e2428c8d4b0fde060c19382b9144a3d7c00b8b57185a0cd435a8a9d0122293c1218bf7124a062a026cef911a61974684869d08ae30b41a384d908ca2d5c7a388050f5203cc1ab83f701f2167c4ff8981006d00c67348681009a27546f08c710dd63b5c3ae8cf50e6e13641c88121002e3be401840178d36000c6ab82991996239435d8d6919a631d465e8e7d030e378466b839501ba01c439f873719ea0e4426c85db0f5203cc095801707ed011e75c80031ad2355c14c8ccb0f562d640118d71026e1a6c6d08db711ca347c1c485191a9629dc3f78183064e0ae45128f5f1cfa00f477c8047007a3be400187ef064e0ae451287810c4229dc28f881f1d7235a46ab829919961eac5ac80231ae204dc34d8da11b6e239468f81831ebe234c6c08c2d01222d5c3568de10ade01d437580ca808f39a4383868112be1a7426c804d1bc215bc4ea8c711dae2e0c01f808b0bbe041a01ec05900da2d5a011ca7716021fbc0c1401781f204e4003401194ee05140a18b5b07c20ff45aa89ef0022050c0a28b5b07c20ff45aa89ef0006188453b8b59034226ec00b8a77027a30d200bc003028605145ad83e10fde2d640d0862114ee26ec5aa83fd07c62d5c0bd8de11ad2355c14c8ccb0f5635c409b8db70d76335c2ef8ac31bba0e2428c8329063618c4028833d068e2aa47a386c11d9a1a6c1fc8f5f1cfa368403a8cbd1132045400b83f9194e008c3e9814d1b79008e1fc8ca701861f4c14a813a802f33a4249810b12be0e1c639802300ce3ae4088873f0e6e33d41c8880513821ea4081812b07ee14b4080824b1ee23dcc2cf83d907ae260401b40119cd230dc5ea80030c4229dc4dd8b550d823b343408e7d000635a46ab829919961eac5ac81a11ae204dc3c587911b6e29dc310803d19d2050435d8ddd182603b434689bb0d361fbc7af813d1b422d5c7a3807502f6057465e8cd71bc2055475c89d500f2004439f8017010a136440287a9008d01360e58d81009905ee5248b1f02f5011e6748de102aa1cdc1c880470d020e3a0d0cb5b030a376a0cec2b914ee14b438e80910e262a3c2fd846500a2077c03f854283270244296417d8d6a01da094c327057204a4512885880a32d3c45781910a3e24ac6b9400f89ce2d5c2f4871d00a2056c4f28213032a05840c98767001d056e38e815b13c9057e50b817d05f1006e31c8a13028605141f0836f097a097c3068bc90ed21d8400d815f049a0be41208207044636f467b415f8a5a090c503815e833306543cf419780e635da0cac0731b49064e52986910cad06466648b4e80c30184480418b8f862a320c3c7750d5a2c7c52481871011030624380c080670ce420b84a70065061e58f858f0b1a2e320b2cb1f101234bc1b441258072078c09681310741039e53b859d17c20492036c95100061e0400485e90c4218c465381b302ca147c03681530d061f241218b0910422a6c5558de309da291431b8ad30c8a039a0b6c6210d162d2c6b38be281a32534626409d8b5202740bc402b8c421e04538860115ea2cf4015811b07ba183c2cb8b4513b21c5a02cc0030a3e29dc33f8955100606cc653878116b6188402c806d090a207c3418b5912020d7c5aa87c91536378c55588db09da05b432086470c8a2fdc073872909861bfc0688afa81f70ddc07d418390360d7c5308b5682ff316c622402396ae000c036894d0c422d6c25b8879004601f429c87e705f2314c0bec20719ed03465b6894e804b2d643c2812f01a210d2011cb5715b617a4524802300da29dc310802510061ad40be868b0bea2d24342854b0d5105f65ab86b513d227b412187b70bb216bc0e489f913e6) (ReplayFast.packedGroup 6 0x157c2cc818080232d3c3bd8064801f1fbc53b857f1881001e5aa8003000e23846e086211356003c0088b5b003629a400e8b4f068600845388d6509e6081c290817d19ed00860078003000e00444708dc10c4226ac5ad801b003a2d3c1a1814b0e3609345ac835f079630b435a818d031e24240e18a77033614840508b2501922d8454e89cb022e04640468086803b17d408d8b9916b22a7419a401b830a22540eb8b4f035e06ac08d8b5906be0f2c4e5401196aa001c345801116b6003c00e88e9030a293c5348507003617d438d87130f022d3c671401d96aa001c6e086211356075c1038a4f14d21a2c008850700362d6c2fa871b0e2622545a78003000e37045ab816d14fa18844d581d7027e2d64345801116b62384500800f0a0e120c0d589cb076e206c3e983271982065400b8abf00b5006e5ab86b10da2165c2b98a9e801f2d5400180070d160044310815f13560be407f800f0bea293c28581530fde081c4708a77033614845ad86bb169e2aa46ab8d6919ae37046f08ce919da0a6466587ab0bbe03946468e7d113215f46d081851b6e124c08580670f061ad409b83890a3229a43b287670e36178c00d8003000e1a2c008862102be26ac17c80ff001e0934527850b02a6238402b8b5b0d762d3c5548d571ad2335c6e08de119d233b414c8ccb0f56177c0728c8d1cfa22642be8da1030a36dc249810b019e1a0403380df031e2f6c35a813707121464194803715da00cc0ca80ad008a09040ab83e71d9a2d2411780e912be3b5c23989a107260eac7a484d90812104c08e8b831df20ae4550802508c6132200dce690036047c3e88077090230c200dcb4f15521aec2be8cd7030a36dc6748da1019e1a0406f84ef09462f6c05480bd09ca2d647af801b030a015c5a786b5049a05146de83e1044e0ecc27180b3089601cc5b0846d1691006e566899b1e92006c34b80ef070e012200dc0cf01be13bc2518eb9021e043405784d90239003e00380031b8237846b48d570532332c3d586bb19ae177c0728c8d1cfa18840a98b4f155233a4676889911c226ac17c80ff0f06057c35a8681026e0e2428c868b0022141c53487650ece1c6c2be8b571e8e04fc4e989f5140227ec5968b5b090206146db816b1b42019c639810b01be003c0018621000e057c345801116b62d5c09f8b5913560be407f8153169e1ad43f78a770a16238406980bd06520e2c5aa899909ba006c035400f9cd213bc2518b5516b629dc3108b5914be3d7c3f78a4f009625240748cf510b20e1c25688050fa61f2407e805306ae159c1fb8b6101f22a741f983be800f003c0038a4f0042000c5388b550c4200ac5ad8b4f0572338c13588e9003a28e45ab846b05b100866608b5a8023293c3644007801e001c6608b5a800f2d640078b5b00222d3c67188e9000e0d7c6164007800635a46ab829919961eac35d801119d2334c072813716b6003c5a780d51cd21e2c5548b55149e214436080211ebe1a6c7668b571e8e061c66b8de11b4233b464683950f1a0ee430480eb01c6257c1c3800700422d5c0c38b5b16b22d540b88022800f36dc1bf80e11dae33d440287a901e60d5c1fb80f9000e2b8c4e0815d1b460e42008cb5b0ff2293c0108b5916aa003c3108ab700222494448801710462ca46718b5711d230b2008cb5b0572293c5ac8b550022123c1af846b151e276439d80910d6a30b2008cc391bc2000c55b8b5b05722d5452788510d8200847af8b590d363b340078d691aae0a6466587ab0d762d5c7a386310bd236842ef89bd026a308c646878d004636dc0138eb9006231d46a586eb0022338c06a88e91cd2116c45c812712be3b5c1c38cf5100a1ea4079835707ee03e4571803d1bc500465ab863100222d5201ec979132100c62c2892d1719009e5ab886f180d008e5ab85e90c620ae43fc8a4f1602061440d82771a16116c6bd8991125a01ba010cb5916b6003c1358b55064e330435b801716aa0c9c007826b16b61adc5a785690f022d646608a4f10a2008461583350d6a2a741e089d90ced00860078b5b19820c9c13586b716aa2d5c3188010802f025c4488927111a010c0298b568023241c0c8400f801e000c53b862116aa2d6c00886b5030a26ec57a80910fde090c5aa801709ee2534662401796aa2bd43e88a77109e128454c851d0392159c29284ce80232d6c0078b550fa229dc310832705721fbc5128af1109e128451d8b4f0a3a2cf457a8159168a2f4c210885d0b9e1584047829d03a20ff42d88cd90105003e5aa80030c4229dc4dd8b5b00222d6419382b90fde289400780210046060c01380031ad2355c14c8ccb0f562d645ad80110c4229dc4dd832716aa0ae4512800f0042008c6b88db70fde060c3608ecd0d363d7c09b86bb0bd2368402688e51d72347c1c485191a9600c435a818d031e2bb43838c3712be024400b846d0bbe01d477c816101ea032c3af80808063000c3108a7713762d545ad8b5900220c9c15c8a25001e00843f78183004629844bc89a900fa2c6461b85070175009e5ab846b174e30b435a80911869008615c8b5514ee18841b7827104e605bc3098c37135201f404886b115f630ac0108b570346029c58c400f864e2d545ad82b9144a1fbc001862114ee26ec3608ecd0d363d7c5ac8d691aae0a6466581370f562f4c0078c1d0046))) (q (q (ReplayFast.packedGroup 6 0x13146a980290f66109a00ac21f005e2a1c02785210b0a02743de401396b60ae455084f7001632445a78cc1000e00e40528a0300622d7c5bd401196ae291c2b98092801b2d6c15c8b571a16001c06b8621148e002c66087f916aa00241938b4f012e005c0928ca90062354c00f847d083237bc57282770db22454584800d1021003e15c818504d2003c2fe8015028d003e0c28cc10ff2188466d8b5718122d642418def1b69002e5ad82b90fde000c005863516b629dc00381e316aa003c5ba8cff169e06140fe8a7f025a04c4009400f96aa003c3f78003001618d45ad8a77000e078c1938c1f144a006c00881fd0d5a039c61b80c50e3a1584048808f153a2d642658a5f16ae3604236818d031e1f2c33785a30eae1cf44bc829115461b0c0ca8c4e802318d453b8b4f002231dc1c680690b0e34642c181770921006e1938a2516b61fbc005863514ee001c099812d0262072c00986ad186e024454e8c68802718d453b801318fa168c1cd8dee80272d5c2478b5915e21ffc06d400f80162c7c5aa894d000618d43f78a7702122d6c00381e3001e2c7c31a8a770266072c5188c8916ae30b2007c1fd0d5a1dd4073800f16ae11ac5d38023124e317c3c7400f94ee1dd4356863102c9002e3108b5b05722d6c53b8b55004a004c5aa87ef003a2d6c53b8007064e289400d802100161ad40c6818f121235bc61b814f0e3a22ec2b08b59153a2bcc572846d11b223242658d9910b22d5c4b4885f10c232240a4819f1545002e0108de1003a36dc34d80031ad236841838b69191a002c1c4851916b6004c60f87ef16aa273c3408ecd14ee39f400381e30a722ba40eb8c6908ae30b404a834d08d22d5c7a38e6919122fa46368f5f001e37846b48da1060e2da464688ad1df2342406381f719d20dcc019400f969e147c0b1800f0d8235a4005830716d20e2428c8e7d182603b45a78ce709f616e46758bfb05ba23944ff8eb901ed00866f0801d1b6e1a6c0018d691b420c1c5b48c8d00160e2428c8b55064e28943f789cf0d02004c77c8ecd16b639f400381e3040e1e0406b80ff145e2d3c67486b5031a234c09881691cd222644ea8dd501e2009c34080851552368400e869b1b6e3784001802101be1d742f786ea8037378400e8db70d36000c6b48da1060e2da4646800b0712146400988ad16b6307c3408ef91d9a2d543f78a771cfa001c0f1801b1bc200746db869b000635a46d0830716d2323400583890a322d541938a250fde273c34080131df23b345ad8e7d000e078c103878101ae03fc5178b4f19d21ad40c688d3026205a4734889913aa375407880270d0202145548da1003a1a6c6db8de10006008406f875d0dd6335c4ae401b8fc61ad45c7853915d2075c22b8c2d003608141a6846916ae3d1c68480c703ee39a45f48c6d19d20dcc7af803382d20412013cb571e9211ac547809109ca04147ae809f1ebd008653b8c6d1ebe1a7426c8327139e00740038ed7004202f44e980a3007e3d1c5c180b1006a1f02010cbe914ee30dc360813d17063d1c29389c100be048a009cb5516b629dc0108027124a00943f7801d16b629dc0098c8916ae11ac6168a8f0d6a24240c94013929a000c00e80130fde2d6c53b8007026630a45178baf02ce05cc15b81df0d6a081403f852d16b2067445d83ff151e119420e402796aa2d6c53b80250d020084001801d16aa004c02a82b11bc236dc34d8d690f562da464685190fde25340738ecd16b629dc73e800703c6009c01980270042000c00e8b55002601541588de11b6e1a6c6b487ab16d2323428c87ef16b6001c0f186b50c2e2ba40eb8131006e1ad422b8b8f0d022d544a680e700aa004c766869b1b6e29dc73e80010b2e04bc28e8b591ebe15fc5e086c101a211ac0a6898f1d7236845ab8f471cd227fc6a588e501ee322201bc21f005500ce14380230a5a1b0454e8af517ae360438e8b591ebe1c3423784cb1b4217ec08a8b571e8e2394644890702ba24b44c78eb91bc627fc4ba851d0a02209c07b402b864e0a5405b8ab8804f008400187ef003a2d544a680e700262d6c53b8007026630a45178baf02ce05cc0ef86b5040a2d640118a8f056e11940ce807f00b9008e5aa8287129a0244060402180061fbc00e8b55129a039c0048b5b14ee001c0f182070f02035c07f8a2f02fe316c35a8131004224944488d1d19122fdc5ab846b155a05d45258a8f16b201845b0844b004500865ad8b5514ee009400e8b55000e081c5178b5b000605fc62d80d70d6a063401081e301fe04c45f087810fde25340738a77064e009c2358aad045a2a3c0488885048619dc5b0844b0ace00ac53b80b11912204c4b4892d032a147446d402b9712008c5ac87d10c51009e19386811bc200746db869b000635a402a87ab16d2323473e8b5b000e035c237889916aa004c15885191d9a39a44ea8dd501e2081c6d088e50d6a28bc4a680e714ee078c5ab8f47191231b448a8f5f131e27fc3e080f71d7213342de8adb02ba0662012c81b162d008e116846b17120224252847f082a0eb4066830d0fb500865768007007225343f78b5b14ee078c3f082290fa636640948865104a0a2c51a8a3716ae24b42b9854d168500765ad8007196a061466d82690c422ba43f78b5507c22d3c53b8af116b2120c634401b969e147c5aa8959103e) (ReplayFast.packedGroup 5 0x26e455e80168013002c5ac800516b611ac00188e908b5000e5ad846b001a002c6608327000600045508ba316aa13dc5a78db919fe2e9c2c5847c800b2d640058b5b198200343fc80010d5a2c7c1938635000e078c5ab8a470c62208c0048913124e003c474826d04ce10645aa8a9d19fe2d1400b80910a0a00644c78243000a1ed41208c8101f60e7a007c00b16b633041938ba316aa005a004c00b16b633040008b1f16ae00241358db28013002c5ad8cc1001a1fe40008b1f0c6a291c41183cf064e000c5508ba316aa13dc5a78db919fe00242c5892f08fa1d6c5728d8116ce005403d400d8002002c5ad8cc1163e06140068b5b030a00040058cc1163e18d400381e315222d5c252846b05b21acc135813306ca107c55081dd08c2026a006cb590906123c5ab87f91bde05bc2bc40038eea00065ad800b1982002c5ad800311d2338c5aa8001000e003c00881e3169e32bc3c08b5900260cd2001c011001e2d5400380030c42185c57481310019004e49a8b5510f22a745a780970ad22e644378951129e17d42fd83df046e144c48581130f5a16a441785bf18b1003606b80d9001900460038b5b001e2d5400081e30006061465a862103ae2edc5de8b4f040e120c5ac87d105e625643f78af7031217dc2af83fa801f2d6c005801111d2063c0c6800f00022d5c56d8b55000e078c1938cc1192221e40ae89350ff205443dc8a47169e025c6408b590f0215a44b6890900262c74462401196b6001c0f18bb7001e00045ab8b5500160c9c66089350ff21ee4523815119022d6422d82e30155003e5ad81850c42001c66d81e309d62d5c0008b55001633040ae87f918122d6424181251bde0262000cb5516b6002c003832705723304007800108d62e9c008818d031e23a46488aa1169e32bc5cc8b590c060d7c1b0801716be087c683894f005a2a1c3e982fd05362632008cb5b000211ac001800700162d5400782b90c42035c22d800d985a2d6440d8a71029e1bba000c00700162d6c5aa800f19820ae419381e316ae18c43fc8a4702a22d64006818d031e23a46488aa1169e025c00b84f70f0215a44848013002a00c400f86110a422ac430980010dd21afc6f18235157e090c0ca8041038206e401d400d800e002c5ad8b55001e33045ab815116b20ae40f18ae903ae035c685800d050e1ac4008809700563242006cb5b000e002c5aa800f19822d5c0a88b5903c6075c57486170a7200340158c90802b2d6c005818d031e32445a78781121215a415c88e9154213dc6608097064e001c0f18133002a2d641b78b4f0f0224242b480970d6a18c40008371044a018c35f8a9b07d2)) (q (ReplayFast.packedGroup 1 0x2c7c00686ad0ff200145488a7116ae11ac001826b11d2347422b40039746000c5aa8b4f012e143a002cb550012002c5ac800506c22d6c2358cc1000e) (ReplayFast.packedGroup 0 0xb51169a000425c8b5a80032d6c15c80010c6a2d6c00583271982))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408000000a0000080a0001000000000000000086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408000000a0000080a0001000000000000000086000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408000000a0000080a0001000000000000000086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 156, 173, 175, 183, 205, 207, 235, 242] 0x408000000a0000080a0001000000000000000086000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)

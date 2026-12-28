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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125e08a83b4892b1a84353844689270a842ee86270ba912365aa87cd11bd076e0ed8b9d03a9121e5838ac514ba2cb2242c72b08bd12063b2876716cd11de4298bff10ad11d65658acf05cd11b64c5898d052d117e431885d0535117625b818d0286074222dc80914de213a22cc50910c620d222bcb5511ce23946008afb16b20d7c23044559286253c5b3444791de111a227c93712622d9a226c3290626112616182c50529111e479829a84bb097414a44438bfa26342ea44418d122f8c341443f89061214388443d81aa035c14c443995d62d52219c87b10fe0a5a210c2bb056e0a521c3c06d01550b0612f838685530b0415f829485470a8c154829888233fac7fd4345868a38b2207c3451c5510361a28e28880b0d147134403868a389216bc2d71a8d0fce16b8d4487df0b5c6a143e585ae35021f1c2d71a7d0b861708d3887c30b8469b43df85c234d21eec2e11a650f061708d3085cb0b9468d43b185ca34621d7c2e51a2d0eb61728d14873b0b946894307860e33021cdc307197d0e661838cbc87270c1c65d42e385c6328a17fc2ff19250e3e17f8c9086030c0464242df8602320a16dcc7505b60b7c633438d85b6318a1c5cb470aa5090e5a4824287132d6457587d113990e1e191831286f31a245e7868686e7162c58e875886db17dc343436b8d16178c32c43598b7616f45b3435796ae1ed44ef89ac869f032c5a743459c42000471143399a3a17ac68f43318e321c6c38e871f053621d443b8b668613081c300870c860701b403342f3931e264414b42e59a1e0a8468842e19a5a180c69742dd9a3a2e2c68f42d99a92188c6a542d79a760ac469e400b998a002c182830719ee0b5c6598cc119a2002c67c8cd719c10b5e6748ce719522e14655400b86120cc41838cc3060a32d41818ca705fe326417982d905ba0b8417282d700163fe47fb8c288017002c61b42d785ae3112172c2e5189d0b861708c5c85bb0b7463642d985b231f2179c2f319150cc66628cd48613335c67242db85b6314414e8c5285b70b6c62a4307996e0ab465c430585c60c0c65242e3860a0c1c17182df05b631dc63c8c7118ca319c6308c5501ee314a183c301190d0c1617f8c9486070c0c18082f319110c0e17f8c96860331fc0018c8085ff323414f8c8e85e70b641718c7a85b30b7416c8c6a85bb0b8416e8c5a85c30b941708c4c85cb0b941798ff71fea309a179c00b18690b9616b8c4285c70b6416f8c6885b30b7416c8c5885bb0b8416e8c4a85c30b841718ff51fe63092171c00b18650b8616b8c4085bf0b6416d8c5685b30b7416c8c4885bb0b7416f8ff31fe2308a16fc00b18610b7616b8c3e85b70b6462382db05ba3fbc7f68c1e85bb002c61642db85ae30ea16cc2d905b63fc47f78c2085b7002c61742d9987a0b5e5a48c3880172d14615400980122f1c00542d580122f1400542d380122f0c00542d180122f0400542cb80122ee4005400780122e8c0054005800a2ddc00342b1800a2dd400342ad800a2dcc0034003800a2dc4003400180022dbc00142a180022db4001429f80022dac001429d80022da4001429b96962d1c5b1429996922d145b04297968e2d2c5af4295968a2d245ae429380162d0400442919666002a147cb2b00150a36593800a85072c04005428195fe002a13ecafd001509e6543800a84c72a0c005425192d6002a127c969001509364b1800a8497258400542498fce001a123c7e5000d09063f18006847f1f84003422f8fb6001a112c7d9000d088e3eb8006843f1f54003421d8f3e000a10dc79b000508663cc8002842f1e4400542158f1a002a109c617000d084630a800683f3184c00341f18c22001a0f7c60f000d07ae306800683b3182c00341cb8c12001a0e3c607000d070e3028006837f174c00141bd8ba2000a0dcc5cf000506de2e680028363172400141a98afe001a0d0c57d000d067e2bd800682ff15e4003417d8aee001a0bdc575000d05e62b9800682ef15c4003416d8ade001a0b4c56d000d058e2a1800282c31504001415f8a7a000a0aec53b0005056e29c800282b314d400341578a66001a0aac531000d05462978006829f14b4003412f8a56001a090c529000d047e2938006823b1494003411b8a46001a08cc4ff0005045e27e8002820f13e4001410589ee000a07bc4f5000503d600384f3000903ce00384f1000903c600384ef000903be00384ed000903b600384eb000903ae00384e90009034e00184e7000102fe00184e5000102a600184e30001029600184e10001028600184df0001027e00184dd0001027600484d90015026e00484d70015026600484d50015025e2678008812b132c004409389360022048c359001102361ab80088117093c0024089849a0012043c24b000901ee124800480f3091c0024077843e000203ac121000901be07b800080cb03cc000406381e20002030c09d0009017604d800480b702640024059812e001202bc09300090156048800480a70194000404f80ba001201dc05b000900ce02c80048053015c002402780aa0012012c0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x17523a3c9ad16ad1d0e4d78b568e8326c45ab473f85aa2cb239ec8e516a91ce646f8b548e6f002459b46e58dca2d422d7c9a716ad03260648b4e8b5b16b45a74545853e15122d3c5a7169d16a62d78b4e89a716a45a743d38012134a1e6c3cd07a62d92399c621149e195a1d7c69114aa195a1cccb5714b2177c2e24301875e0e646828d0719fa33ec66b8b4d01ba339c6768cdb198a0c021ccc39919ae336c66283008e5f07f40ee472b9dc61674772472984d209bc14a44d19af61a4c6be44cd899a2d5a258c3690529013e00484b109a500a6027802909a103360668b4e8a030a743f8851d0a010db6345836c8e4f29c451c8c0714611aa63548c728a2314447df47258a223ef21ccc39919e51a6634c8c9e8ce719cc656472396a2153c384cb510e3a1ba2155ce9105563a4a382cdcb0e423732381cb510e36178c376470196a21c6c37681c30e251bfe70382071c091bee6ec8dcb173e373237ace9110ca3a4a215ca7b08562d62379c11507791bc611982e68dc7292432346e190ae11dc1dd87d316a9197e22f865f05351b6e25c81dc8daf2b145618b668dab2d5c567823307451b4e18b8bab06211b4647888ed16cd15462a88b4d01662dec05746cf8ad2126a364c7fd0d8b141c41846278c4e18b414b4207840e1e245a746c383c6074a35fc1e303a618ee0c7818d05290ee62b485a6860b180433f42e58c7618f414b42e387722d62170c29d0a010b7631b8631052d0b5e3f78a471071090e5aa8b59077a0ed404387d30485002e16e86bf05ae0b8417f8d2b05ca002c66282e3199a335c66f400b99ae0c146708cf50016343235fc2d91aa90b766b38d650d7e0b746ab46bf85fe349c1f083f307630b646a942ff87621afc1cc8cf505fe0c1467146bf9a160e646788ce719d2342467e8b8719f50e6617f8cd719bd0c0616d8cc885ff0b6c1718cce85b70e6435f86c305fe0c0435482da8d871a6465046bf8ce632ba354cc6f0a4231c2003ce13000e385234fce4d000a393a34ece5b0fe63972299c533169e3c6c1a48f1c8a673c6c2998f1c8d373e445288f928a2314447dd85df1f7114465ab851087373f6c16a8fdc860f3f8c0048fe4860b0b8c66983070ce60c1465942e387361a6c34c82e28d3719cc6584699993632740398b4c8d2f2d5471f87d31c811a565a88ac90d1317a437246818c021dd438946739952129c655466b95921acc55d46678bee1a1232fc7b31071087e41988390a12087c14d465d927e24f45b3464f8e3a1c6c22f464b8002096c325463f909e216428a863f053621a45b3463f90ce18fa326ca63148628da325c22b044119265a885e916a22b243b486ea8c8f28e46048a328c8b1bac5a846438bd21baa31fc86d053518664bb8617949228da30ac7ef148e28da0cfcb4f0aba16a40cf87108c271a0c3058159053518465ab89ad17f626ba0d0cb4f02f206842d4460f8c121cb4270460d8dc62d42305c67f038e1a0a304c72f0e66117a303c7810bf619fa302ca3317d628ea2f9cb4f0b161dec2d345ed95d6260c55945e592f225ec14b45df95ba2d422edc3430629175e25e83148ba706040a184bd03fa07422e8c801100e0a5a2e7c3a50b9b0f1c1e482988b970df41bd82948b5714cc5a7416d969e16ac0b685a68b93074c0ee8ba10eb1171e235836508c117164d48b568b87040c26c45c196ae0f2408183a88b7708042d8c12703b516961df8b8d0771168e068829b000a10f22d0c6a90d4e2d9a2cfc7f5052d167648288ff0535166e3fb898f146513ae53784ea8b3327944f48b668b2f1394559402d805a2d322c9c8e316a915fe4c38985052d15f66c08d968af71574388457991d22f5447140cf819e2d3a2bbc7d114f2133a2bac8e917ae239a0dbcb550f92086c47341b1836e06c22b9c5df0ba915c60b4817b0b5915be7d182d11f4915b65cc81d28ad72d3c0fe80d089ab05e426a455383f613a2297cb550fa22bac297454d969e152610480d08a8703445a740cb969e2e0c0654541862a2ecc188453f9d6a3b2229ec62114ee1fbc293453b9e520b2c795453994ee28f229acfc50a6910de5a782010195091621b824485a70b4c7e7453585a63f32299c95f16a914c630d85fd093106460c8853316a108d611a85308a671c6c38a45318f7a2d5a0f5c65503d6194a282caeb0a0914be27288de8a5b1f0c47344f795ea13da175c2eb174e0bb2295ca77146914a634686868a4f28dc60e8a348a4b1a343488b668a473dc41e58f728a233ee42398fba8a1f21645e788568a0b1f4446f44ff92022d9a169cfc905a63f2a27ec7f511361e9c3d244fb8c022732275ca4f0fde13aa27ccaed09ef180438544e5912e139227acb0f166d13ce5aa888f09362bbc24e871103960a6a278c1a9053513be36586c9052d13b63e4829689d72c6c4c18a3a89d306140e844e78c4228f20d8c1b10ca5139644a829689c719fc5f3868089c3217c4308b6689bf068414d44dd8ca62f9c32844db8f92213a26cc3a7174e0ea226bcb5511ce304c47044d584920a6a268c11508520592267c8511806213a266c7b9158e26a2265c4bd09861316527862114ee12fe3f78a3489430b4c25044a78ad62d52251c29b08be1f0c42b449f96ae0e8c1d58075078e0a6212ec26504b9127646f822511c9126e577870a89330a8435e85dd0ba9)) (q (ReplayFast.packedGroup 6 0x22965a785690a3e169a450c327062d226e2e281f10e81222e0e88b9103ad2226284883302b3056432a48838bea1c6c38941d98426076438948818bc61c6c3754875948e05463dc883102a220e2437c49d0e221c6c14d486d8aca151220fc41f07fd21ae0f081f503b521a60f081f303ad06462fa819090cf18042b48af50e1505f6372817d0c8921963af883d0eb1217614b863305c117e62fc871290b706142ef48478ebe211630e8758902b11ac40a46338c6618bc14b484394d61a44341483f909e214c1118612907b18a431282969077141c170482f86c60d8414a482d8c6a29dc51847c58536117c3e2885890572d5c3a087430f6a179c14d48178e8608fc2e2438b902e0e2a412c97312ea0a5a410c7af0f1d207e3af862b0eb12076239846b157120660c080f8902f01cc5a6481588e62ad2258c62b149228f21b3c3670961204e1148220831700bc094802a8313062c0c48294902308b4110480f86ee0dd414a416782ce05ac14c46f188d61182191c47315922d5c21083230de1177e0fd81e3024e07722d2c5a516b111ce2ef847316ad1b8e31586e2901300c40a0802a8fd3160c2a247e784e209cc14a479f92fe260414b479d8d662d423cdc97f090f1f243c742d592720b543b3848681672d340598b8101591e6603880ae8dff3af476946a99d2e3ab234fce6d1d011a767368e868807100c34e469b9ba2379234ccdd11bd51a5e6d38dba8adf369c6e043e387c6365a16cc2d91ae515566ad8d72898f0b646b643df9ab635b21c9c0070dfe3a62003c0070d3e3a0a003c4c707260f7c0038e36898f1a5c7374393898e0e4c3cf8dfc898f131c3ce8de6898f12443cd8dd2892310443cc8dbc882310443548da888230f8c34d8d9887c70f041f18d8287830b641e08d6e86070a7c00982a906050b661ce82d91ab90d362d1834c80cf0a7c036818300cd0d4e3b382d5127e297456c8b2c841f2c8c2aa408f841e023a1a8c35306a109de1a98276871b131c24842db85b633b41c686991a050e7616d839d082233ba288c56f0a211e863d085108fcb3db47c047e39ede3dfa3f0cf6d1efd1f7e7a28f588fbb3c1c20747db9dbe3bda3eccedf1de91f5e7468ea28fab3a3c75147cf9d1e3a923e0c4051cf10d166f883448f7b37cc1a247bb9b9237723dbcdc71bb91eae6e48dde8f53367c6d9400b8016363a3d2c00b1b190b6e3d282db19951e966638cdc860f3f4c18343f39fa20c1a1f0cfd31fad0ec67e88fd685ff0bfc6bb438f85fe35d2005c2ff001635e2180c38f1abd0bfe3d283b107e60f8418082ff1a511e961c78d628f470e3c6b043079faa0c1a169cfc705a514467da85108e4b3ec4392456f9f1e15ba3d0cf8d0add19ce7c586728a773e24339440f9e32103a206cf17081914ce78a853b0a663c8a29dc53b1e611bfe73f869f8d2e39aa202ce3d08090fbe71d83ee87cb38e41f2469d9c6a0f7a34bc0070d3a1a7c71986971c851a7e34f8e508d3b1a7472f43459c060d121eece0107b90eb66ff83ac880737ec1c940078f3e100c0038df90dfe3822003c0071c2d1e7e6f1879d9b9e1e6e6dc87999b4a1aa66ca869b9afe0f8e6b583c185b235621cecd0107190b6634c82d907c60f046908cff07390b6616c8d4c8d3333ac208ccc719b10b7e63082de8737317c16f430788220c1c1cd8fe0860f0c1c7f4441188221a641cd8fde8d330c1c7f3456f8ade3e8434d8f988adf15bc7d546738ce63e7c34d8f968ce715bc7d4440f881e14cc793440f8a763cd2206c40d0a663c92206c53b1e651016202840d0d2e392a206c69f1cb1101634e8e6687df0fbc20286971c91101634f8e5687df1a7473243e587ca0fbc34b8e4687df1a7c72a43e58d3a398a1efc3df07ca1a5c72243e58d3e394a1efc69d1cc10d161a283df0dfe38421efc0071c3d0f7620783dd0dfe383a1eec0071c390eb620683ad0dfe38321d6c0071c350e4e20283930dfe382a1c9c0071c310e3e1c783ef060234941ef438f85b235421c6c38d07ca0f741d68d22871b0b646a742df872619cc34c838f05be0e3435447979302178435e85d48b47256c5aa410f8ad22d3c25385610b4503e61508139021e03e2333c68b0ccd16ae52784be86931e5c1a485aa8f2f243c18b479585420d8c07f80f88dab2b2436a4793830207f425e814303b915ce15085728b872d5c1e485c289eb25344ad83188013002427a44fd800213f20c8c18503210c260fe830888872b244bf8ab481a30a842214027969e00ec01380d08ddb074c5c981d68dd72d443768bd10dd5048e15883c90216059c08181228197032c06745718ae22d3a24ec49d16a9136626c8b568a63263429843b5876a2d62374c6e916a11b9e3738b508f231bb45a8478f80021e92168c2d115191e364d58b568f13275c5ac478593a22d623bcc9cd16b11d8e4ea8b5889930b5426440af815e2d322c0c2ad0b011d764738b548eab23845aa475191d22d52042c4a716920212110c001044114de001853687470e8c5ab474f854203e21adc2cb06b51d2e14f8066816702cc5a640ab81562d32056c0ad169902c60588b4c80570a7401543ab87562d5a1d0c3a116ad0e9e1d38b56874b0e945ab43a987522d5a1dbc3b716b10efe1df8b58877b0ef45ac43bb87762d623a4c2b1024510ee168843a80bf000c02f45d58542) (q (ReplayFast.packedGroup 6 0x16142b18544942308044a5405580ae01540574a0f82622782506c1331417109c1ff4a098b12146441d4a07969a078c01780aa940b07a41cd86e4940304c44e94041808200b401549ff940227fc14d4435886a10a451a49fd96a21c7438481690e2127e609e813f146527de5768983157d27d614b82dd0b12146417049f199fa037467d496992d21d8a4f7c327063527b65ab85e70f5e1712082c15b020a0a5a4f5cb4f13d316142c4829693cf1a3c4f2c6210e65124e14b857f0bfe124a4f0c04b13a5277e58b8977157d275e12082230ea1275614b86270bba053a4e9c02f0055055608f815509a516b608280f70b4d04762d6811d0b4d20ae5ab829b10561ed4123883893a32bbc48d48b38aba22ca01fc02d007e00aa4e7c42907fd27365a8871b0bce19124d6ca4f09cd269e52c85e909b91ba6116897e8bdf29dc28f884e8bb30a5c16e85ef0bb107be37281ef0dd125fe11e822092d308bc3bc446388c61182495c5b70b6a2d9a480c1e3026607521bcc68b0bea0de23d9c45f0f6521be2058b56906f25c455b470795da17e2343c837107110ae21588528c93120c23046138106019a245c68b0bc60dac5e4865a85c701fc03442cb88022d920d5c1fb1201043e19e891c812f0c9c18b8313118219244d6896910de2d440f081e70b462d5404b8a7703f60744311813d149e149a04bc62114ee24ac04b836d05c5025e53b86210b462d6404b848b021e07f44e6410f96aa2d3c28f883f0abe068439e40978c422d645618a7716aa168c577897f11d2184c3e980970c0604340d586870cfe1a2c34786910d1a148414d86d7021e23e439e4097876a025c165461391d22d5442c87390c261c1c2b089c90d0d24ae53b862116aa168c49582e316aa2d644d38b5515de246c37849cd83a20ff429e49cb95ce25fa4e4c68b05350b8e46887d115d6184c0bcc73911d21d440bc829a85972d6453b82e3076a23341f882cb067a149c46e8b4f0d1a147c34149c78d1a1a0a4e2cb5515de270e2b4873893830a8414b49b184c2096c4b149ad864e230418b831312d21bb40e981d707fa188453b8527135a07f453b8b4f0a3e168c41f81a110a62d542af873d09a62b8457382510b6a23724d6ca770b462d544d68aef124e26c24dfcf671eed1286466846f094126f65a8871d0a9e26d24ddcb510eca1c6437549b788e213224dacb510dce2f74374457b88be193c2bd42db99ae0b6a324cb5712ee26d40f481e307362d445648a490c9205f440b874304260a6c310814e936b0c9c1898b5712d2074c31c83fd14ee18624d6c60b0a3e2d3c0fe8aef132926ae28580aa873717a45a842df8736142c16f4033815e00cc055416f9af605bc6be486f864e230418b886f0b462d545778927135a29dc310899513561bb24d8c83f11d2145c14d49af919a0eaa4d6ca77116e2392493c92716a922de43188b69357259c5a849a98aca0a5a2ecc2f30bb115e62bc8b54934f24c4241891a934b2d641718ba90779056628481591175268e5a881e901d2178c0fc86588d4b178c3528658934323cc2af873c933f3d447b3499d95322a5c51948d391a6195a48ac3050c0224524cdcda31b5526662fa868703f21c524cbcaa7154628c24cac5f50e2607e4343498d90c622ea4c4c0d7169d261e10081d493031c440e5870a92ff29cc004497d949e28ca4b6cb510bc61d94322496b83ee0814466496990de2304193496783d2078c527836a92cb09b4133829490df21bc43188b716a9258e0c08183052925860fb81d492bf214c5fe885492b7145442949538bba0a5a4a5c1e3024e07524a2cb510e3603a2437c86f0302060c19383130fce14f2437ca7710de2d4229eca4f0a79250e71782351c6124c6575848b16b1238e4718b54866f3c2c19b8f0c925703a40e581f90c421a1a493c5610e7a06a4388486f96aa2bbc441886f0b462282466c3c51199248e3a881790e7124863dc89b2923f2d5c4bb8a470bce133248ec1e703c22d92367caef0ad21b3c0e5871092372ae460e8ab690df2d54437856111c924663008a71060a245608f868692171c6448547b38536197c3d98837979220da2fcc71b0bf1190e0f4864316a1244603980aa81d32d440f485e30c89038e67e8cfb01c603a414c490f8baa0a5a0f8c1f10c8924364868b4e8bb30a5c2ec85d4921b0804064490b8e3e2d9a484cedb1de101a6034874a8c2703bc07581210c25241e1008901827a07420c5c04d031504be097811b09a523f6194831304c2096c31d48bd91a622f2146c28d16cd23a65aa87c30ea2090442c48e391c6239e223873c91cb117c14d87c310b1238e5aa8bd70ac222a2470c7e711bf0c9c189414f8ca6053c32c48dd948629345b348d58c4e28ca399c73311a72f7432a48d18fa229bc42c48cf85ee0a62466c3c316c9055e090815709a516ee0f185ba919706144418bd7032123263e487af12f21e3a463c71d0535230e13682670c75230618b8bad0625186e30d861f052d22fe6d58dbe917b194432b81e90c46076a45bc8b717fa22f245dc509117522f628b8a7710a922ee52788b990662fdc41a48b78a2e29dc42948b58a3e15da26fcb55169e15a439e849d09be16b2437c86f11671c7438842d788be0a6c3da82d69163153c46248ad8e3a158438848a5969e256445248a996aa111c14d87c30ea1) (ReplayFast.packedGroup 6 0x125a4f0c7f912de29c45238a3c826b04d44f0478d96ae1e345fc87429703160c2c3829696ff2d5439c8c0d0ea924a649487f306252df62d18310947728ec5f48a3096f712f409e81dc96f3078c2b6c56d03a92dde1a189650a8107be0f7829a96eb2bb435985f9118e1c4a33fc2dd0cfd2dce28f830496e3081c0fd871091f329dc27344ff91f213fa3e9c7d316a922665ac860114e21de23ddc89916a90c163c083048f571eec3d58dcb1b9a370c5cf8db692872d44564817c910306141e047df8b06161c179440f91022d421f2c40f0fbd0eb61d683e4871f0e3c6c4453385fe362a202c5331dd23c021f7c3ef1286101473d4b6f87de39da53dc3ef1ce914ce2998a7a881b3c142064afb95f62d523b4c76916a127ae57e81d5040227aa4d6ca71130626b24d1c1e31345232e35a88ca86472b2c1914a8990f2152c54446e984ce0adc3744b3b90fa2cea004ca7500112a1e2418a869413187c50441e983c607a41cd86589397078c0f4839b0ca523f65ce88fc91931fdc464485b8972216a3cdc8950f351fa635c854b0fd1202613288088de72d6424186f286070034181497f84d225fa249c0d3092504a6024812884a70dd412945018a0e14022acc6b10a8e15642a2495792ae272a312c6b70bba18942ea45558f4615525b6c2070eee076a3ccc799169920365a7808101990afe35882be90172034405829696d72bac55e44178b46253418b4413882e104c5b24ab995de2ae25b4c6bb156915d62ba8b54906f21f4575883692ff0dc44bf4b639e0610325b0c51f0cfd2d7e09d8b5d809a00aa5adc207040229dc16e851d107d2d4e43e8acb16971acc4e84b498bf62d125a3cb5510fa2bbc39e4b4190fa2d025a2c5e10ba90e264c18a6f07111a16347868496872c2439fcad90e7d26be5ab84c9135d24663e3891905352d061798b3a967f0e941d585eb14a2194a59ec1850c912cee5658b398d662ba259bc493052d039e5a880e70dc92cd65a887690bd2039c502460d96ae183453f862d0bc92cce3068b56857f152c15f4b3186860c6a249c0a901421abc24940cf969e03345be80ce866f0cdc3ef41298252274a597cb4f019a2dfc2a14b2d9dda2cae53d8eff0a652ca65a78051086d272634789c8964f1ddc3ac421184220a6a592cee305fa3b92159ce9117623a4a157c2af05662d92449c89316a9167e3fd859e96472554429c51f10a515fe2c7858d0afd2c863888be10e1d2c6e5ac83c9021a2692589c12d02620a5252eca5d16992c2e53882dd146118362f48a490b89039e5f7860c81c3233407080e70b991e2e6db87051b7e37521cecb4d19ae0e72004c78b0011021e1da808707792c1e5a8871b13691b2e08e898109bd126e2b386cb09352c0e4468891052d0afe44885670a89094e15f822904a625fa1e6c0d901b60f3421e42cb880e0b2a37dcddb0df636dc6df4187830a061c5594b0180560a52280c61f0a011cc66e587311b9913c64c0871109e2164a536ca6d1ea9295e3b08a570e7d2bfe5ac84290769278e5ac842907790f661ec89e316b12bf62c7858d052d2be611882e893af275c2874af7894e1ce2578c94d0e712ba65778abe85d30bbc5c082e895c71ddc385478596b21e245f18784808b0114065407380e62d3256fc6bb15962afa56ecacb0dc92b4e3e6878e95a32b2455f49ff82fa27fa567c7f913592b365278a3c958f29e41c44aa9852e11b43e687f50f1d2a7e10387128d2b1a545a84a9b8c3a1962549c97115d62afa4c4c58b13122d32080cb51020203fc3728ac916ad1a5635d869480af0d3c02b80c8951b1bd474d4a8b864e0af44604a898b0a21b2543c93116aa223c55c49c795da2aca02dc0ab00b602b23b9c773138d107e200841e950b036406d8b64950704243a74a8181160a6253fc5e91492194a50ec77b108d0e7616d839d13e2339a3eec42111bd131e28d883a87332d5c3d78398867308d43f8878e85bf0ce46b482df19ae131c268857c866f0cdc3ee4533866e14ca3d1c3390f45100e4a1840287cb250c1f243ef92860fba3e0c9430f810e3e19c838e86030ce418042d985be0ce416c42ff86720bfa003c33912860b7c003449186720b7c248439385be0ce44a183931d59286616f8339098d0f8e19c82df07c50e7619c82df07390b6e19c82df05b5104619c82df082237023d4c00b0f511e8650c87a08a2328642884673943219ca29dca190a751f7e50e87de881b0cdc206440f866e3c242074a7b943a3d02536ca1d1e85082e2448425068e082c25783d294d7044c3a74a67826e04ec14a493192622d5239ac143028a0a52398c7350e620a6a530c2a506b62d9252fc77b0c6a1d6252ec0b116f202ba41bcac7106d296e28f8a79109d294e12d82610529292e3638aef156529162b08592947f2bb43008712905b2c644164a2f864e0baa160c4bd05810f060fe81d6854f0b7c19c83c109a215f2152c2a5054e2d924d0c8050a1b2534497450393422d52170c50d0a060b82155c2ab1d0a39a47384a258e1a2fbc38547f18fd61fc414b46b58d6a2d4246aca4f11a9288e3f78a3687b7278c1ed8b5894431d7c5a84a178f6217123d2c5a3129a1502005c3390f4a28846b4816f142e002a510c38f001505be0b78d56943b3cdc4c98f3886730ce45a84a1994ee3e6a19bc3371699285e18082fe8ac7)))) (q (q (ReplayFast.packedGroup 6 0x1fcc13a41938d6a064a1bfc99306fd12964438c5c88cf1294233497592ea3152374c6af13350d861b086e882c3045c0b04c8f85722fe2286c9350a1903365a78a85019901165a780d7008931de0f18c7698db17fc57140e399fa33ec63680e2991b0ae419388c095c715a45714237846e088263dcaf50eea31ea645c77519131ab43ac4c2f985e2d62643cdd50d3132167668ed68db706140fe86da99071cb414d47898fa21e22640c32708422302627c951189d0c4625c818d11861124188457d8afa15ba63fc1fd030a222a44ccb5915ea1f344c2889898fb2bd42b4878118f718045124c419d3a310263ccb4d0072078c0564c7796261cba623c635188d31d63828dd4835306a44624a6b852a258c535495592aa17ba054c781015131c6463871097132d5c1d58b890749119e20c846718e131ce10081dc98e30cac0f684c898df129c21e80cc98db00145c14c6b9626074a634c7d30c95319e10480c898bf200c62f4c558d5e3152546ca8d188131967428c5a815317ec05440e581ca0382507c26d141d318e6f683dc98c3361461e4c5f946a305c5184533825a14ca62ec54b0ac5316e74d8c4098b30f7c2be45638d62158a62bc57d1b592d863bd8b60965715f434b43e9965639c47768e851dae3a6c6208ec0875b37a41d643e787ce0fa414c4c558bfe2d12404c0491011314e4c18b190c1318ac56644858c121212628c5e30dd527de56589f6989f24d43fc892e95ab2b6456a8b668fd315943f446a98d3e1aa23d6c7ad15a5039e329810501cd31365ac8af512322262625c7ad18931abc3588296947b1fe451e47898ba21e22344cb5115b61a2250ecb1914392f060fe81d0959b1fbc56645d58bf61752372cb5512b22f021d3c3ab074e11cc3724a4596aa23cc5224c47963e1dd43ac4c45840e0742621cb5115b617a40734a199ad2286218fc33d063e0c524cdc6310bf6266a617c7d1185d286650c8c4282bb057414b47b183e60772243c7b1090d310e268857c88f7257439b44638d662bb448d403d88f6118a016c02d0079309e28f8606984b30bc5ac4bc788be2f1a392c72516a92df64a68b7c83bf077c60fc1f503a925860ef89608e4b1f445aa89590ad22bd45bf45358e4a14d216fccc5183e0b7a153cc1f198a0a9a354cc250d5114fe612853e85b3331416c4491998a307c2484a19998a28621f1ccc5183e0f8a16dccc505b515f660f857c8823307c66284108f53307c3d4400b983e002c6cf8db485a7309c1694535984e14d2620cc251d6130fe60f8d9c987b307c6cd4c3b984a3aca61cc635148e2c644bb87ef0a7130de4ac851511c930d622f895e8f13256428d884e8c1f1f443c444858c1e1214270403d807a00aa619c3430621231e38d88c6986303fc3a74c2f95ea2262372c5eb0dc930b64ac85ee87271da42b64007983e309466280070d520acc1c9416d8a3e05b441f472793061c9a34cc69907592da65648b689857291c4bb8a3298531ddc356881e97c709745f141098a120a6a07dc10901f61d3a159c2b31cf9309e7e08afb1f85309675382bd1d511bee6e286fa98470d1c4664c219632260c55d41f1842607c260fcd910d6a364a60ac32906253046050851d17fd303e5368f68981b2c7c34dc6350e4d00de199803688071a6c201428b96ae08cc23583aa806f00dc14543a184660e82605c1fd0266078c25b81dc86330c645d783168af309242bc4c09897a06aa603c343062930161a18318980712e446f4c0196aa164c608875497ff17444af4bfb858e0c421ceccc507392fe619383168ffb1fdc3fe82968d6f1adc35c829694131fec5044a399472302c51b4bf786760c8418a48678f02219a5facb57053208c424f4bef969a035c5e64bed875a37546f44abd957a2aca384c60113b107be38481ee97d703fc1d1405d85ce0174177453382261e521d6c5330759100e299840287bb14cc1ee47bd8a661ef21a2c5330689001e2998006872714cc1c94be996ae11ac1af83aa957b2fc455e4be796ae0a5407f8be596ae20bc2e684d88857109c2154be386ce2f5620483fe97a707ec0e84bd1809200aa5e7c955107d2f365a6803501652f263c6881704260a6a574c88f15d12f1e23b85170f8924365a7805112192a7e58e867f911e2aca054c0d30152147c33f499b92f62d124cccdd90df61c144cd465f83aa15b454f43db88be197c28488b887b30f641ed82988d0b145c342499593322f5c4ca48ef96aa1f0c4778574978b147c3bd860a8423053c1088658914b2294457c781169d22ae45788ab0b5d2f0e402851d109d196e32d8bc90cb117ae2f58b509783140c4544bbd8a2e1a3c3414bb9963a287635d8a1c80eb01d41d54bb58aca169a182c51906092ece0408b2e9723180c5c84bb19482299451e4bad8d7a1b0414b4bab93be2d5a5d4c5ff0ba927de35989f6974f2d64218849697471eec5594ba188e611ac55d4b9f95b62cd2025cb4f0686012c01580a3069d14ce6fb87691be90bfe29982ff172e35c217fc2ff1b112e5e6bd8d7d172e35a25ceca6f16b12e6e5a88ac90dc92e463cf890e971b12d45c5c2b911bd2e1e5ab85e90f722e162d78c150b892e0e2dc85bf053506f625e854082c305840de829685db15a408e407b80f201ec176408b811602241764387969a0e1c14a42398472088224bcb590906) (q (ReplayFast.packedGroup 6 0x38607080e501be173269fcbcd0f32173269ec8b7118e2c8269dc0631a7130d625e8c3480af2d3c1a1805100ad34e65ab835d1a6f233426c4a0d86ba12f41358a0c986b09ac619408b94ee30d203dc08b00f60eea69ac32700da0b9a699c1fd12c60742698c51d14ee133a697cabb0cd611cc5fa419f969e256410381fb033e2604251478994de1e22439c87314692e764c9836506be2e745114d2d96aa2bd42b08b7e81ef257c07b88b8980b0c9c6024d2b96ae17a456488169a532c744478d27957230645254c598d762f6e5648ab68d2b01cc34a4a5f8bd22b243a14851852a299c026816484832c6452f4225844a0904428497d8c5625f2344c68916a118165238604901735a46ab84d118b112c62c7858d0f3e2f6c40584b09a4b150c1a78b55094e168c577888f0e71348e7728ee30eca1d9c690c8fb12062d9a68fc7af15a532d621e83cd1969152e2a589b499bf29c44c18ace8d9b2d6466f829881a31b3406844b194ee12c268ec2f3149e23e268dcb55129a15d265fcb590532173465f4af795ee150a26dc94d09b52b4635d8ad09a3308245d94d1786062d32246c95109192b7656e8b508b8b08d411685c514b22d5a68ac521109d344e0388a5c9553223c5544ccf8e52333a034c07d00d12fae5f58b569a232b243cf8abe9a1f01b452e4d0d96ae102c24f4a9395922a4a307c6bb052e1e7c2f0860e9527223c5494d0b8eee2892684c17d03e20a6a60dc335083121ce60d8a3290e31fb41ed433190e621c419845b183c616c2683ca6716b934166d58dc513312d6e0f18b5a9a070a5c4f4883a9a031fcc3fc854098eb168c4a8831685e308cc1784411873a1e8c6b88c611b5a104463a8b5099ff18742454cfd864e2cc235cc6b90a8933e65248a3299ef2d3c1a1890c99eb129c39e44878fe2121a34cc4910d3115be2b783dc98cf2d3c0418c6699e70a543f38bd089f339a427c432d865a2d32678cb510a96310a39bcb5512a21cda4e3c6c7138d33be35a86bb0d8533b63f78a6f136d33ae5758a9e99cb258c5e949b78fa225644274419883226da671c2b917451576576855d0e2d33860fe8963111528362058a0c876b1f4c1da48e796aa26044734ca584d632925c3cb8716ad21ce48588730661337e2e68cb584760efa652cca516a22b2c58c8cb515722d52304c2f30c1114363f6850c994b32945a6407580ea0e8a652cca5057212d45a7834313dd329666f8ca516a9337e5a68b8c99bb12744634ca590f23292644c7771911334e4a88cd299b714fc3ec4cd9865211245984cd5841a0f4a669c11d09bd334611d83b682cf04ac0b38164999f04d414a46898a961a22308cb5716a2310c2f48adb0a9e184440b8210811323c40444a4596aa2bd45224b8795b62e1a666c23b0531332e5a885e30cb207e43754bd984221d0a5c3cb5714b22e1a2d4c5a917b2134a55cc6c7157133265ac811513c5331e09e84bd07fd33165ab8bf3949225dc2e243d787ae0f445b2408991da111c2848bf280f3022403c8cc48ff71fec3624cc596b204541dd4cc38fa60eea15fc58d057d26fe5ac8f5f0a4626fa09cc1410271330635186d0997f042c4f14bf38b421952386c70d17e61c3a65ec3410629195e09781550cad1b2636485e485c30b8414b4cbb8aaa134463043b98eee0ee265cc7d30e712ece5a780d51765314e4668c52996f2d6408583c9134904e609c8294996b21f45aa456f9b4236ac2b78b50901b2d3c06a880c996737541ee4a31932628c2636caf518d90a2614282890625324653d8c9099631d4c3ab8a30995f00e419480ac995b15a43884cab83c61b0c35a865e976b2abc5558a3092d309cc5da48318f7220c20bbcb59130605da354c18f111513e673e86f50d5107663f7890e82ef2d64576860109f228fc48a817703b10c86190833d062d253e19088cc90bb1cec42e4221831e063431d8a5304411e2e103888a875b0eb43b1cdab0f151cde2b4873c860f253c57987830e6d07663b1896903b20a6a169c2d3060d32a63fc8b1f1469329e39e8bfd0b25329658f858b189d328e25380ce994318ec6394bb584e22ed228bc45f0a2d18ce3ba86ad0e29181e5a7851f12b218cc45286071701327e404844c976b18ec36148b592b222d252dc7d112b2296a34cc7050d3118ce3bd862f0c662e045da4c9d915a243a3e2c5a3121d11de22f87c50a2a11da206ceed0819326e0998b7897af2dbc74445178a2e215238ac5f50e361c52458c8f31161243e22f88e50a2e257a441c1f90535183e319890e8adf15bc63a43f396b22bac30743b187620fca38ac71517ae220a64cc78b0759325e5fe8a4486ab153c2b08580811f0d340478354992b25e42434c7383c6049c6394c9385b60f7a648ce8918d73a7c61d42c385860b146354c5d969e2e0c463851509a530f67348c3c98ab257c08d88b898a71f4c2d24c3f95e611ea61ec69d0dea316a3aec8f30eb92d6e58981da93bf2bbc4ef47bd814a027c5ad404b84da012a1f7c7bd07dd0d161a283ee8f831ef43e043e1868a1f02169c2d307c10ec616983b0987730ec762438f871e30fa17fc2ff187d0f766f783dc9823361c61e4b3f97122cfa4fac80b13e917665d685d8981729bc629448790f6121a5dcc1851815266e04f8c108673162c5dc40bf817e034c19c488786ba04ac20589ce84eb) (ReplayFast.packedGroup 6 0x2b242d44055915a2392014c133010a2d6402f84bd110e2d54014827104e601541b3863b02ce004c1ca4055810a2d6402f835d081601543ab8b5500522bbc4bb8ad116a101562e1875716aa00a403c80c5004212c402f847705720152258ca4b0fbe2d3c0e28b4c872b2d340f18327006a0e1a1b3c75714961f7c5a78b4d03c62fba0e2c327010d01f6035807d0e95059e139827109621f9a062c5c3189d01e6239846b157101865318a73121500a6014847700be0af402acb4d03c60c9c038879900c228ba014cb5500be02145ac84bd110e1fcc205813306ba00a43a687450eae0e542c58569169a09ac1388273057a078c19388a118262d445108c470e221c840918079038a080c100836700aa1f7c03680331a5d01e62b489810af61c44623835d0852059c03c8521018a1f0c37080e51a7d0e565a7820102c62d5402f808516b212f444387f308160d74014874d0e8a1d5c135827104e6304c5a888ad072a18ec33585c30afe225446b88db1a6229dc2ec890e8aff059c4c085210086117c6978a1512bd0e5625e8b4f18e62d320b3c429188e1c440b38005116e0e5223bcb5516a2017c0428b59097a2d4c443827108ee2d443ab85870b062d0223bcb4f08ee2d32258c11106cd11de650812984e604a20cfc25f198d024612f8c1480bf2d5c02f8b5501222d54447409181222bbc25e82bd169a0df4014874d0266078c60188a10fe609c413985a30c7632840ee8b4f15c615a428f867712b6067a048caef01222b245a8437d991a2d32048c74d0eae25dc55d408f95922d4203cc64f0a1d017e5ab875700be12dc6938b5480bf2d5c02f80790572023c0488b570eae1e7c5a88ac916722d52048c29d0b0e2d3c5a68c0304e23282047c29f0b062d3c5a68c73031a255a03cc74d0e761d4c3ab858d0b1e12c43cf8b51159234445a285e10dee191202fcb570eae349c5aa4029810a2d643a68757026607ec02f81cd030a06040c18b5100521f9c4438b5700f225dc5b44079830606043f381cd0f76237c5a640298b16163c2c68b51011e2d645a78b4d0052102c1ae82f316aa16a444784731592170403c408f96ae1e7c56485a916a9017e25e805e80f32d345a78b59085201e4193808680bf177c5a6402982d6010c06b80350052017a042c477096e02140c285df1699021623b874d16aa15fc2c585870b0631b45a682970e0e02145aa857f08ee161c2c1874d18da2bd45718603052e04cc1be818d18622d5c38987f30f5e1e6a042c71300022d340f184b702661f9c139818f194207741018055858a063c5a68327060601b44508055015e0214048808e8e2715fc23b858b169a12dc5c54707896e32322bfc57f169a1d4c23b84b7169e2d445ab89750e0e063c0c687e7025232840008afd12ad15fe23b8707031e06343f38477096e2d543e8871308ee1c1c0c7818d096e15fc3f38b4d17151c4e4438c248e0f11dc25b8b4f18e62d3223bc98316aa346423b874d0eae2bac5d18b7b169911de3a2874d097a34643ab89c715da2e8c23b8707169d0d9e14a8367186117fe2ff8ba90dba1c4a383cc3515da2d3446f88a10fe6168c5aa8b51115a1c1c22f88d088ef346457684bd0e9a1d145a68a8b11be22843f985a316a222cc3838a6f08ed34663a6858d0b1e11b46758b5492b7218c4ad4d1396ae17a452488169a1b2d3405780b10a16272a683cb5909060d7c58d4539900614e20f4ca4903d1340e538836c97e32c4c36145a7969e081c2b485a696d72bac5b58bf1156507ae3b481e303d5201635a81d0822f2c5c08b45018ad216b208bc88f129a1404402892f022e29bc4c18acc8a03245c2804cf38a3a15da314c6291075336617d8af8992f2d542b088f315de21f464b8b468cd725dc3354c9590023252657cb5706be313e5ab82990b9a35225d5c47308d62eaa623c603022a1c2a61fc83d0ca52a1e15c8cfc9263082402881648aaf2d5c20585c2810f2d3421e8d13053101e60108b59022a01e40438483150e24c42398d0c8a8b151c2ab8544825704ac4e74c1b8d8e311a5ddc50117752e5621288cc833f08040cf438f871e35ec17f83011aae2e546be448f96aa2bbc2474c178b3e340a5ddc7ef1a391a6634c8b508c13095466c4411963218221f1c3e308212ad60088d06827304e467946c9982e1b2228bc0ed0a2d0b0e5db82c294bf21e462749df911e277a510c94d1a951e2604f87888d2b288434a497394be2d5a43fcd19169d21ee4b98d1e8a1b21e428647ad995e2d321dcc3b9169d18be43d87ac8b532aec6098ab481a318bc06841ed83da306a136c5a9169d062e136818a826b09bc09a47e98f0e30fa1a4c87f0fd10cb61968348919f233c7714597814a034c5758596874311cc36a8bbb0741354628580aa8bcf24bc49986d683e32d445ab85e7175a1e7c0f8878c9a9f293c310852693872d5457a89c298330ac4395493192622a1c60c8ab288732da45ab41bf88721d420aec1bf02b9353653b8acc9937053c6844b8f96b20efc5c783ba96f707ec6a281e316f609c41398962971b12f464d49578fce2e323bec77d12ad1aae35586549a97168c18c4d4984622e226a3c23505cd233e7728b25119d351625e88de9a872d5c03980710b9a0e9a6a0c22905cd31764b1872e872b231c5a84391872a040c1c882e900ba2a02072c71b18b9))) (q (ReplayFast.packedGroup 6 0x2d5457d867e810f170c0628021010d084e3ff84da83531acc3f781a883d30ae437841a995922d340d48941127e24f40f481a915920cbc14087b912ee11643dc85e9136609e4123824f042617a42a786e684270a6c4fd896d0cb907a645c88bb05222b241978b4d05021ee42f4897713660a0c1aa82130a1625dc19785e9042a1cb410b829b045e20840f486890c4d07a60f4891117350d565b389f3118d0a4628585e90c862444373424f84f2091c1418213190619720d4cac9065e0a043dc85e912ee26cc43a88310d0e091c12782130536153c0d4424f8f722b242f4897713660cbc1278073169a0c9c32189aa850325dc5878abf0522139a127c279118a1bbc140824f09010cbe43e8b5485c7027c2cf8628859b144c34784408213042405e42699a163114512422d918e111c1aa829a844b261431741f180622ad20eccb550ad22bd42464163969e147c4ac87810ad2134a0adc6c7164d054e31d8460826b2d446d087628233079c264410182622de202fc97700bd03fe5aa87c316fd03466538b54817b18844e488d2811f1cac00188ce80d32d5c2f48a491a26189c5ec405b840e1dd40ea403b96aa111c3e188791a350096014874d0e8a1d4c0998b5500b62d64012829d0b0e163c08c8107169e2d340f1808515de023c0348b550e9a1d5c4bb803a811f2d5c5068a77132a257c0fb8b50810b12f4397879303061f9c3ee403b811e16a2012c06916aa1d343ab80251a4e058c0428b50804b00a45ab805b16b2283453b835d0816170c5aa803b15de00943a6873b0e8a1d4c3ab8b4d064e02f404380d104620f1c0ad83a681a32d341938b5706ba102c2e1808700422fd41798ba0817b2bbc5a786070a3e25642b487c9112a1a0c475871116a2055411288c6807701a402d8b55004a1d343ab803b0b1616344478b4f169a0c9c05e808516a102f65ac8b5708160d742e18087004203141798814807701a402d8b5916aa1d343ab8b5100762d340f184bd02660a7c2c18b4f0f261f9c0de80bd0fb900ee0428b5708160d745a6832701a201a402d8b5916aa0094014874d0ea61d5c07f813512ee0adc15d8b4d064e016c5ac80250e9a1cec5ab85570fbe2d3c01d81011a8504d65a681e3097a04cc6a2827104e6258c39787df169d03fe2d48473159217040628021055a29dc0438b4f12b22f140ec40bd805e274c05e80b281a301a402d8b590eae2d34068858b0b0612f45068a8b16ae1e7c5b48b5081a32d340f18b4f026a12f402d8b5900d22d543ab81330e5e2d440c0818312c61ca45bb837114161634447840b05e610e2034c4b700d203442c38b4f17722d32068c0d106fa2d342c5822c81a3016c5ac836f096e01a40c2848302a62d54012874d0e761d4c5a68bb9169e162c2c1851f12b22e2c15c87f3167a171c2398b5701fe2d5c5a882b9169a0dbc44a84e503e2183c15085e101a103fe07f8b5716a20ae45a6836f01a60a842f0879703e2034207fc0ff052d08b65dc8b4e81ff1f2441040d18c06255c4a1878d05c6117c1ec842b0dc101a625b8b550e9a1cec3a28069096e2d543a687450b1e0464083837d16a22bbc31988ad011501a6034858d02b60df45a68b8b15de1c0453b80d080d301a40a98b550e9a1d143a98b4d01fe08b425b8b4d191a162c5a7826b150d08b614b87c9096e1ebc3f8878f058e0c9c5a884170c66143c57781f7915a117a07fcb4916a101a602d8b5906de12dc012813316ae155c205846b018a00845a681e303da08b46468a0b0b1609a41378b4f0c76021c0ee832f040a07dc4b58d3917d203fc1668069199d08b602d8b5906de2d5c23580250816031415684b716aa00a43a687450ea629dc3f78995121e08b42d18c8e82a72d3402d8b59096e054c5dc818509062d3c2c385830f3e2d5c15c85c682a712dc0a98c8d0b1a163c1794153896e2d54014874d0e8a1d4c1c88a7702a50e4653b8995045a2e2c068422d80b62d641b78b5708d6009420580c5055a29dc5aa894d1006243a0a9c4b702a61d14014874d16aa1d4c4ca80d10b1a163c2f24153971616342c785e481a31fcc25b8c8f0b46243c57788ad16a1016e25e8b4d064e2d542218b5713060e541b2840b0266016c0c68c3101fe180c26c83b3158d016e5a681e3072a110c5aa8b57130600943a6873b0ea61d5c099805b046a08b45a880d1001a0a744ab81530b1a2aa2068c2a9052a18ec18181dd0b8e129c0d68c7a80b72d5c1b2846b08162bac1d18b8916a217ac068805b005e0aa41c88adf114e2b7202dcb5706ca02ac02d806d1a860f9c4ab87850f9a2bf2221c395169a2d54014874d0e761d143a9875708862d543a6875715262d42221c97115d6078c0998c8d17160c9c671827104e622d43f98417011e18ec53c8b4f0e5e26544fe8bc6872b2d545758983169a078c5aa874d0e8a1d4c3ab813319d62e8c2cb85a91566237c4508163151609c413985a3116a2d446798b4f052e31742ff436792c631da0a9c5fd0931040611882cd010d00ee5a68a0714ba03545f3402596aa00945a681e3064e00cc0368bef169e09ac3f382a112b2147c5c087c914ee133a012cb4d006a078c5e68989064e2d440198073097a00ec0128bef169e1d3439d8757026635145c58a01057a108415081011702054c221886e805b09cc0164167894e2892042c79f00bf) (q (ReplayFast.packedGroup 6 0x1a662d18756893f12e424f468f93221a3a1aac35d06a90e861d08b5687c70f8c34c46fb975e25a2363c9850f9d18763cb8b548c0b09ac3024369910a1d0207ec369028603f2280c88d0a0117f62fe8b4e8b0b161436343d987b22d522dfcad714ad00ee07a803a8b4f223c5454545958e2d6212cc2010b4d07c612c81f085c70284171451781d6145a092c1250f290fc63f983f08473158411c42258fee0892282c0a10f110f763fa888d10f50d1612f84b5193d09062828b54826b2c643ef815a818f04d437d80c719ce0b6c3d182ff0a8a1ffc1a286b3169e18743af824106522d3c3c086b3097a2d5404887cd0e2a2bbc2b487bb0b4622b424e829b139214240ab85130a6e16fc63c424185be09045278b190e5a166c5c043459bc20d14631848d1b4236ba09ac0c70a8a339c16d87a305fe1ffc6db8d57197620541f7813507b91bee0638ce705b615145a787a305fe1ffc6d08daf091a0fbc63183391bc115be53b8b228a8b031c67382db0a7a15bc2a2861d14ee21d22b7cb8d0add17be3f7882c8baf078c380456f9bc21e8c17f8d57197620c46d8834518c6368468245459326031c67382db169e260c4bb8b5916ae0b7c29e8de10f460bfc2658b8d04be231440586e70df620c445342df8fbe2872063c53d097a227460e889d132614f412f898316b225dc5ab88c5131e264406382df170236843d442df9ad20e3c67482db0f461b9c4188db10daa0fbc16f856e818f1acc44e8993117a1c1c29e825f13062d644bb8b57118a29dc5138a4f01221eec19485d70b462d545dd88d310a6209c50e80c70bde15143e180bc91a735a41c78ce905b61e8c37388311b621b541f782df0add231609e8354917b227445e88c51aae234c44e88bd1326187435d8b1d130626444bb898f149e2d645ab8afd108e19ec654813d04be0d52469c747073a32ea462ca110d662c743af812703c626444c789eb0bbd22f66b4838f117a0ce467482db0f461b9c4188db10daa0fbc16f856e917b1d1c373839d0f451d1e3a38de1106236c41a28c631b423412453cc63068922766d0853d14ee1ea430e88748f531ea46f087471b5e1eac1a28c63091a34145c68d57073a32ea437ca4f10dd21d658c8acc90df2c5c3fc8a3290db29dc30a45d784be175a130c031027609845e8484585b61e8a37dcdb11b5a1bea371cb1912ee1b8a246cdb70e0a1232418c00b1b621eaa410c4e5149520566d88dc31331098e17982628fff36dc00587b70f561c146d18dae8fe321f45aa479582221e521f8ca7d07e2149a296c52d16a910965a7820908491f561358c0688db2d3c1a1846c8f9f200456947cd8652097c18a47798bee05e60908178869f0d3c2d18af68c5f12e4646454d84be1132236cb4f00a2319a05fc29f08da1f4414b84e50c5e02fc69a448996ae29bc4ec877907960eaa03fc0430a9901ae035807f0576060c3a543d389120f4a257c26b095e32f201cc50b0072194a3cbc56912a21ce23c9c5090ca91d6e6878b4c88571ab43ad842a8243048442745818fda243a11cc54f0e3a23cc2c0422786ba09c411382388f0b2d442a78c428edb218c62a4263852e1774131476b896a0dbc230469f98b63104159869e86970d2c21783d282ef2d6453881768ec7142445e47598666350211ecb59047a2e9a30bc96f0c2d1d5e2b487548e9b16745aa474785fe0e743d14741962e27da39dc25f096a0ffa277caef09de2aca342cbbd17c21a12397c0a5013e29642838c3e89831da43af81d6893f0d0c15c831a85470ec426082d2806f2d5c119840906ba01d424f82a3006d1cb62fd84988e5309ac2ed404f83fa109c1a58489009d1c4e58b8cde8c0b1fcc302470995de32b2383c32904aa301a063c4bd0bae031c4804701826615b2377c80312a9088e40182228dcf35a426883a28b6f16dc2c046d59b423412212cb4f0bfa3454064441d883a10945b246c7913a151234dca190d2d1a3e3188b1714791a0e60c88ce85bf33a45a78b4d13e20b7a1cac3951dc519fe5aa87d115e119ae5ac823b078e2e3a32ec3270625193e3e787d505663a22314c965150d186e53c8b7287bf0e741ef460f84e209cc31d46078fde243a2ffc7ef11c917f6028834301910c461a183108bc331b4581422392aa29dc1118b22874735c4630428f94a60ca4189427d87462d5a126c28f049a09f45b345df8eea21122ecc96518091756036874a80470084011801d16ae11ac65745c784d6170658c89830d3507ce0f981ff16c9167e5c28b5686570cac4a7457f85aa13822abca77100628d2280c94d0f921ce21b8c25706e1136e0528b4f0f0227d44a88500899329dc62f44b18f0215a4512448d9b86376223bc5e519f1110e27f829a88831fe430244399cfa1bd4632442b8ed61d62140ca710e1105ae3ad8280808f011c0b581648243048442c43e7969e1ddc2b48cd287b315a44a8849c87ab0a6c46385610e2d0f3e3bb856913010f3658c8c2a87673b8c17a8ee4874f1ed414d43a38e822f7c3a343959a423b921c8cac315c2246a1bec41b0da90dc62048a0a81fb03f454143558812273a148c99105e613944364237844e08da141c49519810a063b6837284f329642d741cb879a0f3c1ea8a848387070c0e5864484c7186c2ea424f99d62d62123c84f04c6215a10bcb59083a0f0c5c74215877a) (ReplayFast.packedGroup 6 0x19be5aa866f0ab519f657d8cb9171d19be2f4875f0d5a0c9c5aa82b911b62b240be864514421fbc52c862b0cdd0ee65aa83b9096a156a2fcc63301150ee65aa85f90d722d3c33e89510b020ee235cc26b064e1f545438d288bf316045aa855b0d7200945aa83270bf221c458c87610d721fcc52c85e90ebe2d5419382b914421ab43a9814f15de2b2445689cd094521c63a286b88ec30c4c5c582bd1a4d1ae63568b190ebe177a2fccb550d5a1e6a0fbcaf50bf207da33ecb55191a156a1a5c4a70199083623f820d069519be32d814f03f21604251423d96b2203c11e8294880f159c39c427d84fa1d0a1dccb4f0b160ee219ac96f11ad04662038471066a04620cfc409033d1576463855c88731d845b343cf9cd239f437a8c90856b24d443841c59ce210e2010cb0d079d007e15a843a8033008400f8019038a2d3207dc37701f514ae31a852a8b7f39f45eb85be819312e406446658c6a322a307ce731d0a2a320b5c6bb02d5133652c8b590f9a13341e5835d1991032e5a780cb0416072a2dfc6f518d516060838b550ab71aec45345398fe22bbc47344c9888a1a541734107820e1d7c2f48a490cc90f3e49c85be879b156c2a386b8820f2d34083832705720c4c475860f0cde0f3202ac3cf00a9041e28f87f9163e19bc26481070b1a00a43ff44c98cde2d3c5238b1f11d62d3433c867d0a3a132429c86e912f22d544a688cb0ab20ae446d85809243094c43d48eb91d62d3428f8c73169d23ae3af8a490bd21992458cd3514a519c635685610e3a19c244dca85069d19fe57a85670cfd1566581855890572c0c1ec415195b61ee444d893510f20544458882a91af1d7c2f4817d11ad236e1358cfc8f1b1e3440b8d088e7710a4204873a91af2d5c3158a490bd2344c5ec48d39a5a117a462c413087503261af80c8917b2d3c1a180dd086d15662ac82968d3f1a7c76045f995ea17e2453cb1900bd215652a86548387070c0be829a90371aec58e8a928ccb199454d4053969e0d0c02989648b9318ec2e443cd8fde0f32064c2b908d62cf2029c053019109f613e84731a8d1ffe52385e514650eae23783aa8fd732dc36647cb84b6204a34ec69d0e551e6e56489de8f0711fc1a38cd48ef308cc235805c8e5b21ec383c33300da01fa155cbd705551b1e77182fb1dc90ace73882b2823f202c226411b823e046c32a46a38e9a1d522becc570af91a7635183948d031f9c18942b38e0e0aca336c5e30cb5150e5318a4314690206119846b05dd01fe119846b05cd00765a7808101aa150a00dc01d00362d3c21e807e8bef1fac3cd44bf94a212fa155cc6b05561cb22a2c50913cd145e23f847916c9093e4c9835d049d06be0d781b3019109e613c8b5689eb12e44164219846a2cfa0a9c46b169a2d5444a87c915de1fac00082b9064e288439c8923094e054c139863b06061cd45a88219096a0004139863b0fd61f240698b5906de0ae459e832714421acc31984f503a1086622f850e82a72d5457787c9169a0c9c15c8a2101a62d641b784b5167a1fac5c5815316a21acc10c850f0e2a218442f87830ede016c36b894484332d5444a87c9064e1fac53b821889f71d7c67f44f5840e143c38a845e89ab2d544ac89c482a711ac1b780010e6a051426a815306062bec5aa84a70a0113560c78734891304f44e742658f962d5444a823e81f3003c0c480f8847f2d544ac89c284332d541d284f502f107a6739869c837f081c3bb81d082d309940a0835481a705a40df8601131629e43e58aed13b208fc10c80d30002145c3d78b5716a21804576836f096a1acc4638489090607a2244c4b516ea1a043878207094e074468b8734874b1ffc5aa4169837e18044c58a790f962bb44ec823f043208d4069836f096a000435a818f030a111439a8b510a2e1ebc5ba88c716ae122402d870f079629442058769074a17ac26e8791103605a442a866d042106fe5aa88950d8d034e05280d309f62d3410d82190f96262c53c84b50a2e13540df85a3191d13ee27d84e516a913ee3e5898b10021e3a26aca7916aa2bac2a2894d0ef10fce57684fa837f29e45aa81bf048215141f985f709a90ede5ac83b7177e0eea44ec4b506250bb65a789510b161ddc176479b8f5e1e6a159cc6b0e5a0acc7424885969e0d0c022454999f22d5a041cb4f0106014421e854890f707c414a487586722d3a41cc26b085a331a386c7690ebe074a020c145008119c638886710e190f7e3f9897c85b70b6c6308c11172e0f7a27ac5a309ea2edc18a483196aa15a43d1482d84020742413cb510e0a2fb240acaad1a11202e12f8a770fe6353a3ffc94d02f11fde119846b1a691aae28486aa89d712f427547f5928e24cc49747cf96b2109c5c7475d96aa157c3ae47cd94b224823d4cc490e1d1e8e5aa895916fd1e5e3dc8935107119fe5aa88910cfd1c2e4a6858087531dd4385428b87522e941d24075851601d4540421596b2045437982148f2b2bec2418c58890f121c14b426384c631846088b9719251e2642286e68eaf141c2f24741996a2d6216cc84505b11cb67508c3a8c9f2dbc327470796de3a2a380ca7b0c9d0e3e1c78dae8d2f0e3c6d8400b871e002a17fc2ff1b5d155617f8db0873b0bfc00542a7854e1a5a16dc39d0aa9098e16d855484af2eb4131403784ae00da1f3c3e716a9))))) (q (q (q (ReplayFast.packedGroup 6 0x142c09c806d031e1d2c25384f2895304f424344a180362c743af86bb0bbd12664e7831b067a0b2a243c6bb00362c743158a4f10de32a42cd899115fa19ec40f44758fa208fa136c2eb0ae901fe199807e82df098c0b7826c85ef0eec08582f685fb1d44491834f066a11d4175c07105fa0baa23ac52110ae117c15882f785320bdc57c446d85720c9c4ab830300da129c35182ea876b25644d4852e85071f941da40898112178c141865a8823196c32a85dd0a0e13921d4c7e112120a2c5b18c0f0751101e5378178880b159c29743f391a621621cfc7e5073e148c7ae439d9ea20e721efce7d0dea1f5a1eec6ab05350ef647184470b462ff4651859287731f8460783b585160ea67bd83b10a76093a1d3c755093a23fc15e82ea81f31cac07c866c87433bb4202439f94da1f8a1ceca6d1ed50e5e76e8ef286e33b6c3ed42e5873a1eda005c00b0f6d0b161ce87aa8557002c3d5428b9f5a1e8213fcfad0a21093e7d685348133026425042098a722d5200ecbb3003907c600987dc839f1acc3cd41cd895a1e0a0e4c365049d070620584be836718846a641b1858a1fda0d7c3f316b1027e04f80a109b506a61ae837082b729240d4413595920e8208cc4a9023104a615b87ca808309bc020412585162d5a07ec50116a903be3608584807703bc01d4085801a07c203dc4c31251016615585be8037006c58c862b1a9a1f7c50e40558cfa0ef200dc01b18150076406801d0b463452023c2bb0c25006e5a780470036049c0f1853d0252021200dc62b16aa09fc0108b570d762c640238aef00aa2d6408a8b4f04121fbc527843500b20af415d8ce3132614f450a801b16ae01e43f784fb00f60ab43e2880c80f712f45ac8b570b9a0ef45c781a50fa605e43d283ed0fce03f45fa405980422d5c13f804716aa1d7c29e8b4f0c2618ac3f78b591632293c21a832715de082c1ae84bd027a35145108119064209cc3f38085054220640f085eb119a194c5c785070fa62084272840705e5006e5ac8115169e082400d833503660ed202acb59169e2214236887f068601440d7831313260d8c5d185d8808f09fc58c86bb16aa2bbc1cb87770ad21c440238c21130617b42cb8c6d0db2225c1728140808f2d5413f839715de1aec2b487770e22011c5778b190d760af4671839f15721f7c31e86d902b5011e3908ae30c062d4c1938b1900422d5c02a88c10392073c0e6804716aa09fc5ac802116ae01541b08aef0d760e5c571832716321d7c3158a4f185204d42c38ba31042230415081b1097a073c0e0850b07be2d741c3404796b20d8421883270316048c0238125052a01b42ea8a2f00b20a64118807b08ea264c2d4439f95de2c6435d82bd19c62ae43ef86df052101565aa839715de1aec57187ef12b21ddc33b8054872f302c5ac8b1900422d5c1cb839f141a13121cfcb4f068624342538b5504fe2bbc58c86bb0ebe18ac5278b21075217ec330865b0caa1b7428384e515710e5e1cb8b5515de1aec2b0871d16410e5e3f78b5514ee1dd42fc86750a3a126c208437b94de288a0acca4f02b10d5e349865485c71fbc171829a8693098431d4335969e035c021834e86272d6421887ea85c7117c45d40f78fde29bc527876d0fa229141128af508be111c2c980f70ace2cda08dc11b12bd04ae20587e702550b6644a82d884ff09fc31740cf969e035403880cf00b228ba13fcc0b097209fa02ac95b00a90b663e4873884ff1aec13f8b190ebe18ac5c582d904e609c41fe81e30052172216ccb19098909fe25c802116ae2d6406486bb064e0ae418b8b5515de168c13ec75f0fde33fc3ba88b714ee22b42ff426d85b231820fccb59039610c43a0810b134907161ac84a2831309fc458402180421b8a0a0cb811911041e2d1894d191d03fe37b80fe81f31cac350869c817f39a40e2402b85721c1c147402196aa008425a855a80432d5405f802100560d941ae8b590d7620da015c02b0ab62d52026c95b11c900ae05f836f16b22e1c010cb550ab60c4c19380bf0cde2d3c1dc8b55020e0dec15c8c8d18ea00840c585cb03120c0c25385f2804319bc5a78327066a0c4c13582b901f202fc5aa8c75191a07e4083899307721d7c2f4802107ba296417183570d6e09b40a0804d0056142c4d3426d969e172c136829f0efe2c54432426d8bd21d7c1bd8993169e172c0c4829f00da0c0c41e827d094e08444ed89dd125609b219ac0bf16aa0d942ad431396aa0c4c083855a862719bc0fc8b5519da2d3a0fcc0bf16aa2d641b7855a81f3162c18940bf96aa156c1dc885b0cde2d3c1dc8b550ebe17a439780bf15b60d24652895901f220943e887cd090e18942c089b9099d03e65aa83490ebe17a4397879f099902fe5aa855b07720cd434a8b5503f2206c4b88ac9064e1d7c2f4872f14b219bc5a782b908d6041c17382350b8a0e7c4d980f9113a32343f987e702a626dc14f80bf137220f424c433583f21d7c2f4872f14b22b242cf87af0d6e0cd213cc65b029e220a0fcc3b916aa2d6421481f90ab62d6419382b909061bcc3788397099107e61dc8b550ab61ab452c85e90ebe2b24322817d0c56196c0a781f9074e2d6421485e915921bcc4ff82788ec3256442b44cd96b22d5443e85e915b61e542664753829e05f4665829a8d730844455466f96aa156c337885b0771) (q (ReplayFast.packedGroup 6 0x6c06781cb169e16ec0428a4f027a1fe409f887316222c24065822510f21da40ac80890052029c3e380dd045a103c083c1eb0a0e3122042c01b019e2d3c1008107019e02145a781370c11041e0ed805303a1029e5a7820116522cbc2d18cf480af1b443b284950cb1008625c801b169e033c10080a70196006c5a780cf03961fe409f8b55149e008409e8a35040217f42538aef00ad029e0ed805303a1015e5aa894d10962dfa010c1070036033c0e587f916aa293c06580a700362d3c067820102a2041c00d80cf02c22d544a680cb10f21fe409d8137004204fc5ac835f169e10c40288201068617f402b88bd089224b459484a7047205cc06b82b10e361734189843d15f608ec5bf80fd076e2134301883b0f5105460ed805303a1029e5ab80a702a1072e5a7820102c2076c0e581d0814f25e450f87b915b6293c49a8b0916221e5c3fd86c9066231242a54053831a2d3c02882010686012c22480531652029c59841cb969e012c1884161827604dc5a7820106220d0c22481d7062e029c59441078972041a010cb5906be10c43358d070041041e00d80cf010a2d3c1008107169e033c042818d0c11041e0e881370c11033e25c80ce81a7325406986af02c217a456d8a49192a039a07bcc9501a717a456d8689022d033e067801b169e08040658b550fa2034c09e890703b61ad43b481c915ea03dc43c894d0ff2101a07bc0cb00362d3c06989070402033c22e813d031e076c3b486b50392041c3f38a6f16aa1f443f780f707e6168c5fd410796aa2bd43e8834510f229bc40183a481a7006c5a78201020e13a40e886b50fde034a0e4c71b18a105c60c688fd04c21122083c13f019e29bc3f78a4f146e260a069c0cf14de2d543e8810711a2213c33c81f6819f2d640b8801b169e080409e81db0d66032c5658769120e114c0c7845d0b76034c5ab85e9019d05c606587f11596006c5a7820116aa05c40ed81d10d661da422989450e461fbc0b988fd0392032c5aa801b169e08040b881db15961acc4a281d108a61fbc57784510fe223f458b8ae903962d3c00d81710d6608045aa80cb1596074422988fd162e2ba40ed89450fde2bbc22887f114260e943e9864b0691072e0e58a03074a31a41a441cb962e155a0e4c9df16ad05ce1718a4f11de0cb41ed4171827e293c3f78a770a4d05065aa8159081e1ecc4548941082d033e4e6878519e22d543f78c951492045c067803b0689045e3138a490ea5034e5aa801b169e080409e81db0ed2241c0c786b50852117406581410fde293c20780cf01d608e4391871d01ba2a4437583bd0bba10cc44f88a30d89033e15a83db12821a0200fcb590b9a169423f84790a2e104c211801e8197006c5a782010a7a117425b8907031e255c389801b0a7a12dc5a78907040211740c780cb12ae04f40678b57039e2d52065c53d0196034c00d8b4f040212dc483845d031e255c5aa867f022e2cda065cb5902e22d5c5a7853d0036080422e84b7120e063c09e842912ae114c2228b55111e2bbc228844b10d60c9c0b98b55129a2d641e285a50fa60cd40658d1b19b232fa0b9c7e7039a12620b8cb5500362d3c100853d096e241c22e818f039e255a0aec769128a05f4472414190122f8a095cb55027e043e5ab8a490bd21da44e5814f1592141c59a810f0f5e1ed462488c70c85043e5ab8a490bd22ccc2d7897b12f217940ae8aef1606159c24e8d0880eb08cc235874d05f6000c03a40298ea230042d1802881b3240c3a688fb0b421d8a03ac41300e9033e5a78b59041a01441af8201130e21ac0e881e7089607e45948d25067e314a05cc01b149217a425c8b8b064e0ae418b820111fa096c27a84c1027e299c01c830300da02e40584083959225dc59c402b89720ae401588fd026e13d202ac08914aa1b42010c0830479006e00d802116aa2c7c15f850d0b1e2d02027c2270879011635d8aef0eee15a45258ab90e22263c4c886df0db2050431e82908043006c19c802080870214154872c8043302c0104029894e2432013c6a507b900865a78043090e10b400d802116ae2d5435d81c9111e2d6401481fb022a04f408c804f1262033c0228173004e168c19f84a7119a0152067cbb30cd62d645a780510626173414c8afb08fa2e3c0b887d3113500a62438a4f00362d5457786710ebe18cc60d858f0b1a00a412b82f302121efc27e40cb864e09b2021cc0b003604ac0fd804301960c2c40640cb80362d54243888f129a00845ab86bb039204ac0fd811900862d645a784bd061e0c2c2448401019e032c2e640cf969e2d6410581150852332402a847d0695010e095848700422d5c35d801b163a07ec5aa894d111e0c9c0e48b59022a046409e8b4f097a082c06c83c907860f1c1e281cb019e12f4214813d169e010c21b8165061a05cc24c40cf8532033c087879881b32d3c5ac820b085204543f68b8f1992085402a87d315f611f4253881d05fa036424c830d142a1092065c043019504ae00d8b5502561aec5778a9f0d762c743af8991131e2bf42ef4153843220d2095c4a9090e12846058b59096a006c5aa802116ae2bbc4a68b4f0d7607240a98afd054212b400a812b04f912b600d802116ae054c57e85dd05421d7c5aa894d0fda302c5ac8a4f0572163441e86bb03921cec48b8aef00521d144448653115a) (ReplayFast.packedGroup 6 0x63c0c689570a7900a60df802916ae0d7c3ce8aab012d00a600084bb00361b0c52786ed0ed200840df81d1105a2d542b4895907362b24042802b00522aaa018c29b02fe07ba00fc0010036049c52784bb02762e4c09f813d064e0ae43f78b55004225642b4801f0dda13040188b57173a11ac57786b3161e2aac54b89c5160a3074293873d128a025c424864d01b21dc417784ff046a11642514031949e17a456489cb029e141c55580298fde2d544648c490c8625140be815d0e3e1c6446382d714e6298c29688f70519007e5ac818f101e2aac15c86b509761fbc3c080968003008401c8725003e0004010803916aa0294018801b094a12e40e880cb1681007e01c80a500022e4c0938b55004212e426086b315de02ea000c1850d6a029401c8b55004200ec2b4800112b2007c01481e316da1eb4072871115dd00a600f818500021ad40528031007200842528b5515de2d042c480a6803f063c0c686b5004200e45aa80a510f200c44018b59027a04fc093813b14ce007c05e88030a862d5403a84a510f217a452480c1137600a42c489a1089e015c05c40bd96ae08ac2248b5512b208843e989c481732b9439b40a580622d540108b590072006c25c80a50dda1da40f180b9097204dc09d811e817307440df80b9097200842f48adb14923254678802b0c4e179414b86470c220a840b4854c81732d5c1af80ac806300040188b55125a2292053cb5510f215a44ac80bb0d961da45b6403196b200c45ab835f0976008401c801b014a02e425d8b55007200c41948b57004215a44ac8137027611242268a53014d02e60df80ad8fde0ae43f8879d012d029e5aa806d08d60bc447a8b46814b23f415c4031806200045aa892d114900c65aa8039192a292456d85e9097600842b4800112b2006c01884bb026e04ec08f40318062074c0e886c30e1a00ac6788c490c4e0a5c2f28643022e03fc2b9403186522b6c5aa856912b21ad40c688fd058e11244778031014a1da40f180f6814b2db4056891101ca26d201cc0a510062d540108a5b097200e2042c155025e1942040ccdd16e101fe5aa81ce80eb2c4453987e880730ae400d8b59014a0ccc5aa802112b202e443580cf16ae11ac11981b10ef202041af8085031a00e405e894b03c6106c0468203135d00e60678b5716b202e41af82b900fe01cc5aa801b15de0ccc04087790aa621ac0108569014a1ad4527803903b62db4101898100ea223c39b408596ae0d7c235855310d60ae45aa856908c206fc447879d0d9e11fc03a845680731ad45aa80390ad203f43138b570ed20214053829d12a5033e0528b55039d032e4ac85890a360962034c17d00d102e615c8b5916aa00840528803026e02e45aa80a5039d02e65ab81b106be2bbc5298a67149e204c05c87d313f2187455740a589722e2c40540a1949217a42f28b33102e02842c88595041e0e2c0be817f036e3122050c11d0ae20a6c4f680688057256405080a50a3618b4073825880030084000872500422d54000850500562d5423a84931605000625c800081833254313847680eb0bd403a40399122158a00fc99306be1522000c01b0402014c000826108910006010801b0b76080401c801f03b61da40e8817104c22d6435a8b55007603dc5ab835f10060724544863b0002189c0658a91137a0a6c32585150fa6117c3b040bb96aa2a242b480fd0c4e032a00fc01f16ae006c09d80210b760804029803901762d641af80c1027e13043598b5515de032e0e484a510062d5443c856901fa1cdc37288f111da032c05085dd13aa26ec3758a4d11ba0184588878708f5032e4f482e0818705d421d40c1837618ec2248b550d6a200c43c856912b2030c0c78551018202f2061c64b0fa61d743d1857501862b945798a9111da1d943b389b5160e018431f40c3839200ec4018b5510f215a44ac875d0f4615d414d8ae515e62a444768515024226d4123871900c2113c46e8b42817b0ca4061401f807202ec01d8b5510f2006c09f80210ad208045ac85bb12b217a45248c95003e006c2dd8039040202ec01d813b00a6008435a818f0376112456d89bd14920ca4529831b018202b428580bc803f075c26081e703c22e7c3c280d301ee053c03982110652312414d8d0d0a360ac435280d501ba035c06d85b3087a1bf441887370fa622ac1af801e8187294c18d40bb803604ec010820100a605c4226844914a61b4c06183028073098405d8b570072188400d85bb040207440b8805305521ad40ed8b550c7629242f480210ad21da40a780cf08e6190c11188c68177006c100803903a205c40108261010b2d641af80850c7502c6214825d17a900e609d813f06662d6401080cb16ae292401c8375101e18ec03683030176343201cc01b0056032c5ab8a490bd20804029813b055204fc19980210072021431d403983ae13045648039166a01cc05880bb0e96021453340cf84522d543ac82e915de01cc05340cb96aa008400d802b0402014c09d82a916b22564383835f14ce223c4e287d30c9502e609489250fa61872053cb55029e1e44381859d118e1f0c600408582521f4c377402b803600ac05c8b5680a704dc0c681d0804312e40104029926e1d9c39f40218036033c5a782010052006c5a780210dda063c06781370c5100a60ed805303a100865aa802115ea))) (q (ReplayFast.packedGroup 6 0x81c5aa80210ad2007c015887912a200045ac843104d22dfc39b86030fa623d41db83c507860cac07088cd067629841ad82af0ff2293c49a88b90d0e015c2d68c4a80632d5c56d85e9149200c44bc8a16804f00ac00f803b027e049c5c980430056007c0108b5510f225440008b5908620d7c01384970fa62712013cb55004e2bba021cb5714922d5c2f48b5510f2008400d86ed09822e7c3c28aef0e6e0f6435c4027826e04ec224801b00761bb40f081e71726049c260802b16aa00842b4801f12a22dfc3e9887907b21cdc281813f094a00045ac84310ff2293c013804302b2111c20785e303d61abc32c8507052e12540e3821d144a27e43c38b0900a9010e5ac835f0652095418d8341067623341df84790a2e0a9446240398cae231a018c62716ae29242f48769139616b462485e500d100ae5aa801f111e008400d803b006220b40e88553003e1fe45278039003600ec37681e316b200040188a4f03a2080c01081bf105a154c5aa856903c2079c3b482b9003e2544218825513de0cec01582a106ee04443a78aef0bd609a430e80850fa602041dd86b1153a23341eb8b570e8619d44bc80528057094c00d86ed03c6293c3b4892100860a7c5ab8ac9005620a43d78627139500e65aa8aef0d6600e2029c627182d00c65aa80210ad2006c01d86ed03c60c9c15c801f12a200045ac8431027a04fc527810f00a611ac57786b30006115c1ec80310ff22672018c769128a00c202bc20716aa15a45bf8503010226040ab821e80772d54577801f111e00ec00d8a4f00ae16ec00f87f90042061435a801b0072252a02bc01f16aa00845778a4f16aa06142b486b514121e040c884b1115a17ec41581088073081c5aa856912a2187404086cb130222b40ab803880a72d645aa835f08d62bbc30e87370fa60bac2e682f680772d640c6818f00022482015cb330eae183200fc62f000300845aa88b5003e2d54447801b0056049c00084b90d8500a65aa85690fde25640408b7100c2256a000c0010056007c00d85b103f6081c2dd8a4f0d6a2d5401085690fde256457780290e721b2c456898110c600e648b821e803f006c01584b9024e1b0c00f818f031a255c262402b805600045aa803b10f200e425c8052807700ac0008a4f0fde020c43185091066244c010800100562d5404185150fde218c3b087c9149e14244198459046a25644ad8a6300762d6425c801b0042015c28a8b5500ea256437689391266242c5aa802100360ae448b825903a204ac23580c90149020e5aa802b111e12e4029407f8b12131a029c01b0056007c01d802116aa01d42b48a4f16b21fbc4ac86ed00a600ac03f405396ae0d7c57780fd07b2015c463808103a2014c09e813f027627e42a182a915320b5437880e90111015e35886af1892189c28d8c16807700845aa802b00ea000400f8b590fde1ad40c2808316ae0d7c050835310f200e401d850d00ae231c3b280a715ca13842b740a796aa21e42b4895901fa238c38785f113d102865ac808316ae0d7c00081850d6a2d5401085690056293c3f7895908d60284001851512b6218c22c850914fa1d8411a8833127624e44998061015a224c46c805d0e1e173405340ad94c62d5c23586b516aa01d415c80a4814300ac5aa80a1111d029e30186e0814b2d542b48aef05d21cdc38887711a4102860158029830a1ad45aa802115de1e04014408996aa15a457d843f0e6e0f643b88442810700ac5aa81ce8057006c25c8b59004200ac0418b5706be0284052801b097202843768769003e00ac1a98b55004215a45278959027a04fc2d58a7301122d1a052c1bf015902860418b5716aa00ac25c80a1030a1ad4000802b0072007c1a98b55004215a43f78959027a04fc2d5854314e62d1c10487710da10286052887c810700ac000815a80572d540108569003612e40008a4f003e2d643f7895905720c9c015801f031a063c4ab84c480571bb43b480a7003612e4376876916aa00842b48a4f12b217a4015814f0c4620b40df80848057006c25c86ed15922cd403985e90ed20c9c5aa80210ad2293c3f789590106057c05c882d03a2154c0df802b01422bbc134879d0176070a041cb550105029e5ab835f08d6032457780a7000614544ad886308b2142453e823500ba173437081530c06188c13440a78572006c25c8b55004225642b482d90d661bb43f780bd08d61da452787ef16aa04f409f80a7133a268c22b849d006102f60e881bf01022dc436788ad112e029c46384a30f86146c4e0846c81771f0c1d340b9827a04fc4e585070ffd029e3f782d9155e225c46a40398fde2632014cb550ad20f64638401f962e2d640148b5706be007c00d84bb004200e405384bb007200a45ab801f16aa029443e40a7837e02b2052cb590002006c35a835f0fde008402b876916da025c15c405796aa25644778a4f0ad22d643f781c905c6153c281875d0e3a08e447989bd0b6a16dc3c88afb15ca2bcc3e98ad915aa13842d28a6311720f2c32082d080732d5400f801b09760004010813d027e049c09b8b930276112401c8b550ad212ec3f789590d6a1fc464b8aa3168e2c3c60e814111e223b4326848080731bb42608aef10fa2d5401088310f921fbc0ac8a4f12b2140c3728107028100a6000815b003f006c25d8b590fde008415c801f0052) (q (ReplayFast.packedGroup 6 0x2c5c00d84c316aa004400a801300aa0034672832705760c5c2d1806d00f632045778da10f3a2c14587829f00b2293c0008b55003633945a98eb91902355c18082ff091a0b146f08c6307de0f7c29f8e7d145e19741938ecd05820a240c48323050e09ec7c1846f08e22d2c44a862707e2193402b87d9070e2d642918f5f064e006c18b808d0b4637846ab830105fe12346318ef91d9a2d5400087690822009c0f08327062e0d1c00b80c31239009e5a78ce70ad2098c0138dab1e92326401d405980b2225454a86270a7a286c0448b55149e168c5778769128a01242084089930e07545a7820712b622b436785fe80b300045aa8b531d72355c18082ff091a0b1400d8de118c60fbc1ef853f15de2c5c77c805509861e745828b0f156e025c56482071e9207543b4853d143628b405380a5075901263318c9c80770cdc02c83a880232d54000801115d600ec55e8897112a189c5378acc80772d5401d8c2e807f1cac0018ee3164a0b242e7403b800200445aa80750986124c01d8b4f064e00fc3ea853c807f01545aa8001002201d400d84c3092600ec5a78a4f130e07840f3882d064e00fc5168049057a13946a283190642141c3f383ed068e272c69d40498fde293c02a801b000200445aa8075092600ec5a789870ed220b43e88a6f15d6118c564804900c60a044b383cb02f213641f687a480932d543f387a506d605e201fc7ef14de353a01dcb550fa2099411f83b515161412008cb5500022d4c0088b17036500460d9801b00aa0004261879d0022293c75c8b550fde00ec15080a10a7a2bbc50d803f040e08044568b4f12b21b3c2bd8085112e2a2c61b8bfe807f39a400d8de11aae0c045ac8da105fe0b141f080550002130c050848d18c61c0429f8a2d1436046415087ef160a2c3c77c8a4f16aa07440ea80630ed2078401f82bd151613946a2850707da272c26c8f49002e029c6738088807f006c00084c303aa1da47348de11aae0c046d082ff058a0f84050848d18c61c0429f8a2d14362d5457787ef0f3a2c145878ef9149e0c9c5a58ac91e9202946d58c99014e1ca41358b4f12ce1e043d28569115a02b201dc7ef003601542618b55007607ec5e9853d0fce351450d87dd0f4a0af401f801c807700443f780550002130c3ce8a4f1d722d54577853d0fce351451687a5057a246c2398ac900760804042403b80361f9c3ee803f1a8a0adc15e8b550f4a06f408c8ef9064e2d6400081d103aa064c3b481e1032e06640ca824506a20e34024803b17ee12bc025850b119a27144208152809339a400d8de11aae0c043828db705ca0f846d082ff091a318c380853f1e922d540008aef16b2148c7af8ecd079e0dc419b87e10092180c08588cf12122d8c6078f7b04fe0a8c1278673137e3d445968ed71d8202fc64c8dab04c612c4674404996b210a45aa8aef04860254247809d01260d341dd813900921f4c05189c5069d02f6218811503f6293c4288965052a2d7428586210d261cca05dc1e1183d02e65ac8315180e2fdc2d18341169e27144668cc2816319dc258408981123262056c49d0211029e5ac85231ebe3b345aa83cf06e20cdc3f080bf1d823b5c1cb8b63181e3dec13f82a3049e19cc4df8f51165a015c07c8877023502966ab82da814306045e9401d96b204540d28aff13c61f4c2e689c50039004600880a1003602940c08c0914ee1fbc51d40a58142293c05284bd0c42191a052cb5900aa02c431086468143006c02a801116b2130c5e989b106aa14f2008cb5500022bbc0088091962e223c55e40178642308c5fc401196aa00043f780a5098600445aa805516b202845a789590ad21fbc527800115de1acc2618b0f160a005c1038b71115a1b3c38f8085057a225c44a8a8b051e024431382a10c9a0a5c28d81c509a5005e2618b5500aa2d640508b4f19ce3be400b82bd012214f200bceb9003637846ab830104c615542468c630002031c02a8da11b563264327853f16aa25643f78b590a463d7c7668b4b09aa2b243e98f49002e006c02a81d116b2018c09a84090a79005e14a8a53016221ec01f8f830b7e0dc419b8283181e2d8c4848b25119e1a0c2e6810b12b629f41dd40118022005c12d87dc814b2bbc3598abd1746225c44a82c111a902165aa8b4f0ad21acc5778b71040e2d2c04086dd0db20212050ca4f00022bbc00d820104c20a5415080a5097a130c55e80a10c8d02961508a4f064e07440ea806303ce07840528473159204d40928285063e308c18a40a596960af4272828906422fe43168507068e272c69b40a18c5a1392044c2631b55020e11a823316ae17a45648bf280eb223c58b898316d501a676082831dae303c1cb8b6280c327a452f40579a460e5407c86a70f25014e414805280ab04f429e405393960ca461584c30fba0a1c12d8386804f1da45aa85e9139617dc0a78507175a268c013859d0f86135a021c9e90ab100ee1378b5e8057151c4da40278ed2078c321817d04f100863b481e31935007e7c1853a8003006c010818503f6009c000862f003e1fe4527802b09720742018cb55111a0762010c02116aa31f400f402b827a04fc4394027800218bc58b401f8972006c01d802703a20804103802b003e00842528b550ad2254436186ed00622d54577801b00761bb40f3802703a207d4101820103f6) (ReplayFast.packedGroup 6 0x18043c0855c80d332141cb405980b22d5202fca4f06f5015619e805480b3223c577873680af09ac1a1854080ab0c7418d40538a4a21545b340518c6a29045328ca8809b183c760401596ae3d242918014809323a414d403f94ee25dc4018b1700732924273402982da2d3a013c0f301d62d5457784e50ac2249c5fe84f080372d644c18c2e802f2c642f640118c0229e428f878109c50006000801b0022049c2658b788003000400b8b55004e2bb44c18029157a13ac2d34029802e00440138b550036130c50885a708ea2d3a013c001004e2d4c5aa4027804e0004359802916b2005c0088a0d0a7900a65ab805f16a9009e75c801716b210c400086b30e0a36dc00d8011024e37842618b1714223be45a78ce7064e252c361818b108a2a2c0ef8c811182081c172806f0222018c6d08b551d9a0bfc57789d10ad21b3c246847315922dc46318b571e921c841f781ed141a00fc09180b91f06038c12a8e690e0214fc3ec8337004e2d8c48482b3193200a46d540178072005c3f7800113060124026807516a901360008aed0d662e8c55e8d4516aa165c44b8b0a8093004400d84c3162e284446f8b55169e1eec23a4017802e0004359804916ae017c5aa4049802200e45ac853d097a221a00bc01b00220004261894b040e28445a78b05161e2c5c01c86b303c6237c2a087bb0b462d544e28aef0ad21b3c3e188b316e2020407281570fde1eb400b403980720fec29e403b95de139455e403980360044508894b040e2d3c3f986b316aa2bbc36788b314ee0082014cce719ae05ba013cf5f16b22d5c7a48523077100864ac804c802f293c3598b5515de15a45b8871912b227444e2802901a2087c149824c80231fbc01080170022264c0008a6f14760fdc1fa89930d662bb45d188df00ea2d52010c001002e2d543e88a6f0022264c0108b57035e0d7429e402194de2c5c2618ac90bee118c3dd889711be189c1fb8616803b0d0425983d2802f00745ab8a490002005c008899316aa017c36086bd0ba223e200ec01116b2005c1ae8993149e18843234017802e00045a98b54802f005c00d8b1709862d6419388c1056e0aec533801d014202f200ec01b0002130c58b8017064e230415b82bb14ce355c180801d058a3b345aa8a8b1d723be47af8b59002237846db848d0e0a2d2c6318ac907de2d5c7a4835d06c6148c4178a4f1f0621ec5bb896516ba39a467383150e02098c2d1853f010a36840ea8dab0146326466b8cfb1ce20acc153837108060cdc61e8068802f2d64008801716ae0d7429e401d8602368417f40178f3a29242f48b17098600e400b8201169e00843dd8aa116aa0c9c45088970ad2225420b8627003a09241178698804300045648b4b16a9005e01c8ac90bd2006c58b84c316b200444c980490f760cbc46f807700420c9c1b18383070a00ec00b40219a262ccc10d80210c46009a010c011132600045648b331a26006c2618b170f76237c1fb80770fde29242f48021026e04ec1bf838104ee014c13a404980022b245a58b54807704ec53384211a6900e65248b590022264c4b9835d0a79005e0ea82e700e62812008c01116ae000400b897715921acc2d48b54802f130c58b832700721eec18b85a316aa00445ab8ac90bd2331410d8aa10036130c02a879d149225dc40b8743112e189c00b8b4f004215a400e4039800200445ab8ac916962d52013ca4903aa0084502815f0c4d008601081d4803b081c01c8b70802f00844c340159ea23dec4df827f0ce6093c151401395de0242004cae700110046009801b16aa015400a87bb111e004425e81ab1a8a02840c187e68023004460e84c4802b2d5457787ef0022260c5ac8013022a006c0fd8055002a12f40d58a150142060c0d287e715fe1e943e9801d138a0cd200ac011183a1312009c00116aa2d4c57780111322263c60e801b00aa009c0068013053e0aec03686270ffa28bc00a8017097a20e413588db0b4e02ec64089ef169e0d0419d873705f60b2a00bca4f16aa2bbc01d8a34802b00040088c1d149e2644013829f0ffa260c5ac898f0c4e10d45aa801b00aa012425e8a15033e005c6d0888f1df20052024cc1d0989009e527800116aa009c02b84bd0b4e2d2c024801b00aa015c25e80bb004e2d542d38011145209ac08c898316b20d842188a4f064e26444c782f3053a141c14a8111017201641008051130e05943b4835680b32d3c28c8c1680af004460e84c48093159c57786b30c422c8436e86d90cb21984331849a807702c433b867b02ce33da013c00116aa00444c18b590036015401384bd08522854514819f002e223c77c8da10029009e0088c1d0989005e00080110fde293c00d80551b42005477c801705e62d544a6801b15de1acc283807f169e261c3b481eb0092195200bcb5515de1fbc4a688e90d66159c3f78d3c802b260c7af8b590a463b345aa8b531d721bd473e8d57060236dc38282e51bc239a41f087d70a7e0bfc2468c63079e0dc44bb8f49002a36ac64c80bf1d823b5c1cb83e50fc21fbc5278aef0d6630745b18c0f1ef609fc169824f0ce626fc7a88b2d1dc63b9448288ff116e042446389670bea197a00acd5705b500460d98b170036130c5aa8011002a004c02a800d19ca0c9c15d83170b46320403d865d0f3a005c46887d108b619e40fb4017949e)))) (q (q (ReplayFast.packedGroup 6 0x2d5c43480fd067611a42f4897716ca25cc695839907a204245d689a501de2e42015ca4f16aa254450482f301de15940564011802200ac5aa8a77064e0ae43f7841716aa1f44427851d0a622bac08d401180562d543e8800114ee188403a853113062bac3008011050203ac5a7802d135a293c605805f023a2c1458787a512920ff42cc80a301c900b65aa87f3100e17443d2840480572d54000862114ee1a14016802b16b20c9c15c8417007200ec5778b550d66033c042403996aa29dc01c860715de01fc3594039830a1c3401c403b94ee1884095403986de29dc31082b90fde032459e8b5708e625dc52485e90072344c4b9814f102900b629e8b5516a60c9c75c80010c4229dc342872b15de1acc3828ecd1ebe39f46b48d5706021b9c06a869709a200b43f9825f1cd21bd401d8a4f04e609c41fb87f316aa2bbc35980010c4229dc342802b16b2258c386803f008e317469987e714d62c643be8093054217ac0d9865b09ba263c348868d0a0e0414073825709ca1e4436b856701a2092c06c403f8d6600043108a770d0a2d545a781630a3e00243b98959185a214c010817b04a202543e180da8077123403f81290f8200842ff8ef90fae33a420b8cdb024e1eec6598b4b079e2b244848f4907ca2d8c6078cd7002a04941f4402d96aa2bbc35980010c4229dc34287a5021e04840248b5500021e9453b8b590c421a143598aef005600b45aa800114ee02a401f88071456289c01d403f8002188428f8781108629dc3b98b5500121e94429804310be237c36b87bb169500b65a7804701e607f407d86070ac21c741568b5706ba05e406887d302fe085c3c885eb005a2d54000862114ee1a14577856101a21674766872b16a63ae46b48d5706021b9c34b802b169e1b5406a870519d2049c65983ef07be336c0798b57023236840fe8b59041627c435984d100aa15b45e08cd703c2068c0d2819b0922026401f830b019900b646f82b714d600b42e684d907d62e3a090c807100228ac51384ee821f223c09040fb8ed21d7c0ea40f3808e1acc0268a770ab6174c3f387a50bfd015658c8a7701f501362ad85e90726250a01fcb550e560c9c5108a770bfe2d54359888f162e00fc7a48eb91d9a29dc0798731190e16fc48483e501f62d5c08c8f491d723d7c5ac8de10ada100c0f0804d00aa3b5c27c840d0dfe303c1d0801481f703ec3a283cd177501565ab835d04be08cc2048055021e0ffa01fc0470ab600fc2e988e0819f2d5453b82b90fde105c5da80ce82571fbc064861916ad04463ba8afd103d00ae29e8143028a00ac22483fd16b229dc5aa8b7d0c0e2e2c01f8b17159e2d5c5588aa7019201fa015c3fd0286051453b8b550fba04a452787ef16aa0ff41fc8143028a29dc3ee87a5084200fc4478b1702222b3c16a870b0d1e2d5c5a7898f008e1cd440887d312462f0c2878ae7154a2a3c14b8485005504a63598128809301fc02441118002200c53b8621001215bc28f81110ee60e442bf404b83fa34cc025856c81eb2bbc359856901e904a6577807f0e15041e245810706f1049e6b48d5719260c0426883a31b4215f2092cb4f13e233a46d083e28147174c02387e70145034e6b48d571926378418084d107463684069412386020e8c34b8da11a0904863dd88de823f0c9c24f8875191904763e88aeb14f233cc08dc4e502f1028e25e856d11be06f400687bb056e168c5aa8577048222d429084a7169e15ac2e980a2822f108467e41158f5e2eb2088c6bd0d82147c1098c16821b2d644d287cf021a3332039c0731aa1043e5ab8b9507561072067c7c313ad02de35988c70e122d5205ac06d060602dc05a40318c421e04538860115ea124c01880cf059a0c146248b0307b20f52085c6a916b5041e10384c081ff2c6c36640e78ed2039a07eca591412187c2838b4f1396220207dc847159e16342c782f281d3016c07440f581ea03c40768781013503e657783d881ef1e041bc40cf8c4229c406740e595ea03dc072810881ef00044b3805b1a0503ae3b7852881d3232c0e9408f96ae0ecc363808f16ca10542e140438fda30b43c08a090a3e309c3e48043179d039663e8b4f0e3a158403f83091009038e395839514d22452029c6b316aa01fc3c0856912a21c241ec84f30e321c7c19889c90a26142429b85bd06b2014c5ee83ae81bb35a46ab8c9309a21c146db84031b422caa06dc6d703dd028657780a081b32bbc37c8cdc81af2d5c2f489a714b214243c640a381462c0206ac6970555034e2be8826818f2bd468189190501030e0f4869e809b39f4026401f873a0e7c06183b1049e031c00f85231eba267a067c66717960db2065c2070ef6222a04ecb1301f5026e463829b0bea1c5a04cc09d0136026203bc0eb00ed007621781ff0039003600681f0803f3df400f40c79ef6007a061cf830515030629f8370817f0e245ac4015802a2d5a05ec7750f1502c658880b0810312ac04040bb830214ca004c95d001102e65608ae1157d02c653a8306814f1cd40d440a596ae1eec15d8421169620bc2398bea81431acc5ed40958fde2184531895e81272c64332408992ee0222048c33b03e5023615b897e802b2d647af85230fc20052044cb17088101de07986b300ed021603f829a81030c940f2841880ff158438e8b2080f7119423c876a80ef) (q (ReplayFast.packedGroup 6 0x1c0078b4f141e2d542d3800b002e00140078b4f000e283c0f183c119c206041338116802f1acc5a989d115de1c6c2fa801308e62b246558b57025a08c421081171a6a2592007cb5501ea002e3f78b55000200343598005000e078c2d389d115de0e44564832716ae002c31a8b1914961dd40bb898f132228341b0802511820aec589801d001e009c5a7801917de2f9c5288a770a4d002e003800d16a600142d386b313a22b245ab808100022bbc7a48327158a3ae46b487051b6e002c0f18de1002e3be446082b705762c4c5f88ecd03aa016c00e806300de36841c7848d18c60fbc0108e690e0200a42f68a3f10ce13dc5878719169e33a42b389f10e5225841028789117e2fb415980c1066e007c3c488bf17da39a4061840319ae1a6a00fc0691dae2d8c00f8b2d01c6023c44c82dc80532d5c5ac8a0d14ee353a013cb19149626444c78b810089009658c8635158a01440588afd085611542f3402195920df45ab401d864e230415d8c8112ca2ddc01789d3062a2d3c29085a30ad2134c24e802a802f00142d386b313a2001c5648b5700ea2d645068b1709890036002800703c60c9c5aa85a7001a2d5c00b800d16ae00145aa85a7000e2c5c03a8b59141a0d8400d86bb00a20e440048b4f141e011c1b3401791820adc15d8b130ada33bc00b8b59141a02ec5bb803b169d002635d8635162e00243bd816b0b160dcc3fa843880372d641b080bb141a0074040832703c62de40808639162610844b1806b00ce01b40eb81ad033a297401981a7015603840a58147134a1d24518829914fa3342006c00516aa001c2ad800d16f204040968c80801b001c2ad85d701110016002800d057100565f7801917560312006c001001a18d40028a77000e2d5400d8bc50c662d3c5dc801480372d543f78001001a001453b800703c60c9c20b801b00421b6c356860700fe2bba010c63514ee2d3c0148b61185a00942c38cb10b0606e4276401b864e105c002800d14ee001c09980150d5a181c03f8aee802b18d453b80150c2a25da00acb5701922d642e0400d94ee1fbc6a78005000e04cc37d800d03c6016c00886b314ee2d540748aef16fa22b4303401188a60b0a006c005000e06143f7800118fe2d3c06586210bae29dc5da8997169e147c5aa8959107e157c0d080d0800b2d54006863514ee2c640038c3916ae07043f786b303c622dc008832700360014003800d004a2c643ba86b3108d00162f7852b1462263c4c8801917de170c04385cd053211cc03c84d9000a225c27285eb118e266c28e864510462172006c6b3000e078c006863900b615b431886370fde2d5401388b709ca1c5414d808b0f8619a424d82dd05e61e9c3c7400d8fde29dc6a78021064e2d540068b570fde000445b8aef002a1acc53b8007171a102c0bb807f0e2a0d74487829b0b861e94510800504e60294167843d14b900863f78a77000e081c4808d4e801b2bbc00a87ef0d66001c3748977001a21b4050807f12021eec27284170f7900563f7800114ee001c0f18b4f0152005431c86370ada1e043598b55004e03d4010401596aa2d3c000861b16b2147c3c0800703c6058c00a802d006216e41568b790202003401a814d02960c9c3ad8be480632d3c28f878102c600542dc80b2805b147c3c086b315de01fc00a402b970602ca008c635169e1dec0084029969e1dec01440158fde29dc305808a802325640008a770fde00a401287df1961003661c800d0c722de2006c97714ee30e42eb8614800f0004003868b001a1884083896706f2016c00882b10bea293c28580f70fde01945a78a770a4e05145aa80bf064e02cc210804f070d0046003868b001a0042009c6b30e360ac438a80f515de081c5a78b21068631ba008c5070c42259c52785e301e203b45ab8977159227b45e48327175a01cc4da40078022001c5278545149e00045388621064e004c0008a7116aa18840188075169e2a1c1358a391305004e545898300261acc4c18b5515ea1804310878100ee2464063857907a9004e5a787290fde28da006ca4f13c9001e29e8b550022169c577800704d618841938c8d093e02c401682d500a62d3a003ca4f0a8a00441358b5515de169c193800d00222d645aa8b530b4e1acc4e88ac916ae0d847a48327006e39a475c8aef0002293c2a2872b04d63d7c3828ecd1aae0c0437384d11ad2004c58b898f132200ac0888b4f19d237843a3812301a627c45988c630c9e0acc15d8cdb12121cd41f2804b1b6e03740618cd71dae1034607801507421bfc6d08006801b176c18a8b4f0b461e042b4849d016e00e4006403786522d4c35985a713a2020c0468473159200dc5ab805d0576029a01dc2df163225f201cc18103062e6435a85a704d62fdc5ac801d1a8a015c15b8421169e1cd402080fb00760d7420f803915f611f448e856d05be2c640c3403996b20d74135841f02320c9c21380ff007201c40f080df015d00ee5278b570bd22b244bb804d17921912006c26b17ee2d6400e8d45001a0adc39a803f06ba046420f803b16ca11f401c403f8e1a18845ab85e9159225dc53f8cc501ae141c08a403996b20074466835d0072269408681130082108201dc1e10f6100e65b281b505f20262016ca4f16b20dbc2418185002209ac00e8621064e127c15c80c9023e2d3c03d831b0c92) (ReplayFast.packedGroup 4 0x146468b1f0c6a001c0f189e116ae119c4c18c0d04d604cc1b2841f13de077401e809080132d64447800516aa002c0008c8d163e0c9c31a80c916ae25dc3028b31169e1fe45d886ad01720022001c77500032d540058005000e078c00880010006006c359801301d21c5409880bd0c76247c4618451046d000e0058005000e003400140018016001c0f1801116aa000400780050016001c006400f8d662bbc03f8003002e2d5c007801d132611441af8621017a313200ec6b3000a169c005800703c6004400e87ef1186025c61988ae803b002c00381e300221acc00285a7017a1fbc04b401b8016001c002800c801f002c00381e30022005c57786b3000a169c58b836916762d644c9898f132201845a78a0f16ae078c008832717560d840074017800a073c19388c08007002c0028c8d0e262d54002800b191a073c5ab86b30b4e2bbc5d58327000e078c0088b5906c20d7c00b8b55000a002c64681cf16ae2d641af800700461acc2d38aef17560c9c03f81e300221e04258856901f20164384860301360bac39080030b9a0a6406289a502061d2422581490d85005e5a78a0f001f042c35f863b162602d403e8035029a0312006c6210bae323458b87f901121c9c00d8b56801700140058b55002e003c3198b4f068634040064017800a))) (q (ReplayFast.packedGroup 2 0x119c0048001191a1ab419381e30006230c230808916aa2bec23f84790c66003c00c8bef002a32bc20a8a850eb602744b2400f969e162c1f34003801600240028c8d064e000c00089ef16622d542d18b4f05da18cc577858b09bd00365ab8005001632345aa81ce801300140058c8d16aa002400581850002) (q (ReplayFast.packedGroup 1 0x40058005064e323400486ad000e171c598800316aa2d3c04f85e0800f2d540038005001632344474007800a2d64006836100160d7c0038a0d08d6) (ReplayFast.packedGroup 0 0x2d445a68001097a14f2000c00b0572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000000a0000080a0001000000000000000086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000000a0000080a0001000000000000000086000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000000a0000080a0001000000000000000086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 156, 173, 175, 183, 205, 207, 235, 243] 0x808000000a0000080a0001000000000000000086000000810000004000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

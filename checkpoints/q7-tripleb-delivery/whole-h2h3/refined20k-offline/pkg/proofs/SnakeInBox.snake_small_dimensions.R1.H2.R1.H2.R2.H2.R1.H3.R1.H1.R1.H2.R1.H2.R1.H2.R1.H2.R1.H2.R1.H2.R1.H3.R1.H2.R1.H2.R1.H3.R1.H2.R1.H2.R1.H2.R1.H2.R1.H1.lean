import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0xc21742681d) (leaf 0x129822))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcf597242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x10a163) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x87)) (.fork (leaf 0x17a2744a88d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdcdb2362)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10aa13) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x1b62744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3946686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x12620c09803)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c72869)) (.fork (leaf 0x20220430841) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689510))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c71863)) (.fork (leaf 0xf21d42a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb355f2bc)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd2d9e33a)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc3d802fe)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2c45788f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdfdb824c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466851)) (.fork (leaf 0xe61ac33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e470881)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10d18f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12581a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcb58f240)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe5dc4250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1742a81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb155b2b4)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xde19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee39c53867)) (.fork (leaf 0x102a03) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619430))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12689c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021842e821) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x108177) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20230440841)) (.fork (leaf 0x1622a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc758af)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120890)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba24c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234448851)) (.fork (leaf 0xe619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b44682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c4778e9)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x109159) (leaf 0xdbdb035e)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcd593242)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe6dc638a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122894)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5602c)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdd5b3364)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842e859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc8589310)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfe17c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb4561234)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x123896)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc4d82302)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b924c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e234466851)) (.fork (leaf 0xd619c31823) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744d88d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e434839) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x11318f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdb5af24a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x121812)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5388)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb255d2b8)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2744688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xee19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1d439863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e638c69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdf5b724c)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233464851)) (.fork (leaf 0x10218428821) (leaf 0x12c828))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43b859) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba56d236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd95ab248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea35462855)) (.fork (leaf 0xf61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x128820)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfe1dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043c871) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746689d)) (.fork (leaf 0xf61dc39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a626c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae354698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x85)) (.fork (leaf 0x17a2844e895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdc5b1360)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xce595242)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c728e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe7dc8250)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742a84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x115197) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac738e3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122814)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469853)) (.fork (leaf 0xde1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x13a2544681d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c436851) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3945686d)) (.fork (leaf 0x10f18d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x102151) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xc217c2781f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11a804)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea15422815) (leaf 0x123816)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d877) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc4581300)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xdfdb836e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234466891)) (.fork (leaf 0xd619c31843) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e460881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a839) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x11018f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12589a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe65c5250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb1d5c2b6)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6604c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xdedb624c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021842c821) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b875) (leaf 0x125643274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb9d6c236)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x133836))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xba15426845)) (.fork (leaf 0x1722a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61b43584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc9d8c240)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1be17c2d81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744680d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15e29c4782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe0dba372)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x5)) (.fork (leaf 0x1422744a88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10c16f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b45288d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdc5b124a)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcdd94242)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe75c738c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12681c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842e851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x106a0b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd7da8248)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235462895)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe3dc024e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10f1cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x139842))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd45a1246)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11f80e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1cc31853) (leaf 0x13583a))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe05b9370)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233448851)) (.fork (leaf 0xe619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c460881)) (.fork (leaf 0x13a26c4681d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e42c839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6589b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2c45688d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x114a27)) (.fork (leaf 0x11518f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdbdb024a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x121892)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe6dc6250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xc217c2d84f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b42682d) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1d439853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e634c59873)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234466891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023f470881)) (.fork (leaf 0x10f19b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xde19c2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10210418821) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe618c29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1288a0)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1be17c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1131a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ce19c23827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x20220438841) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c578a7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdcdb224a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19623445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xced96242)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac728e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe7dc838e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18742f04409949a0ce4556833486730ce45264407882e293204dc09b0bfe29221e9ca450f360f4a201c4fb14a10f5e52188d30c46192a1e9ca450b32265c35e42ed85da0b9c11d43d1948e057425082e2879b29240a8825087972244578888e8793281c41f8888878b073452343c39226245411e43bf8c9e290a1ddc51f09ed0ee647688ef14b90ede2908a1514910ebe44c83ae876b0fe41ef83b386e20dcc11d43b183e221d41d7c89d04910eb63298a428757026412343a9821e044412143a7954a1d1a1d2c7df12ba24c21d1c83d108208f20f8c87103e221d21d0c33f068a090a1cfcee51de90b961728d22873b0b94690439b85ca347a1ccc2e51a390e5e1728d1a85570aac61c4395855630da1c9c2ab18690e361558c3287170aac61842af855e30aa1c4c2af18510e1e1578c26870b0abc6124383855e308a15ac2b518190e0615a8c0a86fb0ad4604437b856a301a1bcc2b518090dde0058bfc86d70b6c5d6436585b62eaa1afc2db17510d7616d8ba686b70adc5c542c5858a2dea1acc2c516f10b261648b6c85bb0b245b542b396ba0b741598b4e86a30b745a5432f94821802196ca410b5d0ca652085aa863329042d44315947a1682168ca3f05a1051e51d8146813b28fc04e430d814608ea185c2670bd621242f043099a6a1fb469b42e59a2e000468c42e38392291a170ca4700b22932167c917123208f215fca450d862b3436042b997062e142fa42b598020a0460142af983e30840afca4702be1a6c52442ad981e2a3c60842ab985a0a3c61742a997de2fb45e38a8b1791002e0058bdd17d5002e17082ad05b62ebc16c8ba1059e2e441628b81057e0aac15782b505720aa40058ef31de22c42005c00b163d0aa61548b2c85730ae459b42b5856a2d12157c2af16a90aae1558b64857f0afc5b942ad85b60b6415b82c505922f0c5e28bb117662eb45ce8b9f17262e345bd8b6d05c60acc1568b4d169e2d2459e813d16750b8e5ae80ff16ad0b8616d82d9056e2f645ed8bc717920b7c5df8bad173e2e2c5c18a7d17090b7e5e48bc717622a1c5d942dd85ba2ce412f8b3a85bb0ab459e42db97460a345d242d9856e0b3c5c742b785b20b6c15b82b3055a2d7c5b08b59169a2d3c5a48b3d02722cea16dc2c916dd0b661628b7c859f0b3c16482bf16e10b3e1628b7e85932d9c0018b68858b2dd41338b76857f0aac15b8b6285570abc1558b52855f0ad41578b42856b0ae415a8b3485730ae415f8ef11dde2c3a15fc00b16390ae61548b2a856f0aac1598b5085570abc1558b40855f0ad41578b32856b0ad415b8eef1dda2c3215bc00b16350ad61548b2885670aac1568b3e85570abc1558b30855f0abc1598eed1dd62c2a159c00b16310abe1548b26855b0aac59782ad055e3ba47738b06855f002c58a42ad85522c8a155c2ab055a3bac7748b08855b002c58b42ab964a0aa651f8b20801728ec589400980122b2c00542a780122b2400542a580122b1c00542a380122b1400542a180122afc005400780122aa40054005800a29b4003428f800a29ac003428d800a29a40034003800a299c00340018002299400142818002298c001426780022984001425f8002297c0014249948228f452c4243947e28ec52b423d947a290452a423b947628fc5294239801628e40044237801628cc004421b9452002a10cca270015085e512800a842b285c00542119372002a107c8f500150836479800a8413200400342018ffe001a0fac7fd000d07ce3fd800683e31fe400341ef8fee001a0f6c7f5000d07a63e5800283cf1f1c00141c78f82002a0e2c7bf0015070e3de800a83831ac400341bf8d5e001a0dec6ad000d06ee3548006837319ac00141b78cd2000a0dac667000506ce30b80068347185400341a18c22001a0cfc60d000d066e30580068333181c00341978c0a001a0cac5dd000506462ec8002831f174c001418d8ba2000a0c3c5cf000506162e580068307172400341718b8e001a0b7c5c5000d05b62e1800682d7170400341698b7a001a0b3c5bb000d05962dc800682c7161400141618b06000a0a7c57f000504f62be8002827315ec0014137800e15e40024135800e15dc0024133800e15d40024131800e15cc002412f800e15c4002412d800e15bc002412b800615b40004129800615ac0004127800615a400041258006159c000411d8006159400041018006158c00040fd8012157400540f78a5e0022072c4c10011038625f800881b7109c00440d785be0012069c2db0009033e16c800481970ae400040c9856e0002059c2b3000102c61578008815f05bc00240ad82d60012055c169000902a60b28004814f058c00240a582c20012051c1370001027e09a8000812304cc000408f825a000203bc0b3000901d6057800480e702b4002406f81560012036c0a9000901ae053800480d30294002406781460012032c0770001018e03a800080c301cc000405f80de001202ec06d00090136034800480970194002402f80c60012016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x13fe14f87b68617189c390830a8013128c00484150a8a156a0d5ca430c9a2b4c1d641a9948a06a454681aa89f7294427f8abd09f5119e233810a816b0a3405a45cf89fe2942280c50114a117363ae8a488b971d7c52445c98eb629222e3c6c51489171600087ce8aa3001440142a7854e1542076c0ed1485170e3258a428b83192452145bf8c9a290a2dec28d0c310cbe04d832e8577000415d45bb904e292a2dcc825149510be140813a85430a8421745b184ce01e2078c0f1148503a60748a4281d703ac52140ef81de290a18ec31d1495132612f8030839f073c523431b8636292a0b9c28f02e50a8e15184c88397072c52341af835e29122d7c1a9148901c60018070834b069452241ad835a29122d6c2810cd9092e1258a48849b093452442b1800e0ac2127c24f14910cce1998a4c864b0c9452543238646292a18fc31f149516ae3618a448b53207452545a58d7a29122d0c81f1495167e1538a228b13208c525433b86762932198c3311499161e4ec8a508b0b2744528458393b629422c0c9d714a113e64e98a5086fb13e4528435f84ce1782021c0090ab5010602180411496167c52242c986fa0d7c5fb8bef17da16041af8bf705522fe45ee8be1179a0b245d886251765160608b8a4286bf2f741af41a7834e291217cc2f9060208ea2bfca5114121ca4287457d818a030c11d457b94861e5c2f983be8af30ffc46583e08aef1c441d74575948e05fc0ab82e283c7291c0a881e3039515ce523815103ae074a2b8c05d048515be4c08af312f114de29b8b5a86bf0d7c5f2452d8a5a3ae22b6c52d1d6d0ae615c8b868a4f149c5cb456b934e26022b4c7e111c621c22b3c821149515961fc83ff14961f8443c45639d2626c474a45619b120d1c6c5455f99821da4661455d9bb2227c6ed455994960c7406b831e8aaf33f414f8cfa8aab333c6688cc1198632d45538cac8aa71d64524454f87ba2a141f343218642292a073ca4301d22a0c073454d8f2a1e0a2a5ca4b064a29c419041d183a2291a29cc29f148e12bc02c82e28a130564523444987c62ac41ee43bb949a0ba420b850886ef226c44b8a5c86cb0eec528435b948603c453880ec866f0fac20783e685bf129c0bc848085b7203416cc591103d0a7e14f8a46856f112452842b5828a123a157ca4b02d6060c40e42ad866e2932155c25f0b0d05160a28683148903d642488450479031e6c483571b15002e156853905560abc1628c1d056a0d941ad800b056e0b6416d8bfd17fe0b7c07a8bb317622fbc5f68b83170a031c3188a4281eb2e2c5cf837717622fb407a8b9286ef2eb45cd8bab17822f545ee8be686b70d6c5dd837705522f421b2c37705520d945ea8be900162ffa29ccc3b18890ab662c8c570a72311c1568c488a730b1460c8389072a0e0661d8c42858b0e0429c835f17d20b141b28bd68a732fec1af8bdd17c90d7e1628bd317a20b7c164c2b3176d0b16159835b17790ace1af85390a960b1416485370565152e15c8b888a73149c5cc453796ae016c5ac45359a12001c68545339a8600146a24531949a354417f8d528837384c20d8e148a5f14bc74589a11d1114be525852f1d12268c745452f948a3a242498e8a8a5b3ad42708eb28a573b541538ed686d73b740048ede86cb0d6c5e0836b0a4e0b645ce435b86ca14ac15c835a8a57149c5cd42b997060ae4521808d1709091e1238a4884f7330413d8cc28a4f2e4c04d8b948a472fb45f781cd8cc2196c12441c99496202c469858f103d029e52381c9014e0732290c8df11b2297228cc98f12fd14464998aef1269143e52889d115ee2762128c251149113f627e8a508a1329341d08243009e102227bca51140e242c4e844f39206241411e44e78d7e2912270c9eb0a1e294226dc1f703f208ea269c9e711f6276a268c79f050e2912267c483090e296a265c6511485131e53f8224898b29140bc8a450286075c0d644c384aa050c11344c182b6091a25fc1f900f112f621e843b047512ee4168837049112e643a8aef10ed12de1d0831e8963095412744ab848e093405484a984ae090a252c65d0cbe297224fc95f12b625644ae82490cae196452e449d9cce25847344499915222ac1244497931e201c4bd448f844229ec112405b80b62932135ccc104d6330a23ec6630cca297223dc5e90c9511e65238a4d08c6129c21683310392034c053824288df201411e404b8f361e0a014c807122e25ea013ca91039d00960258025004e00a4237810a88ef243c486823c88eb201c40f4335866a2932239cc75191511c6660825b198511be20b8a4c88db063c0da823c88d7224c56a889088d319dc33644339d3a0a8c74f40298052009c012804b0866119e5408106813b0f8455c83dc8053026c219804d003a006401480250022003404e44539b5a3702212ce210542388a050cebf08a5027604e842501420b5625c82d488c72934253833488b3214442c83dc885710ac764445388563b1a227c95b12b22972224c501154213da221ca450d7e06ec35e44418cfa092221fc50d03f613f221ac50d09f910ce20b8a4c885b291c25383c488573b0c1528ec488532af41f244278e661cc411e4195832a08f20e9c1d3148d109619c840905a31fb4168442391d6234c1f041a383460922130ccc104c2330a208c7e113ce24ba205c85d0e5e)) (q (ReplayFast.packedGroup 6 0x1b7e56885be8dbb1f942f988708db72b4c43c4049804a012426441ef8ace07bc2d046d9859a0aea36bc037099102561a6824280f7025403d46d59cb639ba369cc6f03d631c216eccc10ed6330a159cc5d07090aa615982a905b91b461cf804105711b3e6c986cd9ad235f2365cc6f0e1231c20efcc6f03be31c233dca450cf61c242d546c99c8e396a2a9c09b0aa51b1665a86c3992e327a35cc9170d711b06660876f198512666ec84991bb51afe4cb897a834321e40d088708d7b1f844c781bc8d731f542e242f785fa0bdc11d46b79c06238c702419b9126066c44446b58cfe257c49645f78bee17cc07446b39ba2379a03dc07b0b611ac669287e51a4d1abe02b865882db16940b685aa8d5b397c73946ab882e153a354c6390a4e10ac2ed838101420e52353c76704910f8e1f18ab307bd1a9664f8cb48d4717ac1af46a1841222420dec92f037a24da0c2c5970ace0614273469f9496263c34ec7e102df16840b785ba8d370ebc12487db10ed1a66286837c8d2f1f844fd88708d27292c2cc899f0b41125624a84808d23290c2f987a30b851a364fd85688d1702f405f823a8d0b292c245803f063909361258a9104991a0e4f38a5109c207ec27e4303840607fc181466f8b1e0aaa336ca43093e19742c981aa8cd708ec26d86668cd305040ac842e8ccf05040ba842e8ccb19fc12441f3926a07cc497466391fa23fc11e465f8fae171209dc23b09b604ea32ec95d12be09222fac5f514850f1652281db007a06a2013ca47004e0f1214cc99113090a46148829914b5196601980bf02ee132221fc43f14a1195e21c84370475194e0d28a95034d19460eb81db0485193e52282830282069a326ca5113ce240427c464b806a0604264430386060c1411d4649905a0d1c52546419c86397231ece431cad0e6671a8e090731180e6ef8df28bc336d46e745d79b6a37222eacd8f1b490c261848d788ba735946bc45359aca35fa298c5350a6117466638cda8b6f331c67045b58a9a32c22d9cc9b1961155e64d8cb687170e2c645437986f2319a299cc4d18cd0e5e1bc8c60870b3134630435986b2155c6c84359861214cc6bd430986120d641c283971a590c261848d6686b3166c1ac85d719e5166e2b285d519b915962ad85d31991156e2a685d1196515362a6859b193915361c5856519190e2e1c1855b18ed0e0e1bc838b18c50de61c18379189d00c60bc854d1489003e007800d04be015417680308a9323c4301452f91e216da296c9b70b6914ae5108776884328842d942d788420b5a1b1c54906c50ace15985e085bb0acc5f082dd0a5e2fd21c1c2b3070614ac5f14433886614b22ecc5d90a59177621985dc8c7317642ee46339cca39e2318ce631cf118be7328e768c5b398c73b462b9c7a394230cce3d1c9d185e6ff839c8c2b375c6f646139baa37b2308cdd71bd5183e6ea8dea8c1b36b46e1460b9b0a366a304cd871b39181e1c98d7085cb339c172460599d20b92300ccbf19a517fe65e8cd28bdb32fc66a45e79926329a2f2cc951951002e0058c828bc7002c64045e197c20e0a159c5e105662ee22f0cbb5179d0dae766836a872b3b2c1b543899d9a3b421c0cecb1da10b161628c6a86a30b14634400b858a002c63642c986a23142162c5e107020e541c482c9058a306a2f0c35118a9177e1a88c5286d73b3c1b5442b9d8210aa296ceb10a591776757852c8adb3ab42b645db9d5615b2219ce870865176674284328a6f3a0c29b45279d0214da212ce7d0a4d0e76708839c8737383c1cd441b9c1a109420d8e1a884b109471445579aee14ce1848d62872734cc1c9438d9a620e321c3cd2f070d14c6695838486130e5c29885331a520c2469c45338a66351a298c5311aa90b9667c82e486f733dc1bd435d99ea0d7229accf106b10e5e2eb83970a6a33bc2ab8cfe8a6b14d468645d799b2175666285d3995e174664c859b99121596639855b98be0e2e1bc8c4a87072fcc16e43798a5e156c1c5838318262fc41bc455b987630f2297cbdf0a572ed45e542b996920ae21cfcb4705710dae1cf836b0a563b6a1b5c36b1dc50e7e1cf852f0a563b62297c36b1dc110ce2198e9b0a5e3a42219c4331d4914de29b8e990a5e3a3a29bc4331d45149e2938e970a5e3a32293c4331d410e761ce841b1c3d0e762128e2c87370e6c20d8e1c8737109471543998732106c70c4399884a389a1c9c39307320c246a043998a66353a1c9c5311ab90e361c68393061234fa1c9c5331a990e362988d5a870f0e1c1c683091a790e362998d4a870f14c46ac4385870a0e1c1848d3a870f14cc6a443858a62355a172c2e5070a155c68343858a6a34521bdc39d06f6155c682437b8a6a344a1aec39b06ba155c681435d8a6a34421acc39906b2155c68043598a6a343a1a8c35107260b2460b838686a330ec62042dd85ba0e341c2837b18290b7661d8c3e85730d7429382b906b20b741a88536896f166c0208a42883f38141fd8e028317107c52641898312292c0c580af096d101e404880f080e0f72255c4ab149112fe1338099097d04ee140817f02ae04ea2a2c3f50ac9134e13385e50bc101e6133807f00f102de13380b7013201e2263c2550286131c2614469850211a2258c4d314a1129652481510961127e4ac895b094a127a23dca430c3611ea205c2670815) (q (ReplayFast.packedGroup 6 0x277205ac5e906bd01ce4448af5111501b612184a90112019e036807300ce02d238ec8750e3a0fec52547db85d21f6a358c55d1bc505a6522859302d119be112806f015e0e82155c2ab0cde1ac240ec2e105c5206e3ef839e901f0ebc12487e9112505a60b485c68fe70fdc52d47db87e20f9a0f7c19f03dd1f3e73785368f53089453f82268b07211c2c1473b998209d466146b1808a292a2c1c9e70b0518064c8897a8bdb18042f68cc1198632e46568aa7195516fe409897a833f16fc0cf85c28c5713844f385388b07294427c8ae90b0518660608782873b0e743154387873a18621aec35d070d0d461a88c7c858b0b1463f462b8e7618aa20dc73b1c990e4e20d8ddf1bf10e361c686b1072635ca39fc38d1add12d61c68d6c8837106c39f439b9bfa0e6a145c4b5148d0a1e1438a4505161ea452146d9802a1b622e2c1290b891a8e09386a28f9723843f946e382521f6a35cc0b90dc512860bf84a08cd3201c35c464b82ea19a217ac2f50c950b6e16d8a4a886f014c3e542e7886e0b9a3aac85b0ea91c5638a8a468de71bcc63845338aca14ca205c5fd0815042604b81088e371c6c3e748039026204411e4801940e160a3ffc7e1131e16823fec9ed0b011fee50585808ff31c8c27c47f794a212f41be47f38be61fca3fac9e714a11fce3f089fb10f51fc63f08a4a8fdf37ec1cd46d98cae1b620f7c1ef04911f9e522858d0c2d1f8e33c85ac8fb7049441e87eb0b891f4e38083248f9f17ac2844625882e0fa2060c0c10c4a290a349c7e10d25042e0848a750215107e20f86188f9b202452547cb817205dc01947c9821229dc086406780ce01ac11147c7948602141ad47c59bc61f0e39f8df7083509363cd87ae80ef008400c8a490952025c1264075849a2922039c07300ee088a036c06d00ea088a3e0ca43077e2b3426547bf8f361ef43c6457798de31c436585768f7b1c9c392823c8f6f070412447b597de046c5f647b393ea167a268c4d10f5f1e1457387828c0736241aa8d8a8b8b13cc3ec85c486ab0d5452643998c060e623d6cd611036357a237c80b08dd1e9646788c48f3f29140d78a7303591e663c08ad70f11196e08b865b14851e4e3408991125d1a8e1d186a285ff0bfc526406f843e01bc112478f949232ac2af878b996a332a382ca450b321c12254c25509510a8638082a08a73294428f81fb09f5142642985fd06bd0db6284853885cf0db416082e70db115566688555195632d23beca0709611dee16e86c104911dde525832115560c7a267cde71ce637ec72f839b09071cec7254413948a05ec0d34401894e0b8a150c483099e0454200841305411dce04682208ee317bc124476f8c52189c11e476d82062a0c08247698136223223cc72914162772216c05908c5017e5238479149a291c02884a7066a017c2164763809e119a2fac7970be6170a046c08d0be9069e522848b034d1d8639189ed13b91d7e4988ad9126d1d763948a0913b9069e01f81a68eb71fac2e2475993d227723aac9070cbd092e524824f1502092a0e7ca47039e29d40e8475382820a0c10f447980b211e232fc8050cbd1d461a98a5a8e9f0a2c10f4749852e0b8a36dc8fb140e27720fac2c1047501a60838069020506560b181e9032905be2dd816f03ea092235bc0e900da03aa2d7c1a7015616ba056c21f015a088a354ca4b05860c9208ac113022a296a30bca450d0226442d245df948e054c0eb81ce873f1b6c43942c9873e31745238a451892077c1648c6518f1158e2b186a88bb3158c2ec441f883e185a1ccc6b7083e0e62212c5630849106e20f841a8acb0e7c2ef45318d6214c21c3c6b1070d0ae61cf82b90aca33821c6c6b10719181e358860686a30e7c1a84743873e0b221bcc2b9073e0de2162c39f05890c2615c839f0d620c222dac39f057216d22adc39f0572156a1acc2b9073e1ac41ac8da4872f0ae41cf83968b370e7c15c859a8e830ae41cf856519b50e0e1cf82b907050aa61cf82b9055115361cf82b90a9a32da2f3c00b0bcd179600585e48c73158c31c44338ac610ca2eec5630bb914de2b185368a4f158c293462b8d6e18aa30cc6b70c310e6e20f839a873b107c700839c8e7f1adc71c473b8d6e38ea39cc61b0c3e08f239bca43022200e407847358c36187c167472f82ba093a396c471199d1c764398aeb10e91286250815905c5171e52285c715b2139a38ac1cb1532074a389ccc104f2330a387ca4b068a00ec19142ef85de0bcc11d470d94a21ca450585848e171ca452447098bf62232383c1450d02089a382c7a30b490e2e15c839f07163172381c28301d11c061a0834314b51bfe1d082cb06751bf6045808d10e103be52180eb14f603ba37dc08504ae089a37ccd75149a365c6cc86f78ac235f437acd5f1ad11bce63781df0e1a2912378cd931b2a15846af85d28dd710ac2ed80a10dd51bbe25384b510121ba64c789828bc7279c3ec892e80170e7c2f186ef18b61b44374800a8ddf0d4400546d183be311a35bce2f122238c21cfcc0f028a304215cc6b7057212dc1cf46b7948a1adc15c86d1148616741cf46b794960e7c02282b8883f107c35b8a4a8ddb239c52146eb9da60daa374c2c905891b9e25d84088dcb2fbc08b8bec8dc7015401946e192022772350ca45047a19d40b64033806613220f6c1ed0d41) (ReplayFast.packedGroup 6 0x1fbc6f189d6899f365c307896b083e36f43168dd1099d27861108a8d0445277e2398ca093b31fcc19249d78f8617924eac4730b6515fe2bf8a5093a710944e8c56d0141273e6b58d7c939b1f0c6b48de31afa272e6e689c99b2625d46dc434d9b120d346c546f18de225d248cc9e7123122c63f088b08ef709d4002877a8f1f050c1d0456399421e3a267c4cf0ac5271e0028522937f120c75489be928f0d746508cdf0f1f32ac3c78cb5128d27166e687c49387279c4ee45b199be0d7203ec07d0b6100f6525803d068a0c824e0c7ef0c5a120c4dfce5f1ce626f629386ea8247048c52d4325864a292a026ca4503b601340d446e991f21ba24ddca4b05d21fcc38083228ecb292c1748764910f0a1444349b9878e0c724dbc6cf12e90c961928a730645166e2cd85308d5b18b424186ad0ac5159e2ca85668d13291c2538a4c85eb1a543f1405380a602e417a440d91f21032338c6710d1216b22d1c4210b4500d601a800e881b279c3ae42898512103444349b59196202446249b387660f722eac7e1131e27ec497430986120d642ea89b18ac2357a3b0c90b140e1d822e7c5170a0e173a4d7c5d30ba91f563ea875a93571f7c49c47f994a227b43fc471d87c2027438e414d827e0532384c097048514065228599132e110a1c7c89d0e1102d639380b4853323e414c437f86fe0e3c28049a983fa1e0a4d2c16b077d268e3ec87388d9f35d45268a4b1ac2158436749a1811a21ba05ac5fd0169266618881a8932b0ebc2f784b892cb188c4b24993831e08f24c4c8e7119e0f824b3c5f312cd25fe2ce897791c21f842d0487d907e21f2378cd75149a35ac6be86f08f9f39cc72d87cf0dd524663f0887092131f7c48449139036216a46ac7d910e109d6660827519851cb652587f312251a6652883670d3119a61468248808f20fc3f58668804b0094023463382ce17022edc5db0141179648c863287171cb446a838a8ac724642b145d58bca175215cc8d50e5a0ae2306c5e50c19114e2f2845286f323541bc430991aa1cb418445b591aa1cb42da455b91aa1cb42ad439791aa0e5a2cdc8d50e5a166a3a0c8d50e5a1d021c1c8d507050aa646a82a888e71cb4239454d8e5a23542a645e78e5a179a005c72d0016324c654442b923210aa050c919014125d62f28da892e31cb4648496f8e5a323a4b5c5e51b551f4e4b48a4b0fa60c924b4c8e10b3a170a4b3c8e10d2d256652587970af625640d54047808e1322280ca510a022a8c1be43d78b860f5c06083dc92cb105c1ee4117822e105c05d846691e70f7c54483e68fa7239c47947658fe61f4a353c7650d4d258e04b810492b323d4473831c806f00dc062800e852700dc453410985260464084414d829a10ba4abc57d07b91a1652583f90d090d6639685e511aa35d41ac46eb9232177437549518e5a235464b855b0b6e0ae44a4c4711955251e6668c970b65250e4c8897a925709c452d49298b6e0d722bfc90b0afd249e249897a86372abc18d49219496090c1d082bd064524764c7890112f5246675d8a111d7917966cf88431b4115563968c910bc910b665d8554855f10b452642798182105c04e418394960abc0c18af30b7109d613c8275048521d641d88cf10e91cb664281fd190d1cae5248cad19721cb20fec72b03fa2922324cd890c92362a471c8e31495245e1fc88e88eef00f41a28776922b120c72f491391ea0c72484c95d126d23de2e8853091eb12dc0228a4491e701142e148f1992e11c464f878a8363050c0d848eb882e02ec1f048e9882e02ec1f248df91aa2f7437283829117223457c888a9157188c45548dd86ea0f7246cca4d094e0bac19842a38546296a46bca4d094e0bec198425189520942456c8ad11ab2ec40608bb2911f328465a888e91a312d46c048c991c217cc43748bd822a119a45dc807101a08f2458c98f126d22be38f8721047909be1d0826f0e0122b65ee82a891571e6c3c248a992a22bc44a9440f828a24ba1f7c17f03020eca0bec40f07de0f820bdc17d02f60eca3f9c3ed0fe520d61ae8ccb19bd0d7641a835c8a6320d4298437b906a0dea302c8350c090b9641a82e4861320d41844359906a0d62249c9a10926292a319ce530836397c3198563093a39ca453c0c500a61322452ca5110a21612451c9050fc51b0e66785550abe1b0a450ca0f0bfa01ca433c86715fa2212448cc6f0e2231c2447c47119951ede0b687b70b55065e44e81971121221e28582a690cf21a4433892c910b21a4433892e891b12344d08a4a9103252c57e894c90ff36246c580c7012921f64f386da8d3704c409a869a90db1e443ce8a5c90d70014124485f810a03ca42ec22504420a1c04685c290b71dc41d8481b9132206a12cc25904a6296a3e4c0970f9117e623685c289a717e42694155949209540aa824a90af293419d8a770559214e6c484bb1b15212e52684af00b20cc2422ca43021e1f1a41cc6950b59118614584611301124e24989911489160e52889010b0520d6676828719d50b161628c5d18c90a2e1458a4c90671a043f08831925a2bf4497482f92be19742f783b09057022c141821f104f2a7c10e4825948a010414181ae90470fa41fe83ef14b5208652287950c2d1ae60be86b881cf290c202803f01cd07765268059082e0cc20ecc1dd03b2296a40fc901084e)))) (q (q (ReplayFast.packedGroup 6 0x15bc01e44bf828a26e21f1c36707ea0f8a0e6ca430b821a6c0e644b1948623842fa858f115d11f616382ba807b23e401e440d8752041a1fdc2870f050bce04c8102807b00f45288a070961028617980a086bb020c25f4093818601f6049807c865723943d942c99d521792149c17702ea08ea130c7410a6100f65228a4b007a00fc1fc8a3a84bf0ba41fc8917048f2af4475414f8286069201ec28b007a25e2050c177052501163e98a42807b15746ba8a4b149a15846b08c490e860b142aa8971059225bc65285ed115a2794650842d0c0a181c3058045192e155c2b18ce506f612d46c08d9712d6183401e80c11486188c17484170ee636bc6de86111bde291c24d84b31ca6291424e80a1093a290c01e8bdd0c4635d45258a4d0ac235846248743058a15544b882c912de32942f68bc7115a2794650842d0c0a181c3058045192e155c2b18ce506f612d46c08d9712d61834523849b0966317452281df1ca615741458e7b081a3aa4123895f12ba148c23e855b0a7a053c12f83fa8143292465682610b6637142db8dd106ba379c36787ef12ea0e7431680a0848f283c45489550d2a1fac39c403d893a394c2ae8d75149629342b08d6118921d0c162855512e20b244b78ca50bda22b44f28ca1085a1814303860b008a325c2ab856319ca0dec25a8d811b2e25ac3068a45148e126c259832b1492098465685b30b6e0d7436789751b7e184401e8a391bce37bc3f7839d0c5a02865268def1492126c2598261093a394c73d8dc5014236ec50a853119ae1742050cdcd1bc61f0c20d8e5f1ce6149c219842b048e02842b684251cde396c71f8e46807b15746ba8a4b149a15846b08c490e860b142aa8971059225bc65285ed115a2794650842d0c0a181c3058045192e155c2b18ce506f612d46c08d9712d618345228a47093612cc1958a4904c232b42d985b706ba1b3c4ba8dbf0c2212747298e7b11662044409803d1b5e36e46e98de71c7e0e1c31689bd1cbe120c1cd8de31b8a3732195c28b1486291c62e8a4d0966126c5e388ad13ca0114164896f1942325c2ab8563149615846ba8d6118921d0c1628971194a10b4672837b096a36046cb896b0aaa17b430286070c161834195840d1d52283c24e8a4503be394c2ae8e7b145627e412f8bdd07f622a44aa868f0fd2148c2ad8e3f12c511f66f78ea912a20d7436789751b7e28e43088de70fde0e7451a43fb893a394c4af895d1c7e148c2ad89628657247c4c0425f9982330c13d82710ec9053e5268a4b092229cc71f89631982330c13d8271137501165268a47093612cc53c8a4514aa053c5258a43149a0ba4060841708521dcc0b187970be627ec25c8871113a226c3ec8739115e20543f1867905ea19c440b815f0e8e0e9c52483af0a5607ec12584670eea145c33080070b82011439684911375053e52389c114920a5c526841717ba35d452585611ac231243a182c50aaa25c4164896f194a17b45e388ad13ca328421686050c0e182c656888f19ca0dec25a8d811b2e25ac3068a45093612cc130849d14aa1d847548a430f2e0ba453c8c5d03be394c2ae828b1cf628ac4c089a912b2261c4c6811b14ae1c8438f814f047a1fac12f849d1ca6257c4ae8e3f0a4616d44b1425f92aa2834500847d17da16d471f8962829f292414b8a4d082e292c1748a4314f2097c0a785f507f610a419280c306560e842b98175076608ec47982bb09ba129252bca430f2e1e0a4e0c71714861e5c3c149639bde16dc1ae86cf12ea36fc3088a39083e379c4e0411b8236258a52aca430f2e230c4088813115e1e0a48fc8131022188c05a87bd100620e434a891f115126f624e8a4f1ce63aa44de42479da60daa035c24700d6093a4ccc30f133110a61fd842913111f4e3e9832094a7332c494477386ce28822f2cdd31bce1fbc1ce85e50f86378c072cdc51b9900f65258a2b13f207ec174803d07e2143451d832511ea03941a0833f04b2131c1438a8d0ee6170a2a8c3af0cba15441244a4f884e21f251fc249000a12a23e8c7d110ed0ae615c835c8beb17d45214a3d80d20e824dcc98f0fc224ba2dcc5b915e616a23dcc65d12a914b629687b887b30f644dc4a3b851625e451582ff063928e66e28dd0898f131c286806c946f29341d08243058e0ce251ace531c7e12743564a3391761f5411e4a31913a21da517c4730aad275e6e68de713ad28b606e84668fb70d9c3ed4a2b892623e423046e390221b8a2a8c7e90fbe1542514c2c912dd289e6ca8974944b0a7c3c44a238c4e200a193c3f9064d28861f883e4943f2f741544a1d87420c9250dcbef023e2fb250cc433084a10ac2b6838901420daa091c7970e721e0a090c1210245276623b856e8e330a3c43f46658e3214c2184c1af028a24ba135c523061109a6332851084cb0a5c081426194960ba4130826b13b23304661826904ca0e8250bc41b1cbd0cb602d832c8e3327542e842f58e320bd250acd61149629346ba8561135d26964d285c293cb31245228a4718ba077c4f24a099afa27aa2b1c56308e2332a502c28f0485280e01c81ae93ff338c1bd49fd8e2e1e5c3c349f98a7a0fdc44345398cae14e21cfc1e7073d27de279898093e731e44b749f192fa2bfc4bc49ed892624044c046a9867e1aa24f5cd9312e927961c2847293c707fc101823a93af) (q (ReplayFast.packedGroup 6 0x129c41d813b1222052409d891101aa20ec525899f11961f8425382ad082e290406f81fb12ea060445384b70fe216a445c82af106e12ec1d78197112625c443b40df9492283c06f414994a2279c27c842714be1d5209dc77d094e292c06a87e11076164420b88cb00b20cc452080bb133e202447c82af0b760ab4069835506ae12ec1468a550486292412a815103f6173c23382970496044c171851d07de208a06fc83b1496232c4cf87e108de169c32f88a10e4e17f41af88b90f06222c43386bb0fe103563be8a4b133e129c06a8431087610f434584170f2223ac06f814905ae077415780d305a10356525899f0fc2129c02c84170f2202ec4758a4111ba0dc41f783730af2077447c82ad01aa229c1d9828102760b6c5258555141e29542fe888d075e165c2d0413b94920a5c298813b00d204fc12180d3055d0f7e34583de94d31b2c448824894cf227452188cf107629240fd84a7051a17bc3e08199147f0f2c0c585c511b20e843f6888b076e12924b1c7950d0216aa1a6c67d12be144213bca3f056909be13b826e830b061452540c793d6258c1a680c704ea23da532c7ab06ed298e14b857494c3147420e804292b323f44ac474f850e1d3a52fc7ed03b9296600784bc8d3b1a745254a5782be220206ac4b7094e0bec520841700b2097c1ff80d51496119c3f08a490b520ab452a84bb08c51a4e52588e10d26292a52aca0f071d29063f681dc94770d1c19a483393f620ca51cc7d90f25110632e893512121102512c7b7126920ce4cf88328cbf292c465899f05b2197a033c4a900ce090a08fc11b023d143e503850e93971e6c4e54553853e154a3fdca510e521fea4e5c7390f0507960f2824287570a5c1d5480f8d962244407498580a20cd2496c57d07c91ff652887230ff9209e3e189cb1bc51d3e413874e8efb294441f877c901719f449681c10d8d0b66525880b05b11c6e512810284bb097438045458c4e1c6a277c15f05c509de13b82730485037e1f7837306ea10f427784d7097a151406f464b83fe192a463c2b30cdb1b444f945c790da1eac3c4446f8b4e189c237879c82e3164c0d581710b8d127e336849f0bde1f022e4c5c90b9a2b9c5244079840601e23cec83b0b4e25723c8c2fb0d550ac64fd86dc855b19f44af8932828f200c46240e385b613ca06bc0cf01ae0ab206fc0570cb2132406f80e3028d019e042806684ff09fc158478b925e11b4438448790060a643c288c5135a231c2434147815a051c10f468993f61a22397ca490a3e1cba3afc795115e1e0a243c79d0f22113c4c888f9100626143af89a713de21b2206cc9f0f1616c216fc48b05bd0a262438288856714cc15986a28563078415840a7814e10323e4c10f0f91259606780d710ad0bce0c0817f047615f41794957882e255a2d0c5a909760aba2c8c99f13ce232c36d87330e6211bc2d089650b22293a519c90108f116062c08b0509f128c63cb89d98c461e0a1bdcccb06f5168e40689d8865b168c1964951825e19fc4a845f19486187c2f8411f823e090a515c03f07f203aa4a9c8ff0d2a254a46fca431792237a50cc7ef0aba379a464caf5119128366cb860c941323dc2af87748b6b1dd42da855f11ed27e60eb879e9383200c4f847f18fe21682414c7e1105126f61fc88f293771ce44fe487990fe0a344294519949a35d42b08a08871322ec28c436b87120daa3a2c9690cb915164fd856d0a8a1d144334327807e0c9a0d0c08d0ad105be0d0816f10f126366f1839a85bb0b742914625817618924c3c73f1b0106a601c81a892eb07ec21e84bd0766137238cc71910a5081e10380b68d0f142c343465f8cc6197c11e4971940e0edc21a496f8afa18924b5c5ef146120564f3881492d317bc44e887a92cb23f43ea49639aea29346b587d31afa357c2b089ea8d1308f43318679125d00f6344803c92bb18a4313876f0cc625663ec875a8d0b292c178868492a31c5c3538746872b13844f3837c87030e041ca46718afa00dc33845f1948623842c785f48b7b17c42fd85bc92571a645608434923f2b041be491785d21892487c2a9070922a66cb86ce911f0d9c1f888f286cb0ecc1b2443586ce10d242dc9fb122503a601f83f901d11a1e28381148ce7241439286730d0e16b201eca4d007a12bc523482b9abe1f4a40ac8fb0eb9158e64b8c9f0aae158a3f4cdd31bcd1f4e29a8a271aea174a3bbce6f14311dd664b855b11ee252413047658a2a141c27d4763949215f40ad824a84df09bc13687008957025c2554741826604b442d40b58c3602d2396ccc1198609ec4954671882e11261d984488853233c2144605921e1c7c338438d8c0a0e32172c2e50719181e302860688570b94303438988560e221c0c42b070118364b5860c8db325ac6df46cf92d636f21a8c35112e10b16162897086f733941bd46a398f625ba150c48705411a6e06089648b9f173c528468d8eee292a13cc62304f117964b48a428b8b29340c580590669049609285c48ba30404351401180221b622dbc2ff10290bd647f82f4817312444fc4035817200d20c1c16b0305118624984608943128452345a78e4a23fc34a8468828f05140a3432980b60ca22b9c05b1482169a18cc05b063115b61fa868c8aab11dc519403d91f200f2298c1110ec514ae286882a89bb01fc05b403d8516) (ReplayFast.packedGroup 6 0x88414384d10f061e14524818f084e11b414f825704aa200c52884fd074206dc56083b7045e0ce43f6819b1126253c4a58209051625b43db8193033a07423c5c7af0f3602ec521427f84fe29423b4c4e1149a24441e783c70182143426687690f36290c34580c900b20cc23b4c99114961e0c3c287af08da1e2c14f87e5094a0e84192832311ea169219dc2811006063c15280bb14850ce6526833914f20cea220c991088116062c08a508e231c445264755949a0bfc16f87cc837306e44c947118e220f6c17f82df00122912388c809149514b671f8754863313fc29683188ceb29144cb867489cf1c44273475b84aa075c0b947559c8e1d523acc17914890296160857c811f293404780a50742013a3aace53093a1f3a382ca4d05f61c123a8ca450f46185a382c4a703b919d633a87048a7f105c02c8068854f14fc153472d811208722c4cacf0b1107ae121865103d60afa2b3c2490976159a38ac41712591c363c28ae30f0115562aa897c8e170a64381ca9503951bb6060862307c91bae1fa88e88db726444c78a45007e292a199ca4d095e0164199884a8da724044a1425184a22922103ca5110a21fec580870c8103020410346c78fda0cc2361c08913c11aee14f82970e161e62348c98f12f50b763eb875a849716d416e88f681d729242548243091e0294125403b948600ec08880ea8cc737943e142c78e461d62027c857066a013c02a8243058e08ea32fc2970f910d260048a4c834726940d140458a96011217cc34904b106a60d4824282770be409d448d82a20522132c48d04c917be42886da8b43188c0608703148509f613e82248b2f0a0c25480670286123a1aac35514a1164652384a700b2298a073c2870f2a1e5c0738a448ac7293414582e106620cce55783328aab2c0c4bd453b8aca291c62e8c65118d143e64f872b19761b0a1dfca430be6233c1df44ef850e07f43c1406585fe202404e406380c601941ee44db85fe0ba448e8a4a896f149c375448787ea189223dc99112f50c26470896884cb29140ed80390611098665682608133026413243ff97ba1b941cb422d9486238423d422987fe1bb20f2cc6f18e2291c36981e4820708b4114810288e7026c081415b949208ec26d815b049d11be0fe872313c111ae528885109ed110e5288a0711490f5e17d827887932f245218bdd0dca1dd21cac8cd0f650ae6456856518ca27cc1c284730ac6325c2ad82b9129224a21abc019003600741dd41259176049411e400985f600221aac51f08050d3e396834901bd0cae52883c30a1d0bce47388f285b7151c3c8409586ae025216cc3a30aa90b5e19a80d306610a963cd89d885431fb41984299853e13ba144c3b312ad015e02b823a801300243be427f884e13e213dc99111f20d32137c84710290466229860e8013151c00440d58e5221f2053c99d0655003e524829703f601dc04b8517020a046452d400984f60024521879b01aa029c0078417055e0d141a3833f04fe26444888a49052e01640fd84a914ce20ec52188cf069a15442c981ab0d22170c330811b011a0414121809b094a09bc266828910cd09fe13d8a49052e03540048a43014e003c4678417055e0cfc1a2805911b21fb41a3883b0f36264416f817104fe0a3c1a684430742163408d81e10cc50a260a2822083c317a43e0400f81aa078421e843b001d078606a80091486029c13d8a490f36129c4c882df02e2016420b829703ba118c3f68345068e0cfc144841700b2118c1a283410686129c14b8a4305be05c44c881fb06ea20fc1ca837d056e0f9c2e7850b0a3a0c3c52d848105e623e4220828d146e07840a88714851309fc47c834c84ff29240fd84a9075e15441468243094a0f341db876884f7151c13d400f80b2255c20b857d08c60fbc1d983e10622003a13dc0d50012290c053879b04f62b9c3c1427b8012290c3cd80d5014e1e12138c45d1ca504560fe8782814f129c060862300b2105c34d846307c20fbc1b9830f06222964240400981aa09fc05380091492062c02c82970eda0abc04b81148013029c52480d500a625d42a380a714920a5c02c80090136105c3b64009814e0354524825f107609c444f829703f6016425384170176290413d810700e60f242408113076e173c00482a084ff14ec144411594920a5c0fd8343068a0cfc1d084a9094a145c28e8701022a09fa138ca49052e097c02c826f0796043c04b818b020909be52481fb094e28fa053c26f01aa097c45c854701aa097c13782710316129c2e288ed11de0a2419f8059094e02ec13d8299134e029c14f8295053a1e1438082a510d909c645b879c84df09bc06a825f1076283c2d382d70fda228423580730136200c13842d7894e0772156c3f90766189213dc3f907de1892138c25f00b2231420b88630eda0a7c243426f81aa097c2d3862710061e720eac33f068a09ba0cfc29d0085038e165833f0679035606a877d1496290c470899f0fc216642d481d50f3611ec20b8547055e067c25d867d0d8e07040718510833f290c0cf827912d5075652188e10f3616644cf87e11086105c2a382af07ae20b441b85ef10c2075206ac0d50ef907564058248832f12a41a7825881ab151c06a414982f219440ea413b8d7208ea06fccc1198609ec13a8271069e1d4206aca4b133e035446587e105b2))) (q (ReplayFast.packedGroup 6 0x1e923c8c7b514362814291478b98ca27ca177c2ef07f20f7a3bcccd713fd1da60fd8cd7128d078652188cf0c3a07823b2c2f70dd51d864a78b03129906165258809148a292c4cb81848e8332e4667450194361dea18dc4f308f507be4c7831a830b290c52588d30b3214040c281ee89670bec25945639122158a388c8cf0cab17cc32a46f993222602219c9911301109614584a713010c6e36d84930636292a1e6cd750e7e360430486f908a61b3c6e88615083e18b46f387ef0906397c739852708660e044e884251cde396c72387c31bc60f346e646c7949a0b34425463f8fba0eea31dc63f0c7612e2347c68f12be23e44a74159948e056425782e286370c6c363466f89c219ba1b2c36514a1199e0ab86668dff163c32946fb9222119449344db949a0e84257898509b512fe111822709c212fa329c977149512ce17f82e90ca5010e25980428dd3292c0a18a1c8b1b29144c8858d0b490c8e19f83228d8f124c36d831c8887294439884428d832944399846a8d7324dc56d8932879b35a41e646b19012263c2aa46af85860c92110c22114a11466145881c879b14646dc425584aa0f320e8ca4d05d207422c3c9970b0d1a0e02c811a8cfb2034334c58f0ffd194e3748a4a837f06ec0df874686470b0c191452d9cbe14b2327c797115e1e0a065c0cb148916f647c87928b131a9c1d785bd0491017e02f8a4c845f24341174587901215522c2c5fb113a22522b3c1fb091d158e365866903c9088648082208a93054c121422193d2088221bc305086d149621e83b2823f2fbc08f8bec89f3250472944dd9496232c3f841f38d0226440f944db8dfe090a266c00905be2912255c54705f60f1a24fc29f0e1911ce5058472890f294448f84fc88e720fc48089c2886b23842cc899f105110460a28410879f23844fa899b0f42167a167c2cf0d7d0f1e1b384868777292c2c485ba876f23d4525439588e21b04524435186a231bc16287431892311c54d8c7086fb29245098524862b292c47a8314809f013c526436f8ace292a156c2e9055905c60b88a4486bf20ec4ae4185830a2912063c0c714990cee09b8950865f0bec26d42dd91fa0b72186ca2b14850b7e17582de81d303a45214301886a294217ec92b14a10a863b28a50852304d43a0427f891627b2117c83d0fa9089641f8760844329442c38afb09f108564ed8a5081030dbc040421385fe1b1a108c29f08e508260c582a083f30bf435740a78f4e029a0f6c1f909b906de18086b8816b210405a41999002294200ec01d003207920c9c023003e0792065c03f0c9d00b6065802d061906460aa8357149212ac1dd40bf8ca62912051c39b1bc6157203ac3b711f62772003c8bf116601d44098811000e0f541ed80c10176290c3cd82a5134a07f4213869906fa138413d83b0800f20444098007084e0a9405d8a4281231ac41cd402b93de27d452e400794a2244452688091496204440983cf05fe0304523875f0f1629240fd809114a203043c580751166264400380bb1222030452187c1054a071c0cc8191065e030c0628549097a1eec1048980800f2944060878b149207ec5238911101201d445c83d5116622fc1ed82ff03261de401582ff079e0f6c1ea88091496244452380c10f160a7c52881930ef229240fd8a4d00ea22e445988bf078e06d405181ed036e0edc10b8215087e13f425c84e10a0e142c0048395113a225c43889810f6e1f941458211000d028e5288193036a2444288402b9006099c01583cf07b60f544888a49149a0f1c0f681b7053e29440fd8a4b076e085c10a843f09fa12e427085070a1600241ca889d112e21c44c087e5124a0a2c10880070f6d00ae01583b7087e13f427085110cfa0ec405d89a480570f3c4888a4714a222e445f88890fda00ac4048a4b079e22fc45c88890fda158a015c9810056235a048c785050e1e6c52180bf017a12f44c8898105160164198833501920d1419f834306821a2c25480a30122027c11282e30a0e142c1484209935a13fa015c02b0979001e192804314ba001c38041b9851626020dbc91111121fb449e87051301067649e8888832703044888075117e0d7c1528803148602fc05e84bd130219dc234893f0a2101d603a8a46831f127c5214075832601d445c83d5117e0f6c0c780750e21063e4098811084e11b40dc8a51056e0edc4c889810a2222140ce4075836e01d40c7871f100506de03a879501821e0a0c9c0bb054a290a03ac911117e030403a81fd0f1629240fd8a51140e161203ac33b032602341e782ff018220244098811149629343c58a4900ea082403a80c1102620443c58a49149a051445c83d5117e0f6c10989911222002434188690a2206dc4c0421392220f541ed8991126a00244428981036e293c27e420994a2109c3c182a5050e290c05682230d16095c06481d187420ce20dbc3b7033b24f444940758182204c408878b028a244445c88bf09c2084c13f84cd132201d4442809b0795064e19d891111720f5445988bf07b60f3c17f80c10326293400441939012204c40881931322260414580c10f162444270827f132213340ce846d110a06dc060878b14922444270827f04ae1da20dbc07501360f2a0cec0c10f16292448884e104fe1e0c152828714861bec3b441939012292c4088813149a244404682ff043e) (q (ReplayFast.packedGroup 6 0x1e5c32a481d907208f240ac22907e221c2405cd6b0a690c8e1918a4a8e1300240fc8a4481c712bc02c841701c517360108023149a0ba420b84da84a3292438482508b97172c08185cc878b29140bc848b0789201624584809003214c525856114991ffe43f8a4c8ffb1a8c306454f89aa13642a746c384ae1b0a363c64b0d4735d46be4531882e14c2155c81305550c86525870106411a1650c84828b93172c14c85c8802f293400b801505ee1b1a25cc0f50971167617f82e90d090ede2ce83b689e313c43518c5d07091f361748a4c85c70b8c523477b85d229323b7ca110a3e25523aec5470df11d6628b851d0e011d06124865d1355017e20b8a4d148e14fc02f473f945e20d42b284710d511cae4f986d105511c2e4ea86d10a651c0e14584a713011b7e4f3883f0eb913064fd8872840b0814260435392c629120cbc19706a612a217cc9ff0d21065e17c81968db304d42a846d78aae1caa367c38513a91afe3f088cb0b751aa665589d48ccf29246568471196a0dea154c2a90d46317448741c189fa277c0e08c468bcf1f844fd88c912cd0f0e2f383c2879b14ec2ab85ed0e560f32019c6d700650de61b483788c97366436746339b321b62306cd990c1918266cb86d88b831cfc30445b38e7e360a25ac4b50c1116c625a8d828acb33342d8435186a2328a2adc3511949002e1a8800a858b0b146514557858a329229dc2c500150e2e1c585568a670e2c2d944fd87163282278c8ad0a6513ae456856485530aa429943098612290a0b8c171148505fe40485c0827f05fc09f433185f60cc2200c401148d1396174877a80db007c036425584aa2922269c6a9149510ce48084328997210426940ed818603b223ac475149513262658a4288df13f452841f783ee199a117c807045d116641e895885bb201442782dc878717b41e143cd93fe0b921e1c64b05c90da61548564859f335c2158369059e2f74154853a86d30b14456856486bb292465684710e810cbe5248cab0abe1d02167c00b194a17b2163c351192e002c65185ec84b3147412c426180121d62017c02f0485074e0ba815703a506362ad826081db0da41ae40d586b6238c07640b785f623aa04cc4170131011e0b286328007293405b8a430c36187c31180c1082e011c27684df000602dc521861f01aa293a001c0030a8e291452183d3059e19dc45d400394960ba43b983e505c2291c1e18a4b05d2291452186bb0a7e0634174883f07420a3c001418d8dbe105c19a416385c20a2c52381cb152a1462081ca47053e057c38540d5816e290c311804709aa13a40608a4700b221540008417065e13241f28a4b04520fc4050887d13ce03543ec88711492023404c866b020611ba09ec2e90ee5000e5228229082e279c4c8891301aa000c52386bb0a7e129421287cd0485011e24e8e3f016e290c3118417115a1594162800b0c36187c1e18def1b8a281c060813d016e290c30f8a07107e0bec34d84f113ce207c0238a4b099a291a09ece7b065e09e422c869b1b5e0b1c27284f50aba03545278c97149232b424b84711946335c2ff8cb9149635842158ccf0a7627fc47885b1079a394c0aa8a47027701dc26d40b790fa1ca452487310e6629340c68547016e13ac09e80010276164209ec0c1047a1dbc0b1813d04be0bec20b8a4b131e15e43f844eb949a06345228009148d1076045850d09d506360c68a4c80870a7420e804289d707fc3a9418d89d6242c060818d121613ac35f896d131e292c12f835e831b25ec17f81951446097c20b8a4b07ca22ec11483f5031a246235fc56f12f2292c511825e8d0b1afc52544eb825604745274261941209821f2c3e509d60f8205bc015001a278c03f868506e602da04cc05901311a1606a8a488b830bfc3758a4c8b7316e4525456b931615aa289c93f127110be52384af02ba144c14b80590e05052e3f287e10d0904fe09f814b087a10ba184ca4b0b2a060c2e041c183be291a0ddc1bb038214420b7c1bd02dd07661d18308805f00bc02e8466839f291c0ec8179039d1fee42c8a508a0714342a384310a05174e5138d750ba51dee1fc86248ed723dc3a4c01d11221dea289ca4700b212bc3a442b383fa21f2153ca1f05650a16289828507e60a9a240c2f10a8e120236fc28b094e10ca126c623049917d652186230be9132e36f84ca84b71dac12d8a488fbb294441f87fc85c71c0c171444b887a10ec2be40d38896034a348cd75149a182430589b109690cc617f82e90d22292a069c4510661009e14582e1004e0cc4523833501a61942296ce530c5a14b2260ca490a3e13020c4c1890349159e0a185668faf0d2c17c47d58ffe292a3e7c7e510e11f360ee80d306691f261fc82e911d51b1e52684170d8d1f06087885e8f6f293438282fb082e016406984628f67292c01f848b07f20bc42ac464b8a1e27fa23ac98f0fae11d2264c80705b900ce5258033099225fc52144fd89fa2b0c201440182f21002036c019004201b2116ca4b148616643cd8693045a22ea21cc4390c9518263048d751b011e9e05a82d88f43105c05d87a0870b22b41c247a586ce1d923b4ca290ed227945ee82a886771e5c2f989fb0675112605084488f430bdc0fc89b28f3b016420b876c8e93291c0ae8748899f12d43058d8108a6133a355c2ff10121aac52647939076) (ReplayFast.packedGroup 6 0x291451482930ce2071c2c88e7a838f1b5c1e689ff099d07165258a4d05d205a43cb800b0be6058447982f311ce04e43c3871f115e27ec1d187d910e105a600581c502d203040b08a4b027a29320e2ca510e461e620cdc71f0f1105a6005870c82cb23e422041618016188c386406b891a090a005c05b053e002c0fe87170e462924035816109420f440c08a510862151c1b2416180d629340048a4504c205842f9829f00b6002c38b8a49094e15d4391877f0f2e0bec19481c50bce29441d982fb0a8e0264479843b06fd05866b0800b19ae2f741b48c5d18ca1cac38b86d713fe35d44688a4b149a1584524806b001229140ef8c49121e32b44ef8cb5075626dc304872314a2122c02d84a704c20a644fd85f3093a0f3425a8a0d053e15d41758ea90efe1c8438f8dc50aba37443078de7090210ec0b0854705d60d9c1f8896e82c336bc71f8db9070e37346f1839b090614b43e18def119e200c41d887502ca20bc3c9888304121d82057ccb5075501ae02d829f001607f4391871f0e2e29240b08a510e5e147c0ae806b015e17cc3cb8a4d095e215c0e58a4502d21f9c4c888af074619ec3ec83af098102be3cb8a4d10ae214c52583f102ba12bc42b82e90396291430b80af13221a041db832303d5043605d810c82c3002c0b0871f0e4222ec4c7855482c323e418c800b0e2e293452582e90e4629443bf871f062a105c0e383530436086410b897902c222bc1d187eb03350c66005847b02c222bc0f3873d0b7902662be80990475071e5268797082e0d4c18c81c70e22097c0d543538be61e5c0b28167017610a2194c05b0cb2179445342d993d618ca15fc7e10d110716469862302ca1f844fd883b0f960ebc4c786b482471a2c1f140dd88ae212a031ca4d13d61bc432485b48017002c1128a510f2e016c03187830a8e187c30d80dd02460bfc0e64123853e1e5c0f48a4d082e1e0c2a3861b0c3e11dc2b781bf02462922031c79703d208945288a4d053e018c17d81c50d360fbc02f41c58f2e1e0a0e1c05d0a91048e3cb87830c36187c23b854705ea125c09140dd948a19d44cb88bb0aa9017e52682fb00bd018e0e18a4d0016105c1128a51053e1e5c02d82bf0182187c30d871b020e018c17f81cc80c7186c30f86230182293420b84230d3609e41f088dd00c60dc406e829303890afe3cb878283d303043c141cd931e13cc4bd41c58be61e5c16c82810c0a0ecc0e683b7114d070e0058a450d020f4a0dfc28b02c60b5c19a8151005d002e0058220827b105c09e403185ce1c52005ca4b0016293417a841705d21e5c2f989fb037e188c01841bf8c32048c3b984290fb220da018c7970f05002e3cb88591d5235d46b08c5d17ba06fc624890f195a29140ef836918ca1cac4ef8cb51492213c6b48d7d0dae199c46889b70c66292c52685610016156c2f686070c1628346e28dd10c2a016c14f88571ca6127471f80311cf628c46f7841f0c5a12dc73986851cbd06fe47c8a4d037e00c4525805b13221be44a1821905fe05840f4857307e214bc0e187bb06a6071427f41e9957a012c20b86ec837f06fc0f482bf044a3aa419d89fb0be6157c3f880311cf61e5c5268329082e283c47c89fb0be61ec43d58a4b0f2e016c4c88681128615ac053851b0e061d1c109837710861d344464329949629343e48bc705d202846f78bdd18ba312418a832906e60dc41d9839f05260db21cfcdc50aba36bc6ba8a4b149a1584005836918ca1cac2ad85ed1ac2077c48789df085a181c30584530c1e210c40d85230a9a0dec46888a91ba2379c3f7839d14690bce4de82f286531a6c17942bf867617cc3cb8a4502d21d020f4c7f11496223c1748a4c837f37146ba8c5d00162f741b48c650e56156c2f68d610dae181c5258a4d0ac2182c20c8daf08a615743078cad14921fc46f780311cf60a7c02d81bf03be215c1128ea90386312448789df196a199c46888a91ba2379c3f7839d1052213c4db41bf883227ec2f987f100621e5c52289910d0205a43f382bf065206fc21083af102e15542db81e9073d146e17487970d361e0a0e1c8f913f617cc3cb89910d02029c4a186f90ad61c0c3a382190206070c3c188a306ee1ce40ca839e8833292c52682e904f21e5c3c1419f8a3610640cf444f941e113c3f589550ec2057c0b147f18c461e5c3c146c787e20ba44b745c3930e1bda23fcd690d8d0bce17985c28063151c3f8847f00620fbc34d8a4c8fe3292c5188a4d099a002421d843d0ce229123dcc9df0fe10cb64ef8a2e8337066c3dc416782ce0cb242cc0030f05215e0ae84af05c521563da87fe90a7291434083d28b6b148c2da459d85f616723a0c9fb11f21a044c887470ece1d0218ac13906291b1e2d986c68cab238432a484f99ae0eaa1d6c7b5048505960b381650ca90c560b28314865b05941d64315865a0c52423c8ff0fc5117e47f846888af115c22f82e28a7314e4528410d812e043c0864837907a21c236fc8fb0dbd20b641f89dc905336bc2ae8db913ad00be034802e8ccb292465684710cc91bde45486f70c951036238840c8fe332d41d5c47110690d6e64b873e81e30eac52440d594860d6c07880d500821fc2411c8bb0fa91e56010801f00320a1c3ca879b00ce290a038c7b503c901460ed805100e10cbe1978c970a1d16c66b485b08cab))))) (q (q (q (ReplayFast.packedGroup 6 0x9d450d8532893f290c2fc804a892f22ec2aa44578552327c5e38a43196a20d42b2812f08ad11860fe81fb09ed10b652682d708c2134a1b2c41706c90a1e6dc87e90859085e162835e835b0a1c3cd81ac831b2f7464b8d5f1ad235f410b825b0eea06344f58bef17da0a3c32d880086b31f4c4f5818d092e1dd2135cbdd04d506366af8d691afa0634415426b826209aa0c6c9eb10aa0632135cc97178e290c4d78359026a0a3c39d826a892f0a3c09a852282671c64099852286b3325c4d78021047e1ffc13a8358891b22a437b8021047e09d441a43598f6a0d62244ca0d0ffa158437a4131992e2f1c1c289d50262290a220c9950491092e50d818c8263092c0988440873f39241cf4483893a39ca240c49d0735115e2918532889f1cfc41a8397143609d2220cc9711ee14040c6443186160daa1efc9151cf60f7a216cdcd131a245473985270c221f1420f8e470772396c3bb43f787ee13c2211ce7b0a4d098e131825c833b24ec0ce442189c21fda1f7c53707dd01c64ea80710e15106e71f86c887df0a141f743d185561f141e84419900618021c9c5d707250f4650b83d087ff02ec29843fb895e177a1fbc6d10f150fd6102836a87df08141c043e386f2373420f837f07c50f9e5118509100504b66e6812d1391091e15486d1048d0f8e31687ef137d07ce30786b3083e07ca1efc2ab07a339cc1c0852704090e2e723838a8727378c1c943c78c7a39c21dcc41b0c5d0e7e20d8e608737120c317438b890639821bfcdd31bd10de66e8861286e337446f4436d8a7617fa1afc53b0bd90c8e753863886173a9c2ed42ab9d5218e2142cea90bb9081675485da83eb240c22741d388ee20720dfc6210555067e0e98a46832f150c0cf413f90ae291a09bc7d7032d038e17480e281d3081452440e783fe04fa01ac0350715023e244828480c3170c526403589e213f2017c02f11f200d40308a4d011e1c5c518408f949204dc05d841700b20a5c3b6809b0616200c074897880c308840308a4b04be2932030c22101ce018401a85e7011e2932030c03514920bd405a8061149a097c11040619496263c45d86ff0f4d00d6073802f037e29340fa8a4b007e0fe44fd82ff00c2088405d829704be05a43ce883b1166230c4088813013622bc2e889f707f607bc01a85f70f9d07d64fd88f9131e08bc3f08809101a22bc0fa81270cf2211c28985a2848f0de44f941f583ea08820dfc0bb005e293403089f101d300bc07380e914960ba40b4c297082e01640df40e991f2263c4bd408f852e0d9c0b486eb02ea055c28c84b280c3292417a822100c2293412381f480c302ec0178a4905ea1c5c47c80e7149a105c02c832306be250c35889f112f60fec24f8a4b0516124c36d80e90f3a14fc17182e9017e01840474323805e23e4110825f1496263c4bd42478a8a200a0fac2ff04be292c40688bb074617ac2b681eb848e23a2092c4530c21039e0178a45132223e407385550b7e230c408875e81cf293411080e704be292a073c833148902de40481cc805f039c05b82970176049452687b7082e016415784a7005e14fc246412585f62932073ca450012293205bc0b70a8e088205bca4d001229140a58261094e0bec52480e713f602ec20b8059016e283c52081eb03ea292c2bc82af131e20c435a8679097615442d4858b07461a5c2f5812483eb1c24266843d0559039e5288a0b0fb902de17d83f5016e0f1c103408788d2040c3c44081800222ba01aca4b007e08842028035021e021c07381e901e500d6525803f080a0c8c04088f9006a016414b865103a607d411d81ef0e1e24844c0836982a2058a0fac08103e90d7e511835e86cb0ba4510435394960fc4357433d8772051a194c30706790c6652188cf0be9086e2a180438a3a010a0c2ca430c4606120e2c6e517ba0ffc38540af89d6319410d8397038a02ba134c9fb12121974134431590221d7a12ec25d07410796365889103c90bce1fb853d07cd0a66481849684b71a8c319424597de19845f641378e3e28c2028c3a100a2090a097ccc304b63302010c02300421ffa096c12d025e200209ac135026e200211fc01900361ffa110ca510e46088210dc66d09e1086635f8a4a83cb21ac0f242179abe20ac29a863283e71fbc75486ac806b05dc01a41eb94921c5c2fd87670b91059e11f824505c504e60bc8804822f1dec1ef405b948a264434081f31449011e05083b28017011c005861b0c3e263c11782be8017016c0058a490e2e059a02dc047149a002c3cb805b045e07ac3c388af0272045c32a41eb8016011c3cb822f09621e1a0e3c5d31b7105a6040876482cf1e5c3c34047808e089452840478f2e002c023819b157a17cc5258a4d05d21e1430f87390746105c37689fb0fb220520b0ccad0f722922023c04702c2292c0058a4d13f617cc17481670fb220f440a841707c203044fe416785ea26ea023ca4b02ce03040b485f302c21e5c52682e904be105c4c488dd008e27ec42d88710c0a268a0e2c4fd0da2277a0b3c1c51b8a0dd41b88373149a05a42f9816114961e5c12f816719ae27ec40d849d149a292c12f8bc709d6105c2b082e91aea0894754855d0be636bc6f78d611ca62f7471f81eb02662274291871d06f215f439581c71cf610f426641eb9c7e127427585610aba29246f78e5302ca) (ReplayFast.packedGroup 6 0x269c0b481630f56051410980c104620ddc4a784d1044e248c4d04089995a32d424686b30fde0e7431682ab06d608142938e731c7e2452002ca4b101237bc62e8e7b0aba292465580fd189238fc0024069804e292c47c898f0a8e25ea031c4391496263c00b857d095e017420b8059085e292403182ff100e102416b87bd00d1018e525898f12f50176406897a805b293447c80270a8e2af42868a4b131e12c4523802d0d86105c14b805912f60bfc403880d13021c0c0b1816905ae077419a815102ae15f412180c900ba04141208403149d00b652486df192e009c525898f0a8e00b45238bc709d631741fb8c9f195632d45248a0f1abe35d466b82c50a1e27fc4688217085612d425881df1ca639ec5218bdd025e105c02c8d69091235f404f8809100e20346f787bd0e06084c043868f1892018c135818d1b76022404787ef073a38fc04a409f9496263c4bd409d897618fc1b7402d948e00b42588059082e12bc21c8a491496290c00b857d013a0bfc403880d05ae10243de8068813b009c2a38a4b131e25ea034c799053e01a417181c3020d021e3cd80871395025648a848105560dac10284830a4d023e072837e811337141bc404382861d6a016c4b1085d009e5268027005a12c4217402d949a290c2588027149200b40218a47002e10e4525898f016a133c026865301120edc1b983b305ee0a4c453404d816a15f402c8417149623843f082ff101222ec14488dd0ce605dc453896b076e0132044ca4b0fc2263c24384e1037a134c458404d8dce16e2021c72908e500b62588027005a0bf4523843914960d9c00b857d080e2472016c027096229341b385030a2a023c5238439148e0bec20b8705002e0abc22d896f01b6073a013ca4d004e15746d780891abe13ac64b8217058a010c1ae8607195a1274729802d1cf635d45238cd713fe12d4468845318ba0fdc64f8cb5091a0134525898f10121552026cdef1b8a38fc0f9402d804e15745218a4b0fc236bc0448d5f09d6325c10b82c500860d743038a4908e232b447c898f093a394c2588cd713fe12d42298a4703be0a5c0bc80091c7e31242788c9f196a20d46b4847f0b66184462e838513aa19944158db90fd20e1c316802d14962384404883b00be05bc1ea80c3018a1082016cd5f1bde371402640279abe13ac64b8217058a010c1ae8607096229245238cd713fe12d40448699195a292c14b80ed005a0c0428e89710a1a009a016cc5d07ee327c65a802d0d620252016c4b305ee00b404f8518812b0d9c19b8def1b8a0c042868471093a394c6af8417013a23cc73d8cd707e635d441a88d11ad238fc2448d7d0262096c1c889eb13c2180c12c40899496290c470822f0cfa293a013c059052e105c17d8179094e023c23187b7148204dc4f08089004e295c0a4404d9aea1274729848d09421acc3f78db9122a373473987c509820fba021c4eb192e085c6af84b1148e335c21581df17ba1b7c162804d1cf635d462e83f7193e143c4ff84b5012a37bc07b84b10dbe291c02680951bde357c6ba8cd709d6325c1628c5d07ee143c4ff88d1042e10ac25a8c9f1cf601640ef83011b8a010c17f84b30516059c6558cb5025e12246ba849d1ca6357c5e38a430aba1a4c62480c704d606346dd83d081ef36bc2ae845301fa31241c2835b08fe0a1c3088db90591010e6e286df06020d9c2588a47009a02546f78d5f1aea335c5e384eb192e0b1462e83f70a1e27fc4688217085612d473d81df093a394c47983f31c7e048464b8bc709d631741fb8c9f00b2077c5ee812f0e7e32d41cb8cab17de2fb402181670a2e03da090c4890262063462480fd8b4e08b207bc49b024102563588a4a809b13ac64b82171abe12c45238cd70856077c5ee84170dbe127472982c514860bec71f8c5d07ee327c28789ff096a37141ac8a0f05f6129c520868f00b2105c525898f11a6188c404824d08c6086438287b705f6105c02c8463094e05e4286836706021a640b3843d08ca10ec4b7804d0afa0b441f5805f05a60b5414f829d06c614a41be80fd01ee0d844f08089012a19440a181ac84331f8441d821912d612ea1accdef013a36bc2ae800908a6183c624841f070a18b41ad847f0d661fbc48a8e7307de0e5472387c51b9a36e46ba8286813b1a64225809c835b06b43c242879abe35a46be8c97178e0d6452141cf948e129c02c8401053a073a097cbdd192e2f1c521844f0e7e04bc41a41318aba07ca002c4eb192e085c6af842b096a114c5ee849d1ca600140988d6908fe20ac14344d3949623843f0898f0d3e16ec1d782010ee221ba267ca4b11c2240c482823d117619a2260ce47072912de3ff88a88963292c5218a4507a619dc11643d19b9a1fa43f78611073a18b41e843959ca6127436a432b992e311c6558533149229143b58774826b024c11d40478872011a097c12f072d04ce213832a825f04bc4e340c79aea357c0028d691afa2f7464b8bc7018e04cc3da85328267325c5e384f1193e32d46af8a4b149a290c25089eb0a6604d40994185948629143cd81848707293400b836705f6255a0f2cc97188e13c464f8a45006a0e0c0f2427d85d2028414441e5906a1c4c64b873f106a0e540f2425384a609f2250cd750aca1b3406344578f361eba002cc9717ba0aa464f8cb5178e115c41a8565000a)) (q (ReplayFast.packedGroup 6 0x5dc0d98430835b198c0d64231930225f4409847683d30e6c1c581e8845b38fc24e822c835b285c1cc81ac83871b247378631038608c20c2ca45009a0614481875e830b29140268315128505be0b78e6f030a0daa118c18502de0daa0d6c1ad038605bc1c081851c7e0f1a0e0ce6f038105766e2815c845b18b41ef42198b8211fc08c86b303e7107c3f781f28403291c62e8200842b285c318818306d6081420d81c283b31acc0c187ef03b20daa100c1df0ee907ce48a839b03d306f40d983f483b324540e9c1b30409073e27583f7148d070e73a8422838339d429b41bd9ce60a120d9ce73084506b67248e5a832f391c320418d9ad616ca0c2ce7b13a5060e73d82aa82ef39ec191416f9cf617620b3ca0d06f10576306837882b7114c1bc4155941a183a0a4c60d0c2104ee2e98dba826727ac6dd41318266294208bc3f9022d04be247885c82431ef40e9411587f6291a082c70b148d040e2568196806b00cc62e83970382291c51786d10069039620b87da818f291419d875101ca164c41e80c681fb27ec46a40f79486233c41d8623134a244a03eca4d148e016420b82e90812005c2e684af087202842be87150476278c03e830706220c3c18982a109b619441908153052a072a078c813119e200c2f484b881cb1c5c2f9879b13f61a043a3833b132202d441087e70d4213cc11e86a7075e11a43ef886f0e9618d44fe4011882e0ba413e88f3095e016400882cd0651036e41f890113ce11e2063c3af13f6206c31d8588813b35844e6409582aa04ea044c3530485021e5248a4d082e057405080170666021c226866a810f29241ab8a4d0142038c00b84a902b50196522859309cd018e078823a809b29143d187e68067091c5234027878a090a002c005149900965238c5d004d0016019800503f60094019804d1492151c031404d806600140268a43149600942f385f1016a13cc044841700ca0252026c1fb149100ce528883f004a290c3cb800503fa1fe439a8782805b1fb419c402783be1b3a012ca471486009452588d3000a07f44c78809030a00b40128185149620244c78a47000a009c0ff8203149a0bdc00b805913c615f41498032805b11ac47c81fb03fe080c5248a0f149a105c02c82f70dde0cd4520868f005a17ec2e581b3111500b604e8a4a804f081c524842f1499009600280c903f632ac52484eb192e085c6af8cd7085637bc16281fd148e31741fb8c9f0a1e32d43bc84b5009a39ec0128e53149a35d4468802d1abe291c2758c5d07ee00140648c97058a143c3bc804d149600946ba88d1149a07ec5248e7b042e335c21584b51956327c65a8def03fa290c04384ed01b6077c0728c490ed20e146b4848913aa128412d826b1b8a36ec013402d9b5e157407e8453091a2914624861103be031c1358db90bc21fa43f7839d10fa00b2072c5a701ed036e52280e501ed021e00280c903fe01340128a4d04060bdc5218279148e357c2758c5d07ee325c162850f0ef235d446881fb149239ec10b8cd7085612d46558c9f196a37bc22b8a4518921da40ef83851ad212244ea84a104b60acc1358dc51b76009e71f8026804b01345238005019207ec524820303fe07f45258a43149a0bdc25788e103ba005c20b80590596278c2be8409010e291414983fb004a229c12183b7051a292c4c780b50fc2036c2d486730975021e525859901ee11d4482808701c903de14c89ca809b29340648547000a13ac64b82171abe335c2158a4718ba0fdc162850f0ef212d40fd8cab193e32d46f7804d1ca612746ba88d1020a357c52384eb18ba0fdc00280c9192e0b14287877903f601346ba88d1149212747298547042e335c21584b51956327c65a8def03fa290c1eb8dc501ee2914624876903be0e146b484891c7e27546be84a10aba18cc359860f0fde0e1c48a839b1ce609ac6dd8dcd020504166d7855d0012114c2468a45189218440ef83851c7e275420f84a10c5a36e43f487ef122a39cc2ae8005019207ec6558a4919ae37bc0fe8d5f04d61784081c7c51c8e0e5423983ee81ef0014521879b022901360648547000a0c0c52381fb149207fc5258a43001229140bc898f009a03242a3800503fe0e0c523404d80b2005c144804d0afa00ca072ca450cee0f4a06dc8231495010e0a880428193294450388fb13ce20fc10a4005800a294448089e7107e281c10a40658182019200ecbdd003a092a04fc7c50ab90256525898f13f6292c47087e10faa1a742ea88b10776163c10087e113f619e433f81d90491001652580050be2290c3cb8a4b0fc227ec52188e10be6263c117830911f21ae415f88410e89022652587e113f6290c47085f3131e0224267892f037a19e41d788bb10f61f542c783a280c7292c521871710a6291c02c80628113292c521859503061322040c1e9010215f2034c98f11f220244bd4063931e1e5c3c187890c3e186c0e684f311761c0c3f18102805b1f1450b863105560dac10284830a4d009e729849d07c500165268dc5148e12c40ef802d0aba290c5258daf131e009c2758c97042e0b146af88f90a8e017466b8e7b1aea10ac0318e53093a08bc5278c5d07ee327c28789ff096a2344229860f00d220246f7800501120a5c17f822f131e017420b83cf00b223843f080b50f4e283c3de89f70d2a1e6441c828b135a) (q (ReplayFast.packedGroup 6 0x25671f816680c7018c0644081800a0ba4007827f0d19018e6b08003149211c42758c97058a0d746568c4909e21a941bd8a45148e335c41a85b1000a003c28680a101da085c1c684b51bde127403185391ca637145268d750ac21b3471f816680c7000c007850d149229140fd86c3148e0a5c0028a4d01ca018c26f84a480c70d9c1f8836505d203941d084e9064a07dc052405b949207ec031403d931e2602007c0c9001e1ac46d780050006291c007855d09d6325c162835d042e32b4524847100b60e343488dc50232335c0388e53045e37bc6ba898f11f21274034805d149e1a9441a80610d661fbc1ce862d03060dac10281b31c7e2452007c77d148600f44678a47149223e400281fb0c46293402c883b082e0204002803d149a15846d78003149211c42758c97058a0d7465680690d4a0dec6b08d7511a222a46e2855d0d66085c30384b502b6291c66b88350d9a27246e6898d073a003c0388e5303850206522879b13221be44a180a702e21c0c4d682ff04260b5c19a818f01020d1c043828f0db21102043c34514920a5c1d0825100ee057c508894e810329240fd851f012901c65248297149a07ec28f80e30321003e00280b9149a2924523821b05d2290c31188cf082e20ec02c829711f2279c2f787310e66051c40189790516058c2e2815106820d0c00783a0809b1fbc10a403d819213ac0018c97058a0d7410b8d610c0e36bc5248471195a1274002855d007a016c25a8cd7149a15846ba88d11152049403486a5106a37140264069839e3172031c4a5008625843b7405b99ae27fa01eca4903f6291c002883f140e0a5c52682e900b2105c10d805b09d2137c29e8077094a02540e8822d0fda0cd414584331102291401e815f014207dc059806280b736bc2ae8005000620fc5268561178e13ac64b82c506ba085c6b086071aea182c47c8a471b8a046420b805905d2292414b8a4313ce206c0fd8def08e232b424e8c5d039e1a941bd88d111521acc3f7839d00b6001452685611aea35840018a4908e213ac64b82c506ba0dec46888a90d66085c303860b023237bc3f7839d148e105c14b8cd7018e021c41a8e530d9a27246e687c5142e065a02dca45188e2644212838517ba0b5c19a80710ac61e441a28a530b3612a40e389af0e5e37342eb8e530c5a06b2026cdef11a222a435987ef073a2734005c3b903060dac71f81d28007000c0058a430e2e28c2005ca430006188c0c28a49148e0a5c001805b0e3e29345218069000a02841748721100610bc005804d0f2e27c42aa816902c6124c0ab809901020b040df83d880b7290c5188002809b23e40018a430c461e5c00285e70be60c64467883b077e27ec526816b07620a4419d805b082e29245238059052e0ba40cd40038442001404e8003018204f452640039486000c3cb87ae800702740028003018204f45264003948623e40018a45009a11ec025864f03ce1cf42de4003949a105c523805914920a5c00282e90ac2077c52187970186000c47c849d1c7e2f1c27580af013a0fc466b8def0f0626a438f87211aea025c0628e531ac210b4215860b17ba31740e786d713fe23446e281670d9a05841c283971892047c1b4875c818b263c24b40038e46000c3c140c3800a02740728a4c813f0b646b08a150276027a04bc13d018a030c072853d0a86105c1748a4906ce0fc4173851f0cae1c543b1835501d2141404b80ff04ba1022063c0130186112204eca43013a031c30f87970f5d031e04e8a47148602d42f9800505ea092406383a3047a0bfc07e8001149a236c472841700b210a406080c30afa27f4149829f0f561ec40ac81f4813b2934523805914861e5c04e861f0f0a0a7c52484eb015e335c2f88d61085600142b082250aba36bc6f78e3f093a013462e813f039e394c36b89ff096a086466b84eb039e1b5c4ff88a91aea234210cc125083e18b40c1836b040a06cc48a87ef1b8a1aca0cdc9fb148617cc3cb80050af626941d886dd0236091c14783a109260112094c8990fa102be6568a4908e20db204eca49044a157452185f31b5e335c6f78797178e13ac71f849d11f2179c4fd8d61013a181438f86790336291c62e81fb074a0e9c14f8bdd039e3714291872f0dae0f3472989ff015e086204eca4d1bde290c0948a430bce358466b84eb18ba073c1e686d713fe12d452389fb11f238fc0028a4d0ac22924112855d1b5e37bc51c8d75148a3124468842f03be0e144548e5302c2371409286b3083e1fbc04e41298e7208f452185e71ac2335c2758c5d039e0f3436b89ff096a291c4fd88f9093a38fc52482250aba36bc3cb81290e42132c3af805b189210bc0ef83851ca6058423f8125083e18b40c1836b040a06cc48a87ef1b8a1aca057ccad015e29220f4ce3f024a07a207ec2f501fa08f2124c2f508b208f2123ca43048e27ec1484215873a0852120ccab0d4908b652483a102a2098c12741e9883e08b20ecc41f0fde09020e1ce3f093a0e6c48a8183036608141b541979c7e12740e1416f873e38fc24e848102dd059e16c8167083e18b42ae81d8813f023c3f781671b9a107c04f81e882df06cc0cb816e838f202c0e3424791f209a204ec55d1b5e179c04e821483a70e2c0e941498aba0522116c6b30fde08b2120c915073609020d1ca43119e18740d181e08483) (ReplayFast.packedGroup 6 0x1420b8a4700b223e44c880b50b4e06e419a83471286115c0ca80c108521ce43ec896b0aa2091401a88350aba15846ba806909d60b141e1860b1b5e00f46b0850f13fe2344454812518ba150c55e86df032612740398dc5188e002a023ce53009a1f146e28dcc8023293420b8a4700b2290c00780b5004a000c2d3803d1ac235d42ae86df1b5e00142b08def09d6325c16282171b8a00447298c5d039e143c303860b008e13ac64b82c5039e143c66b89fe808f234445481e8807b23e40028a43071222ec1458a3b0869004601289911486003c3cd8a0f149a291c02c86df082e00741478005095e0044199810302a610240698a41088e11741a18347056e0dd41c7855102e201940b681cb0182051414a83e102e609cc3f94025801e15745268a4700b2000c36f84171b5e37bc00e8193093a13ac64b82c5148a31242788cd70a1e0f0c4ff8dc5004a2af42a18d750d22046462e8073070a394c02d80610d661fbc1ce862d03060dac10281b31c7e2452012cdc50006291c00e8cd709d6325c1628c4909e2143c4ff83c3148a157400786df149a105c6d78def032600947298d750d2231741c2805b00c207a2012c005008e23cc1f6843902a6040c05c80a10286007c011865107ba031c2be8657056e1454222845508ba05cc15d826d062e0c1c151401d801e290c012824d003900b651e8334803b009400782071b8a00145268561004a35d45e384eb0006325c1628c4909e2143c10b800f0d623584303860b04de105c2ae8a4700b229140ef803d11f200b41f88cd71ca610b44ff801d18ba234450a838502aa016c36682d90d66013c1ce81c2807b009401e800f049a290a02dc32d006500f60028025149a15846ba84eb0006325c1628c4909e2143c10b800f0d623584303860b082e15745228a4703be09bc2c18daf19ae27fc62e88d1070a22a41968033024a1b344e487e9005a394c6e28dcd131a0e740e1401d98ba2f746248a45192e080400e83ac805b028400b804713c601c2012c00f000a290c0168a51004a00f41f8836708ae293420b86ec807b371466b800311f200944c8800f149a291c2d38a43016a35d42ae8059082e00142b08daf1bde2f1c2758c97058a01a422b81b9018a143c1e18c5d01822f7419a82d71ac227fc30583450742234408c82750f6a14fc4548035072e0a5c359883519561fbc3668105073a272447b8dcd142a1f142eb839902dd00965268a4700b2001403b83f1148600b45288367082e1bb444785430006143452280b9001e23e405a80251ac2263c117805d007a048414584d1028a0cd41d081d50e5900966e2802d14a2001403b84eb0006325c1628c4909e2143c66b89ff1aea291452381df149a00c462e8385065a016c4c383c30d22394c2b08def093a1b34012403186ce0fc421c803080ef13ac0018c97058a3124278850f148a00b45288a4719ae27fc1e181df149a01646e284170aba36bc6f7849d1aea1a4408c8c5d070a0cb402d80610d661fbc1ce8077157a150c0398e530c5a060c1b58205036638fc48a40778aba13ac0018c97058a13c42878a5119ae27fc6ba806107861a446f780050022394c0f44073800a294405c80d300f901c60508439002e04d426d4011808e10e40084033875600ca02dccd7109e00ce3548564805b003c41f89e71465002e2758c97058a00cc28789ff1bde002c3ba89ce8017018435987ef073a27246e687c50015009671f8166801f00940168077004a00b45248991148e0a5c47c81fb0aaa0bfc0dc800f04aa129404d8a1111722904039400f948600b401288ab000a291c52689910aaa0bfc47c81b90df2161c02c8a4903f6003c1f88071082e22e400388bf148210b419a8211033a021a016ca4d001e000c0408a510a1a29240fd8a45148e0a5c47c80050172105c174808902a2050c252816304a6016c3ac802c8113001452682e9082e291c52280a1001e292400180ed07e20164012808114a207ec28686c3052e23e41d083350dde0c941a982c10ca208ec0cf4081948a29245238297004a003c00188f9000a21445038461149a016404081990d82110c2708803085e1b0c20b808902a2058c4bc4089949a0e8417481d1066a1fb414589551236260a040ca4500062924012885108c2003c28686c3149a291c00283f105d202e410d83670102145c27184df03ee25bc16086b1012902060028a4d05d2105c5238059149200944288461052e003c47c84a5045a0cd414586ef0102022204ac3250dd2094c380407791f21b04221841880c71acc2ae404f8266023c6e680a2804b032400783670006143452481fb004a26446f78a4708e213ac64b82c506ba32b447c849d042e001452180690d4a0dec1c68297009e29346ba869100e215841748cd700b2105c10d813d1ca620d417980c1130e1e6c4a181b9066a37140ea8e3f02ce1b346b087ad00ba0a6440c81ab093e04bc08d878f07a5013e524829706ce07ec4c88a4d05d2016420b821b01ca0bcc26f842500ee08b419a4025819200145238003149229140318a4d0ac213ac64b82c506ba085c2388cad189213c4352837b071a1a446ba800f1bde127466b8835130e01c40728e531b8a009447b89cf012a291c0018a4911f2003c0028a4d05d2105c10d80ed052e07ec28686c3017213a426f81f7094a08b4027828b0079)))) (q (q (ReplayFast.packedGroup 6 0x2924409881114461d3c213878280db030c0338a451322279c41f8901004a14443698433102624ec40f40678166030c48089e7000620fc04d8a490a5605144dc8a4b080a07ec141850d00da032c04580d500ce293406d87e5081e0ba403840db8006292c20282e90e1d035605980c31202279c001883f0136292429581451372292c0fd82830a1a01b41618a4d0006292c20282e90dd1032e41f80b30186000c045850d015a07ec04d8a48818f279c480882c8187030c5228a4700122932061ca4d000a031c4f3883f0186151c17d841704be23ac16d81b70a9e292c2b484f5076602341128752818f00142558a4c818701045228a4d0012291a039c1fb068a0cfc03940bf86e607b2059c03d006d02be0db83b2814f010452240a5856a05b2051c5cf117902862138a5081231784048409d9b5e15741c9407389520a0c2b3806680d700fc1fc88b50dfa1682031c4c3048501060138a4680731944141817904ca0a0c0bc84c50351009e41d806b1492027414180bb004e027421b80bb014229442a3828302f200e41e083b30a4a05044c7875500821f0452687b70ca200240d740398142027416e80bb00d629245078a510296293438287b705f6105c02c8009008e1fb44c784630072050c465809d02960a0c0bc828f03ae06bc03180410b5222e42c284ba80730ea401c80b5039208f43de810702161a542a94039931e1edc04e814b0176028c21b80bb14a2151c141817903b600e439b8073035e01fc270820b0fed028e14182430752021440480d4804f292c05183f9007e1f04126802681470a0c0bc8a4b0f66122c1fc803f108a00ec32881b1048502860358a4901b5009e14181791496009c0a181a6804f292c3d9802680d7027452684a707fe02ec3db8059052e197c035407b817a01ec1d980c8808b00bc1418a510a8e02843fb84bd00890286528807f06e602f403c8223046611ba04ec0c9000b151c002409b93ce282c04d408193220202020c041007e137204dc7290dc1026627088b0812f23e44a185550926032a038c49300e102562708164812719741a682770a21023e3a1878b192e2f74487832d14a60ae44ea8bc9145a32aa044c49300061b4c36d814f148900be0178036810f124c4c7807193221b6c0384083869e0d2c06f4081948a0a0c24986db017d01261828181009101f618686b70ae101de05d87c080e7044401c82830e6e03bc11486fc80c70104522828300c62092038ca4b148a0c7c1d081430b5e06241134005948e000c00282f1149a1edc20b8009099a09841578a45087610f405089e30afa08ec1d98917012619444cc404583ee0eca01bca4d000601c40228547000a291c00484cd148a10ec21e8036809f2454027404594861e5c3118073077e20ec46785f3000a000c03b848b05d6179c4fd82b1148e03dc022828f06760e845248297082e1a0a039c0710006151c0018077148e001403882df087a10ec0394077948a000c0048a46806f001400182eb12ae0a240bd803680e70d9c363407194a20892034cd7500c101962a084a314c1018e54b81a4809f06f436481c1040a0daa023c54709c900f60178a46806b273c0e389b1139100c645c8554804b241c2f1401f85b2057403181d8803b12dc35940119b5e11fc008815b03e500466d7847f0d9a36bc3598371025a1262007c55d0fd1002e41a874900b5000e001800505d22932001c00f0afe000c00e873b0326003c2758c97058a0014521800b004a01a42878cd7049a0f0c4ff8a451892291c62e838500b6170400881fb040632ac4ea88f7031a29342b08d75139e0b640ae801f05261ac41738a151ca604cc04782b31b8a013c1ce81c2803f003c5218623049a001400f8023148e2914328814309de1e7a008c00b00d213ac0018c97058a00740128cd70786143c4ff8193001e290c3118c5d049a31241c2805b0b8229140a18a470a1a1cec0028a4d0ac201640088cab13aa23dc0c68d75139e0b640ae80311ca61ac42688a15015a1ea4099808d0152023c01a8dc5009e0e740e14035801e283c47c8a4310a211e435d840b02c627044c0891b12a500c6523850d05ce0454149808309a202b2012c00b003a064c147800f000613ac64b82c5000a36bc13780690a1e00946248cd7078627fc62e838500b617045268d750ac201842ae81250d62358436689c90fd237146e6898d073a00c4005801d051e00945228143003e008c5238651149a105c02c800502a603741998409053a0a54223834302e609cc0ea87f3092214f444340319ca6070a012ca430c46233c00788f913221e6c2d385550df215ac2df80f5100603c440889ad03c217a40d187bf041e07c43d5802a8017000c00e873b0326003c24e84eb192e0b140028a431bde29342b0800b19ae0d9c1b280c100d2115c28783c3148a31244ff8a470062394c62e838500b617046ba89871b8a009400786de804b004465589d511ee273c71f8166802307ec011801b09a2131a005c005149a15846f78003003a1cec147800f11f22f1c2758c97058a290c6d784170dbe291c02c855d016a00944c885a71aea00f46b08069128606e466b84570a1e0cd41e189ff01821ce40ca8bdd068e182c46884290fb222a44b581250aa2091401a88350d9a27243f480470006007439d801119ae290c007802517ba2f1c64b828f149a) (q (ReplayFast.packedGroup 6 0x127447c8e3f148e032c01e8a4906ba27fc172869100c20464359841f0fde0e6c01281b3122a394c27c88b10c5611440ee402191f2005c52280111286019c001836702fd005e008806719ae127471f8a47005e325c01e80210d62013402d8def0a1e107c4ff8def149a000c0fc8d7504ce00bc00b80711ca636bc06a8061122a1fbc2ae8dc50d65005e00b8439047501c620e87a48043016c0088021148e00bc64b803d18ba335c03889ff039e143a038ccd71aea293406582e50d22261c0388d5f0ac20172038cd75130e00442bf8cd701960b943488a47149a099c01780030d9a052423f8daf083a0bdc04140218006291c017828300ce35d452680cb007a29241ae8cd713fe0b94348898700421b346af856100b9016e52381df0022019c66b8a4d131e0404093802f192e317400186b10aaa0bfc00e804d01da1a9402d87bd0aca07145ee8070809b31740e7401d948e00bc0018cad195607ec02680bb052e105c02c801c80cf1fd4033402180420522041c57f06ce293400186b10dd501c64878bc918921ce4025405d9b8a03ba026c23504561e7201ac2d9029100760688106802300444c785548023291c0178c97019600f462e800310122bcc45d85a312e62934140805d01422af466b801d001a07e45228e3f04f6127433b85a70a220d7427c89ff071a073c34880ed00221d9400140119aea20245268def00063714008825f1abd007600e880900ba028429e85430b460a2c52682ff148e00bc00180590176105c19a803503f604dc0688466806b22ec2d38a48803b20240508cd700ba2af429e85430b460a2c6ba8a4d1bde25cc17f8a47005e325c01e8c5d000629146248a2903be143c06e89ff1b8a1574372825f00b202ec20b817f03d607746af83351b5e23440418119006a000c523802f148a0a0c0fd80bf052e04dc044816301b61fbc0a88085003900d665586a517ba023c246890f0d66275447b803500da013472984f904e20b3406988b113c6138403840899c7e127420f839b004a06cc48a8e5309f2026404440a1901a04c202eca4d000623e4358898f018a15bc02e8def0aaa1aac62e80df0142073c01e8a47005e325c28782811aea263c47c800306ce0ecc66b8dc51b5e07e406e89ff0aba29142d3867701da144403084f901610286050864c81b323e44ad89ef11610346001825f03d6292c06c80d101b5011e023804281e329140a189f8803f1b3400f402183f6192c16c8daf004208fc26340ef82aa1572076ca49195a1032070c8790aba209a067c4570006187c30d8a4d06360bfc47440ab948e00bc64b803d188e13c4287405f8086011e5268417008d014e3a1878b19ae016c5ee890e808f293402980ab00be2934023880914960cfc02980e1019e152c24988f90371038652680471012292c19f80530672291a055c2d700b2291a02fc05f0082291202fca4d0012291a023ca4d008e01045228009148d011e023828b13e1011e029883b00be062c1de89b5149602ac2ac803f008e2912055c4930aa9017e17082d680a7293402982e91499014e52582fb0d61011e4c8855480871df40598a4d11f2017c5258a4700b20a5c25481fb0176105c086821b08ce090c0a88043148e164402983b3008d010e0558a4702a20a5c0fd859705c6010c0708686815729144c881b903c6072c34380ab091d017e5268a47052e1ac405d805f04c103ae52282830282104a063c28303b6280a03cc005017a01e201cca45003200e2061c239046e171a012c0c7018605da00fc01f004a059a04bc097000500b60168a4c81d30ab400240bf817e0012032c29b00c903960178a4681c707ec01285ce806b00d45264005800a000a06fc3750ff5037628783c305f1036e47c84be81ab18b406181b3018f031c1b540cb98ba291c01782c6807b3174523802f192e0d4201bc03d006d031e185802504090116012804481470094051404f804a013a008c02500210136012804c818700940c1409f804a027a058c02503d1026e01281c28113009429c407d804a0bf203ac0250d3101ce012843e80e3009427d406794a21ccc42685808053335c5228c4713960f22012c02514921ca450580c6804b009406180030176293420b83ff00e607ec0338a4b1202263c02e802900ce292c061898f1202009400180bb149a105c03981fb050601f441f89e70fc2103c198854f07ca068410f4029948a167401481b90a9e109c41f89e700ea01c4523865f00b20b5c075407d8186000c0338a4b0a561042039c02f148d01c650587291059019e01280c30006097c526402593ce17bc01281b50186000c0a289010e66200c523808112f50096012883f01350096061890113ce20fc012890113ce26e452587cd00cd009652289910da610cc0128511102624ec40f40679492030c0338493120201c44f389b9125e1f941928a4b0166000c526807309b2135431240678186000c05d8a4d00ce279c0618901000626e4525803f00e20c743f28931125e0c7c2ac80b30506292441f807309b21354285850700fa279c00188131022109c04488cf0c4621c43228782811300fc14186b7074225840218a4680fb01ac1f4841503161c043c980ef00fa02c40444071818624044f389b914960fe4001406d9b8a15744e2406780da019c522883f0166030c001808b0a1a051433b809b0da6) (ReplayFast.packedGroup 6 0x2914075868b004e07e41da400d800a02bc16d40078f6e291a001c43b094e002409c8a44800300040058a4a8003291c0098a4d002e00044c8800311f200642b586f90c4e212439389ad00b2283c2fe8509000e219444b889b10d221b42cf8a650f19001e1e582091115000e1748a4c8003000c522828300262934003800102ea050407880c70016025c1d0824305fe259400a83248003000c5228013001a293400382ed0036000c52281430102000440985548003291400680030efa02cc14180f10526000401e8a29192e335c06e850f13fe050c04081df189231740098a4d0ac235d400b87bd17ba243c1968033130e003c5268059000602cc52282830286049c3138781053e0b8c0548021002202341f3400f89e602dc4bd8d610d9a00d416c88c3001d006e1d0801d003e006c40480150649006e3be8a4d001a004c176801f05da000c0fc8327076608ec37d847c801f358452680590166050c39d8023003638fc0ef80030506325c3c08043053e32ac17189d502a602a447b8e5300422854045813b1b5e003c1c380910135007e52682bd00ae035a00ec03f149a01440888242802b0fe4001401385162934003800307f20ba4523800b11f21be45228981000600fc24980810f1e0c7a006ca4d0efa02cc003800304ce080c03f83f905d200945228283010e00341458230801b0094522800307f21df4059807f007e02f414180f3017200540068013003a080c52682e9082e03e407d801f005a141c056402584ce006400b401f949a0ba420b80e902260cd42a18700803326442d388030aa9005e5268a4900321df40fd80171492011c001401987fe000a00bc6290c4e13cc31180c10166001c00188c31182250c4bd81cd148a124c36d8a4b05060fe401d82e90ab207bc18f82430fca050c035866f0349001e0648003004a002c5258d61059e0a3400b8a4504f6200401b8c97007a317472989911c7e311c3a1855d07f2335c00f87df14d21e2c28789ff096a37142aa8a4d1aea234402e802900c2001c02986cd05b21acc1c3809b131a37344e48daf0a1a0d9c00c8a4900b61344422402984be000a00fccd7002e291401b8c970016292c3898c47000600c42868019149232ac01586a5106a00a400f8def00ce1344026401f802e29140128dc500163584167828d04f6200424e8e531c7e12d46ba801e8063000c0058a4b006220ec12f8a4c806336bc66b802500163584167828d002e291413d8037192e394c71f8c470aba012c6d78dc519ae00940058d61059e0a3400b8a4504f6200401b8c9718ba291c47c8e53132238fc623855d1bde019c3718555015626042df8031116615ac6ba89ff0c16234408c88a90d660e1c04d898d1b9a272436680530de622442bb880f02ca19741e58877140225144fa8511030e11b422f833c80973714400803d093a012c153850e809727fc25a8119083e035448a87ef0d6622a46ba88d080572f741544019802e291401b8991051a006400181fb04ae1e540528072804b00940058a4a804b009400183f9157a00ac524805b149a012c001806104bd012e0158a4909a2293401280030096097a02dc017148a0934067404b87b62112015c0030056097c526402b800600640308046804b2f74059802b19ae0092015c017188e1d0c1548557192e143c66b89fe8053005c62387430aae1c4c655832f01661b141bd4025802e311c3a182a90aae0d7c6e28e3f0aba0b940058d61096a00a40388daf00b6046423f86b3070e0a3400b8a4504f620040058d61093a38fc0128019000637bc033805e804b1fbc1cd802503660e2c03689c91aea1b32014c017188e1d0c154855706be0b940058d61096a0a34522827b100200dc64b8c5d11f212746e28713132238fc2ae8a491956283c2d386a5106a16c402e80290006012c0348713002e311c1548a45006e325c65586a5106a2924146827b1002002c6b08c5d11f212746e289911c7e1ed437185bf1aea1ef4366802b013d01a61b3807d040607fc17782e7149900a66d780690d660e1c0148713002e311c1548a45006e325c65586a5106a0a3413d8801001635844e48d750d9900a66e6898d073600940d9838b0f8a02746f7803110761b8c2df880f142a1ef4014407391f200dc4c88003012a024a038c51f06ce01ca025c017148a000c033807d03fa13bc02580bb1089019e6f78061802e2914314862711860c6a02dc017188e0aa4389883500b61c4c41a8017188e0aa40598c9704821ed400b80b303ca2f2405a8a45148e000c04281fb04ae018400b8a450f362644001811d0256241439286770b5a16943ab86370f7d01860308707019a000c32f8a4c80c3005c522879b1322000c2c685a502da16ac27983a3047a191c32181bb0252110202dccad01ca1b12026c10f017609343e3402b948a0cac1528bc8804308745508226802f005c0058a4a803f261c00f401d876601e411d4017800600fc14183f900ed00465238003148a050c0408554801708bc0088101024e291c0178c9718ba23e44c78a4d00ce005c5228c470b0e1be42ce8def037200740108daf039e1a94005804d0022291c06c8017148a23e42b586f9135a29342ce898f0372210408087bd0bfa030c507852114822284446820d06ee21b4015859e8017335c64b80ed00161ef44e588de809b15746e28cd71aea))) (q (ReplayFast.packedGroup 3 0x362a3800301c6019420b80050176003c1ff80070019003e0fd8002801b296c051810900aa090c0a683b28007291c2a380050026000c10181ff149a00243d08a44800729346ba8a47001200bc71f80131bde15740078daf1b8a335c06580031abe10ac01e8a29065e27fc25a8119083e325c65586a51496234424686b30fde0034002802f0012291414180131b8a38fc130800f1b5e37bc0038cd70872039c0a08e53018e127447c862d04ea090c027883500de1b3427086bd01c100365238009148a0034009c04100230d24522400f8a8e001403a8a4d087a10ec00480a70245000e5238a4d05e2151c00280090006) (q (ReplayFast.packedGroup 2 0x3c523800303f6001c2a38005005e004c08b8a4d149600243f08a4503f20a0c022823b09c201ec03f803900c5003e00181fb001a10f4002843b0d16149426b8a470006001c002802f0092165c008400d949a001417d8003000e0ffc02181eb07fa0b6c2a380bb02fa003417d8547092a12145228009148d) (ReplayFast.packedGroup 1 0x648003000a2934003800104bd001e001800b1495000e5268a4704c2003421d843d1222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a000a04000080044004000000000000010084000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a000a04000080044004000000000000010084000000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a000a04000080044004000000000000010084000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 86, 91, 100, 158, 170, 174, 187, 206, 213, 215, 229, 231, 235, 250] 0x40008a000a04000080044004000000000000010084000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)

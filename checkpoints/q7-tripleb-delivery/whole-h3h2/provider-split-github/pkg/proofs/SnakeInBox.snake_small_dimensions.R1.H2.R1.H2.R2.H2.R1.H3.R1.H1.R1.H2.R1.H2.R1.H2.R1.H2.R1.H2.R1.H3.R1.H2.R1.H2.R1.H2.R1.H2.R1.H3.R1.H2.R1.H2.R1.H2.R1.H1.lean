import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1e9)) (.fork (leaf 0x15a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd159b244)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0x105145) (leaf 0xb155b2b4)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xeadce252)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1942682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5582f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12e8ac)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20230440841)) (.fork (leaf 0x1da2f4568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xffdf825e)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd4da2246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb5563234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c71867)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107151) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43a869) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d82a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba354668c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15626c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1025fd3f8)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21c434865) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb355f2bc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744d88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d239c71867)) (.fork (leaf 0x2022043c841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x73066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf025c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748b1)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12581a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x117197) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10615d) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac2582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de39c678af)) (.fork (leaf 0x10d18f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0x11b806)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf05d9256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2644b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc758730c)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xfedf625e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235469895)) (.fork (leaf 0x1da1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10813d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb2362)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x14b866))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf85e925a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1298a2)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1035ff3fc)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb255d2b8)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a824)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x2022043f841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1141fb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x110197) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15422815) (leaf 0xca58d240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1005f925e)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1622b41882d)) (.fork (leaf 0x10f1ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc33837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101147) (leaf 0xb6565234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13a2544681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12b826)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec4e89b)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce38c63867)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12f8ae)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf75e725a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722644a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe7dc838e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1131ed)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x123896)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4561234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b9370)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4d82302)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfc5f13e0)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x15a2944682d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x106a0b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c5786f)) (.fork (leaf 0x11318f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746689d)) (.fork (leaf 0xee1cc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8569236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf15db256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436831) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c5b8a7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc8589310)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xff5f725e)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a626c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0x108159) (leaf 0xdd5b3364)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x87)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf95eb25a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe9dcc252)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x103e003fe)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd1d9c244)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107145) (leaf 0xb1d5c2b6)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xeb5cf252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1111e3)) (.fork (leaf 0x2022043f879) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5d03a)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfadee25c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x114a27)) (.fork (leaf 0x14224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd8daa248)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb9d6c236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1121fb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12c828)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439863) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10d197) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc9d8c240)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd55a3246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5d64234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12789e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc658523e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12f82e)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1181d3)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdc5b124a)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12d8aa)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x19626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x102dfe260)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1ed)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x123816)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x108175) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2844e89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xed5d3254)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe05b924c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x20220438841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc4581300)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x79072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfbdf03de)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12589a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1422744c821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10815d) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c6786f)) (.fork (leaf 0x11018f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x10d1fb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf0dda256)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c69857)) (.fork (leaf 0x1021c437869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de39c53867)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfedf63ea)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235469855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdd5b324a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf8dea25a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x103e00260)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd259d338)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e841) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc357f2fc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x72064)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae35469893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844e899) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf3de0258)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61dc39863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x114197) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe5dc4250)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcad8e240)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3184b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b4558a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4346)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x105147) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17a2744681d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b8a6)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc758723e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfe5f525e)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b2354698c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x134838))) (.fork (.fork (leaf 0x10213d) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb224a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a85d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf7de825a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1a233c668cb)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x129822)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13a2444688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1035ff260)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0x132834))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1181ed)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39857) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4d62234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe0dba24c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239c63867)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfcdf225c)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1181df)) (.fork (leaf 0x1021e43b869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf5de4258)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc638a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1025fd260)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xd618c2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11718f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd7da8248)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8d6a236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10f1fb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3646b897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622bc568ab)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce31c53867)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f73ec)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12681c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3783f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5602c)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e82c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc32855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x102145) (leaf 0xb0d5a2b2)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ae09181ac8233046414c81b102d61f8a181c3c5144a0f1a180c8a7068d0bce0ba81b085e3200453b87fe85df26fc31a87e702920a62143c28713890b7e4e4829b043d0b6e1f78a2907e10b26359897f0dd10b1e0e584b285770e641cf821f13950ae63e3878f0fc90ace0d882990f3a201a157c9c707820f2402b83fb035d0ab64df85050cea18fa155c1b70d56173c2e442a98bbe198a151c2a30ef50a9e1928321035d0a9640788110d961b4c4b2896113ae0a8e38582a18e120a6214fc80314ea201a14ec96712d60bd214dc8bb117a06b214cc813101a06c214bc97d13950a561c984768527127c236428590f60a12143c26310a60a1643f81b084ff177c45e85c884e303f407f81ae84db25c44b3847284d3128423642679046209c0d64265873e271a131c9c5109e05ac42942619c86394a10ac2151935097e10a8c9884bb085464b425b842a325212ac215192507860f08bae84a307845d6424f83c22eaa126c1e11751092e0f08ba683cb07945d0424983ca2e7a123c1e5173909160f28b9a847f07945cc41ed83da2e0a11ec1ed170108ee0f68b7e847307b45be423783da2dea11ac00b16e508be1078b24845b083c591422b841e2c82114c20f163d089e05a8b0284130824579422584122bc2105c20b15c908461058ae283d72b5410881eb158d088e1088ac28443259c2aa86d4843f27244be87a911c108761bb8344843719b4525866a843319c42e8863c842f32b43d58cae842b323c0008c90841b2e142e98b86840f0d841a5401f81e2007c07b420395f6155c57e41ed96ee06dc5bc41e5972a2e5c2f241e3970a281c5c341e1974607145d241cf8b0a270a076cb6516c6280c59f400b80162d4c5b0400b842a03b41078b2703de2c641068b0904122be40f181e103ca07b410181cf001639447278a888017002c54b41cf839e2a92101c203155d07b60f68abc83cb079456641e183c22b720f1c20715d503b610781ef016a08241058b3b167a2ca45958b25162a2c5c5858b0515e62b9407681eb03c62b145638ac1156a02e455940ed95aa03b45674215841e07bc05a8b4f16a22cfc1098b37164a2c5c5818afb13de2bf2109cb3f165227f4595421184222ac40d98ab28423078c55a420f9636070c58e41ef816a083458340b5841e08440f781eb03c62b5c56c8ad1158a2b1c5608ab5016a2aca108c20b15cd083e1048af4841b0834105820715d108361048af684172b7c0018ae084132bb40da8aee840f07840f78ada83c307940f08aca83cb07b40f28aba83db080c0f68aac8407080c1038e4f1c9a2a1a103c00b1529080e0e78aa283df07840f58ac883c307940f08ab883cb07b40f28aaa83db07b40f78e4d1c962a120f7c00b152507b60e78aa083d707840f18ab683c307940f08aa883cb07940f58e4b1c922a0a0f5c00b152107960e78a9e83c7078455381e303ca391c7228a7e83cb002c54641e3839e2a6a0f0c1e103c639247238a8083c7002c54741e1953a073e4dd8a98801726dc54540098012290c00541cd8012290400541cb801228fc00541c9801228f400541c7801228cc0054007801228840054005800a279c00341c5800a279400341c3800a278c0034003800a278400340018002277c00141b78002277400141b58002276c00141b38002276400141b1937a26e44e941af937626dc4e841ad937226f44e741a5936e26ec4e64199801626d40044193801626cc0044181935e002a0bfc9a7001505f6494800a82f322dc00541779166002a0bac7c3000d05ce3df800682db1ef4003416b8f76001a0b1c7b9000d05863db800682bf1ec4003415b8f0e000a0acc7850005054e3c0800282a31df4001414f8ef2002a0a6c5fb000d052e2fc8006829317dc00341478bea001a0a2c5f3000d050e2f88006828317bc00341398bda001a099c5eb000d04c62f48006825f171c001412d8b82000a091c5bd000504762db8002823715f400341198af6001a08bc579000d04562bb8006822715d400340ef8ae6001a075c571000d038e2b7800681bf15b400340dd8ad6001a06bc53d0005034e29c8002819f14dc00140cd8a62001a065c52f000d03262968006818f14ac00340c58a52001a061c527000d03062928006817f148c00340bb8a42001a05cc4e7000502d627280028167001c2718004815b001c27080048153001c26f8004814f001c26e80048147001c26d80048143001c26c8004813f000c26b8000813b000c26a80008137000c26980008133000c2688000812f000c2678000812b000c266800081270024265800a81030024264800a80fb0024263800a80f70024262800a80f30024261800a80ef12f4004406d896e0022035c4b1001101a6257800880cf116c0044065871a0022031c38b001101861c3800880bf0aac002405d853e001202dc26d00010166134800880af052c0024055828e0012029c11d0001014608d8000809f0464000404d822a0002023c113000101060508004807f0264002403d812e001201dc095000900d60368000805f01ac000402980d20002013c0630009009603080048047017c002402180ba001200fc05900090076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x27122f4c0010f11179e47189c88bab23ac4e445cb91ca27220e5c1cb1321172600287c48b8f23844e445c591d2272225dc1cd0975170e3a189c28b831cfc4e1457f838615fa2dfc855138916f642889c484df00041374561812226f42b045bb90a62712299c0030a65071e0e388b887830f044e345b9836e047a17bc2f713890bf617e89c4836706d4037402b836600aa1e4c3c9138d0efe1df89c6878b0f144e343c38786271a1e3c3c7138d0fc61f889c888bf072422f418d831a26fa0c3c187137d060e0c189be831306244df418b831626fa2dbc1b70b9109ae003826a8b6718ec4df45958c7a26fa2c7c637137d162e0e689a88b0f255c4e5457d92b6272a2bdc009136115e64a989ca8aef1d144e1457592ba272a2b9c959139515c64aa89ca88df11bc4e5450d836a1502260c747138510163a089c288031cf44e1430d8012130211dc401080a2752115c6f9061900e601c850d137d082e11d822b16da03b45b78b5316ae2d0c1058b29039e2caa115cb53045512666a784991aa115be4e1873f14c61d0a160c55512ce174c3654185830a26fa15ec2bd058206922b6c9cb12fe1acc26f41e3939212a44e4813f03c515ae05e80b703490d863a985550b3d0d261b083488acf2fa433c8bea8acb0e740d24551911a22544eb45278a4e2b4a115c22b16b50dd61ba8e168a7f0dd470a420384062bfa28cc519161d14f62a9853b8df61b3a166ccff059a340229ccc370dfe30e229bc437089e0e4421445358df2174436945319a9e22046a8452f8d0e07740d8852d800a06ba295cc75042631ca294cc45186e287461c44f599fe205468044f3911e275a26ec34513f60d3a227c91b089e272222ac13f07e10fb614c84f303610cd64b2896113ad0a4e1a58a2b068908d643e887913ad08b614989ca844f11fc1e042138ede270a107c5e30cc507be19a8881138907b64e38399086a0f020f2c3ed1391078e22a84dc83c306cc27a40fb861e34ea02dc05300b60692074c5db0df21bb205ac0f513e603ea005c1e30a5207840f28209172607b41168227001602d40f7820f16e62dd410980e916562d942c38afc81d32c0c58b823516522d8c0748b0a846b2c945898b2316722d2c5a98b5c844f089c599823501da2d1a116c23501da08b45a58b5f00162dd2294c1671779078e5e88bcf0a522efc0f18bc08a5308245c7824904a208f60b38bba841308f4294822b16be08241168b4c8a532dc41158b5316b508ae1048b49168e084c105c1eb165d08260f58227166907ae11585290a560824105852703d514ae1018b008a5314645884527959e145456845259902001c64145239976001465e452199921f2c665451f9b0a0e0c6c14481938e379c21c8de886eb271c1ba8e13090238421bac3751395147671981cd1c6908be71d80091c7908b61138b39045e14640f78b14844f08b428e8203044d147628c8b1282cf2ec40b38bb11386182c5d94167937e059c5d94217995e085c4e482911959146e2f187690de1146658580911619145e5b18b650b6216ac0d845098bc61da416444fb838606ba27bc28b057a09ba279c7910fd913c644f889b13ad13be240892f08e90ac637d86f9053109ce00082b104e609ba276c8fb11d513ae415854b0a81139633384e5019a06c2274c4e30e160c1a273c84d1389077e0ef89d489cb198c099866689c71c3c389829889c3353c6a88327112e271226fc9cb12a629e44ad44818902271a238c47113950176188805d062d137614783ea89b718e44df44d98c16270a26bc1310286199226ac43d02ba108a269c9c7086e0e6c1e044d187f60ff40d744cf875a0eac0d244cd903e20840d844cb909e2712264c47f073211da263c5a913ad131644988990361130e0948302897f271c1fe8129078912f62148a2f084512e64e383fd02520f1a25bc9c905120fec1f9c3f314120fb2132c265084512d62a5859a89671a5434889d689630a6c47043759c22384c1ba8969138912be14c81b10f161faa251c5e31391126644488870361125e4e4879f0716125647788f513ad124e5f78c0488f715544e24473938618043a3446390ae2712230c7a912320bc21d8c393076111761d2845b889a1082223c5dd0dd1110608b81130b3110ee4728a7511d110c62108a350849109e6fd81c91bf9106e4ca89b085e703ac17944178f4e238220ac39908e90c9e6a783271aa1103e6e58dcd11f623f40d8440d836210263c8885687eb25d44bd830687df27c407a43e792ae29bc4ae43e59a4634da1eccd8f038e36421ddce1d07750f561d2846c87a30e6423742ef8fce203418582ee877b1e7c0d8436386c6389a1ddc3631c490be617c89c4876f17fc2ef82aa876725e44b989d6876311fc23a43af91ce27220b5c15b02d509ee13d89c687471be4379438f937e18e40a1863687170e2c4e4438d93921e7c0b6838b91c629f44734333944a271a17dc98706650be617c8a2505f50e26339867713ad0e160e48384870f372c1ff8dcc870b10bc1fb844308bd0dd670884871c250db64048a4b100d0dae3f28a770fc50d8e71081cb1c450d0e2f188e086730a6c4a9433792fe0cce2f186e8863f20bc18f43318e8229bc3a343239022240c3f3431f905a06b2186c6f314da1baa185c117028a06c2184c66314be1992183c80f1022275a182c7ab1391) (ReplayFast.packedGroup 6 0x32743c98c9e87ef0fe41fb4777818219aa39dc6350c9e18dc6b7863904b61cea3bac09106211d3e37b874e82e71e443f6817308c51dce0d883ed0f221dc652487ea8edf224c20447038df21c0a3b3c5b703591d7e0a386d089b313644df474f8dfa275a3a3cd471ab91d1603881b28e8735746b7474180ce275239fc29903621e74404473d94ae136a39dc63d1b461ccc39ccdb10e6f370c6e941ef83de06ba399c51f073e0d8c291823d077609421fbc3f713a91cc637d81b08c0717fc30181ac8e5f305c615472d8fce29c43f447298a9a1432391c6fb0aba1bba390c5490a19033628287e7019a136a38dc5d70df21bc238bc14d02821bc2206c9c5050e0a142a9840c8e2b0a140d887910b7d1c4e21b84bc8e23228428385550eba166a387c54d0d991b963ac86e4890f25c424389c48e1b1b2c08986d083c70a7c0f1470b8ea211ca384c0af01620692383c7510d761d22382c1e903ce1952381c5db0de11c06148887506211b963008748831b26fc0c38a0503191b7e4e2827706420bf222dc15708b51b76227844b0ffd1b6e48c820e8db313f40f046d78c1e18340d646c78c22108a361c15d03490d461bb80ab06a110ee21d89c88d77182430381ac88af13fc0f041e3939204fc25481e3100e200c148845707d50e8e2ed83a28d6f06c414c879f10111a664e285530d9e046c2dd469582ae26fc3a884d909811a4e21a868c8d231bcc52e86ee8d1b108c509842a8acb0e6c2b2426f851a09ba1d8c3b113950136026804708d91a2e4e584a108da19e60f481e70349198613a826e837306e40de81ae8cb711fc23b43f387e62722243c487138d0d961b288a31389195616182c5034919460ad81530b8d193e6ae8d5f064e350c6928d2e8c47270c30087510aed17ee31986230aed17de6958d448beb34ac69f45699a0a346a10bc21719dd149666d8cee8a4314942904547987a314a2a0cc3d18b114be1258c268a4f304c613451d982630b211fc23f1809059e0b38bde84ab2f145ef424582ce2f62112cbc517b1085e10b8225048a09546524217842e3372112c51d044a17dc635451d8a3a17d462a451d8a32151c61f451984961504614424b8496149c60a424b847e1474603423f846e092c5f8423782ce08fc5ed4167846e059c5e344ad870622b2240c67f03aa14ba0e6c75f039a227c482896f135111663ba8568884f267448542d188b20b42141c45905050a06256828083d707ac2fd421183d62d5c108851916d508de0f5823709022d621bac42706e914fe213853e8a3f147c29f46499b923762323cdc71bb118fe6e48dd68c7b371c6eb463b9b4a36da31ccda51b6918de6b9825c8c6b35346b1462b9a96358a314cd4d1ac1189e6a58d608c43348c69c461f99f6344230eccfd1a21186e67e8d128c33093c673421598be085230bcc610429185661a8c488c2730cc624460b986a312a302cc0d183d002e0058bfc8bfb002c5fd45fb96ae08da0f5c5fb03d62cc22fdcb2d168908be715822e84a338a411742499c5638ba11ece291c5d08261048be2844708245f0400b8412002c5f3420b84462f22104c5fb047a0944124820b04122e422fdc223179917e61118bca845f38b411743639c3e0d8a1bace0f06e914fe70683748a57382c29f45239c1214fa213cde5084d147e6f18426873f377c1cf425f9bba097a12ecd8104b9096e6bf825a87b335f41ec851f1b110f661ec8d94849f32ac127424d99520932123cca7048d14866518244842f095429085231942085c65845238a4632fa290c521199908566388214847331bc11c422998da08a2292cc69044909562fb82550a4a319c2958c768a4b149464245f798a217d661d8547984a15066088527980614765f6824b97ae08fe0b38bc2846f2da410841678a32059c125823f17122d9c11b416782ce2ed228ccb5509032cb45a042039582080a130cabf040508be130822f0a3a38e2117c22f1c81098613084810a3a38da240c22f1c7d109e2138df9090237ba213c4271c050e7e1cf8df7090237b21cfc4271c01097e12f8df5090237aa12fc4271bfd097612e851f1b1909761ec8d9884b7096c28f8d8a84b70f646cb424f849e096c10b8cb884b7148c663424f8a423352126c24d049e085c65b424f8a463312126c52119a5091e123824d042e32d2126c5231985091e2908cd0848b091412382171965091e2918cc0848b14846674215842a09142958c7e848b1494646423984be08e42958c7c84731494645422984ba08a42958c7a84531494644422584b608942958c78844b149464342238446093c1058b8d048d088e0b38bb884230844126824504722e2a108c167176d080e11485190406089410882230a4d0bbe1cf89c6854737c42278df2822f045c177415f853206c43f5815f1009001e003874b054513ce6a78d5109c213ca276c9c90f3e13b227bc1b50a8e15021bec37d069513ae00084f6823f06dc1cb8125023d01be0da80a5011201ba261c1b509d510564e5847f0829106e4e383fd09850026004841a896b160425a42bb87220aea10cc219137d09fe0db827e8be70c5c5148318862b0c6c4f983148be3167452785a28bdf1b4c52886d087df0fbc07c43038606271a1dbc8bd076d0cc619889c288db11b44e5447588ea272a1f5c3eb139117b6003877a8bd718fc4df42f585ea))) (q (ReplayFast.packedGroup 6 0xaf604d88fe84df0af40d2856504dd1ece3d989c891b3209446c488592422464442842a90bb1f1c42e470189561c02385c70b13850e561ca828d0cc11a4e15a869292e3113c21544559392127c22a4489890e122245fc413117d25ae1cd827509d516f62de89c48a8b1a7c2a285590a1909ce1ca828d04e525a635285cf0c0e16da199c33304f909561068254810b021407b457592fa15d24aec9670ae50ea61d383a90349256e354857092b3140c3f549578b9e1b2a372c7690d661b924aac4350845254e6b7825a929b20944e5493d82c206c249bc6750cd124ae06480bf0cd924a61e183c9025610e42c748d992ce1a8446c48f791ee1b2a493c0f713d603e2492c5f90c71248e11b823f092607045e947939ab20f663c98d6b07b11efe33a87be8d5f1ac435781ac92372d940848b628e87351c3a1825a922b0e1c20789c8921f0e3c14c490d99fe28c4680490b938618043b48576920f270c2008a550aed1bbe377890194b21bb2390c69f0abe1c8247fc2670e5123de53286c891e3308c29c88eb98563102427c9bf0a0e213a39cc39f094a1ce2474cdd3073d1f062ec89190cca298c33445358eba14d211dc101020608ec138443388661f02294cc470a52308c61545d389421322137c28b0cc1076e1d3826e804f0a6c01341d783ae076c4ea412b8256174c4df48e7811606ca45fc3ff082227240d788fb117d23966ae8dd31ade370c12d88e3894a36c2470c9c9089a0faa46fc9c9089a0fc246dc0f113ee03ca093c125024e26fc3a886ca91b326044af48d385220c5217ec9c505fa27b417b45cb9392175452d85ca91a3023c18b48cf8ea615542cd48cd8d52259c4af48cb80060cac0d748c392ce1b2a460c091011e142245fc003036122e618888b78122142245ac1390cd122ce3d385e89163246410f48ad915a270a013c97d12bd008e0138023031122b63b48622914b04944e34757937e04ac0c441878ea21d5c0c343cb82520ff41e5412b8256271a44ac895003e01740d7489581fa021c07b41dd914e0d3a0eacbe917d607540ee81ae911b023c188488b8202040c4ea405f80be06ba1e8c9cb08fe0f4219cc9cb12fe0ce2423c1c503611ff60e784c08b0b1614260477b913a22944eb473b938a259c3fe473384f6212c2f44649922620443c142a3938e0a8c32442618546211c1308d0f1a42342439d463785461dea30cc2a30e6517e6423863684bf0a8c12f43d9908e0f62106c20d0bf114861fc8520848f0fe4123424d87f20932111c3f90c31082e1068222840708341054167840608340b34209841a082210bc203041a0fe410b452f841a080c2974519841a080c28c424584060834122423f841a080c11f4237841a080c11b40ed841a080c076424b841a080c1258c2c8c0b002c302451f8546147a1bac2a306e914fe151853e873f0a8c1cf463b84c218ea31cc2610c71096e423825a84bb211c6ba825c8f2709846d044a584c2368a1bdc5810b0606b213dc79304f6271212bc4a508920dec12b830c911304f42dc4887834a0a341884025830a00940c5488587222722441c9c5035a216c3c784ca860b0dcc1a2429185220c1242ec7a50f1116f62de8a710b75216e414882b0359215e05580f685f3271415382f890ab0d6c1a5485392fe178c3784851938a349c1938210909f1d742c7484d8406083411b84930acd10962118a3908490b361668cf319ae337a421c3630a460eec42146eb8dd62994374484b8f8e1f240d64835856a0d741a345fd87060d12005c20d0bfa212c5e98779106a002a425c22300151de60e08bbe84c3366c1778d9c841b271c5c28b87041a04ac4df42038406142c13043f987f21de44e248479af2229c6bb48439c6208ba41ac20b04111c5638a89c4905b159c5e0482388960faa410c9cb093a0ec2031c6fb00c607aa40fc6fb0a76018e06e86ee80c3018c030831690170a2419083148f371e2c3cd85e882c305842e240b9819e02e40d6417382e62712401c981131611d2016c02d00552006526859c8ffb27143c9855509951fee2ab855505f11fd63d488ec8fe710e44e341638fce058c3f241458d96051436747f189a20b6a0b0c1610b8d1fbe24787e988f211da3f1c43708451f7615f87db86e613723ecc04f0ca91f5633885d704351dce14c87728e77347c69a8d470e751f4e21b89c68f8b25fc38147718ee21fb23c0c8130f011f0e24f8476843326fc33885d1043229242f547c1885e27523dfc671036119266e286490e661ef66e98dd5070e36e46df478d8f1a17a23ddcdbf1b9d04d64e4813507fa0b6a163c3f709060b1a3dcc6fb0aa607aa108cd2f1a8635620f5c6cd14ae1b3a076c1eb01da08423dbccdf19e51a3e5f4868f17d507065f481c117d51ed66a7832f1aa100ce019818c8f6717642e2814b0cd51ec66d68dbe8f5f023c078427d938a1e4c4db827c8f5b08f41284777841e178c3bb47ab97d21a1c5f5479d8bae19ac0a486f28f2f175c37881490cd51e561bb84c581f20174138411b82361bca231cd4f098a354208dc0eb01ba16ea089c11b022616ea08ac463022a132a115c5d704551e263c785e88f0f041429947858f0226fc21b89c68f07200c53988048f031414483872c8eff04e40a6838a8efb2fa433f8bea8ef727246dd83870c7a370c6e987328ef3327413d8c9e87f3) (q (ReplayFast.packedGroup 6 0x2b56292856895a7154c08981ea95a31a7434f81ac959f21fc2de495b9396259c4ad4acd8426198a0b9c17303612b2e50589ca959330dc37f8c388f4327243d08aba958f0904078457b8eda15ea562c69903612b0e4e186b31215190e32187be86a30d741a84ac18d6a2afe2ee85b6957b0f241e28487020d2aee47d85e695671ac45594ab981221ca2280c9bf0cea140426d4ab791f61722556cbd31559167e062859e956b229c1a34ab38abe152a558c0e701ca0612556c24515592a5e1ba852b152d2abe3da81af0657353c1958d50955b124c4168922822b045414c48cb9a9e35443da88cb08c519fe33f87c0955719fc34381b0916b052445a4aa98f4a2012553c72d0a060fb2552c1c303612a8e1bb83448fd3098c08981b08d5b228444146ab8d561ab4441449189221fa210bc2170ad12a862818a9f817e166254ec8f311f2275a54dc12b0315205e47d81b0891b205c0d84479939611e4246847495330c9c6924495892a172254bc36307761eb252dc0c70cc9148e29183ba947711e423e89d49447121c1e04a179476288a4c7ca5b131d248e51d8a171245085668a8a5b04290a8e52d82a284c3345452d8260909b28ec50b884c8c6f296c31b461994b618622b4cd150ad1188668a862087cb34541f24167942e059a10bca171476085a297ca17147614ba28cca1714761462122ca17048908fe50b8a3b047d08de50b823681db285c07644939476124a125ca3b142e092a302ca3b0c09002e51d800b181a30821b1ca5b06c50eee52d83ba952b345468f4a939476302a548ca3b18112a3e68a8d20951b2284285859a9517272c23c848f08e92a261bd8720950f0f241e6847489d31ea42ea42a189d20a8418349dd8a0627743c14a85939611d450d846e9507166c0e7834495030de41a24a01868e28041a74a7f84c60c2a53ac6a30add1cc637c873094d704942dc4a65817e20124d9c1cf0b8500c636785ef090e26ca015c0310055210e1bb87fd0689041e09586ca810b090408380848d9327242ec8843075e051c3644a638ad60d12530c3770689210e09c814d075d1d061e2874100d70f0403583c480d3271c4e5847908ea01a41e4453f94b614fc42148e18952238252fc541045124364868cea94b7296c4e48e191312386a52dce190956386a52bcc310a51293e4068813053229362a78a45947e290e2cf8a470b4529060e7837906891d7e0a6875e86171afc1b0859b018a0c2a51fc6cb06161b3a51ec9c50f22283251dcbff0d46300251ac43d0d1928ce4e5847f08dd27b64e584a108e3272c238846c8c9735644f646438c86192c0b04a318aca108a516c8e31b8528ae15382f68d8705943614a298a8e1482513c513100928963cf880493eb0c644fa831a9447285c2b389bf03aa246c4914a2187321a4a50fc09101e128761ce856a9433229c1a749ff93fe285e59481cf165526ee60c8c2b137528464b98cf6941b2714450855509cd282e23f839907a2286c23a4a0986b6281e055834a811b0694046831088e328dc2384a038d4a1a9c0d649ff96a603b23e6c7cd0fa2166a4f7c08713dd211e1958893108d00e628a80f8806f00e401b87ea911b12a444649fd864a021c2f949f993861d4c2b749f7825623da4f9c9c30d5215ba4f8c2291882315a4f7c32f0be527b61ec8dac93d721441ec498d854e202c18b8087035d24a629d8928894b04941e04239938a15544ef411f827a047a114c4a504510856252860b18620854622822318b6187c11c83e512e6189c67b89251a1a18f4690898d0c311486252852093cf129411c4617894a185a4f2c4a50429085e252821693c70ddc04785f3003e0a9a4f0c9c708fe0e4c1e449df938a259c2654847908e06ba4eec6cf0d96166405f830a931f093c1518da91b5901262aa898e805702f4024802a807b0c6c01e831082c71fcc21b816313b7141c4df49d99396259c412858693a70afc229843093a3357432785311a75273e29c8c44939b0a641f685050e59270621c82ef078124de2888936937b176433d866a8f3b1e7452987968d2f2fa434b8bea903333fc40c8d009377310c6078526935718044d586c6937336e41e98dba936f372c6e688fd133926d62f58a490b2926ce09583c08e2b029c05687149363153435686ca935f144433a866680af015c1e449ad8ec21b2a411c823139126ae21e89be91c3272409f88e09353156c27b44cd99fe133468049a78bc216da4d2c08f06ee0c424d1c5af0a0616624d0c5a70b5a103a252cc650ec2318a104c4a50412267c5ee420984122fda4cfcbe917d6285c5e9499d9b9622fc6e646d98b061b620c1c0e701ca060a4cdc6a912ce155409587530d95266636389c2932f1da44e141bf819206c20ddc1bf037627522a5c54b0a1926461bb801e931f259c3ae86ab12ad18ce31786330d9526366998dd31a8e370c6ae895311c5262e5e08255137e2fcc5fa81c117a60892494c145036118ee4c4849d0b8d18e64bf86a10e061cc437846159ab2356c2988d3b0be9182e30a860b186e30e46178a1d184503be2ce80ef0b3517e649489c687f317e41fc425d84ba0fe2123c25d0c7108a611482468417082c5fb44a584122fe21fcc4a50c75093e2528db2849b09341fc824f19d125e61268ce492e70934671425b9ae2096a47fc327138a118c342868109e5) (ReplayFast.packedGroup 6 0x2d0c5678b5d081900ce4e389bf086e0e6425f8449046602ac530841d0886281c1aa8ab3046200cc1bb8a091a4a112c27a8ceb106a335c29c8bc1040608246078c1b184630bc6228bd317ba07645838c1711e2279c4b98cf71a1a2a4c005860b0446187c1f289c3093a0e1c6b28da91a76351c31a89251aba254c471863f16a603b411284930a4e297c66f8cf3160634bc6a18d5907b236b41518dc51c0e374c1cf8375047a09441dd825f1b9e36fc6dd83e1117100ce4df8aaf03ae00ca543c48712ce2a1a5b8c37b13d12c865908b6496df144c36c4b6d85221ea44d248d186ee23425b5c7230e7d2b3e2a98ace96b71e0c4508b5a96d31f2c1bb84dc96bb0a645ae4af585862bd432a4a35856a28d25b3c97919ed01be0f4806e96c314444024b5f8aaa1d4c0a24b438bae1be45a1473f85321cfc5aec5110f051d9e36b876694a7294c3794b5b8a221032335c5e30eee19ac33e81b096b312ac31d82910dd2024418c48d1894223425abc69b0e6217ba5aac5550ea623da4fbc51d1589039e07385550ea627dc0c24ad38dae2b4c0d64719828a1c7438c821a95a7144c3b4820e814b02945694b518d361cc436a4b4f8bc60582274c9c912fa13a25a6c23d04a12d2e3ab86ca969317642f34b4793861a6c3b484c0968b2d4c0764b438de6294c38d4b4191e2017a33ec67b0cfa275a59ec8a109fa233a59dc75309812ce65a980ec966f03b41124b3599ee2cce6868a9296530d5c5004b25811206ca584c50314892be624e846c95df303c29c8aee95a7022c07c41038206271a559cb29138d2a766a48d5c95370ddc528c08f124d07665f481d917d5021604283f68b7f29442df4a8f93360f0250bc581156512062408be88a4b285c2924a7f97d22aac5f546bd86e60d1230bc9c50d7a29fa126c617049927964f2824c8447185c111436393ca088a124c363049108f61b1823c8c432a3c3104a99951e34d2549ca8f1a65082e1058a928413082454949e798ba279a548cbf5152112ae255898913910c2e35e830a8bf328142fc4a81839e2a02505cad3138907ae0f58a9a91c32c944e248579612270a40ec8e11391206e50589ca8e2b02cc38a42bd886e271a0b1c43502c5025604a82bc8e67027404f873285b70b6c4e44741953221421dfc3bf138d138e44584e313a9102e40e881b0e9d040e080810311161d0451d840b14091ac6445885685f71ac42af876905f526f63b289bc952b2a746e649e99142233c27e8a02856f0224078402b856e00aa0aac55f0e5100ae0aa802a93072be46e548f9989a017a2bdc9870ed227a22a0c9830af5131e6208a5e891b372c6e688f91b9a103c4d088f3098d08a62468d0d151e34cc6a38d5d12a609744c783d91ab2350c6978a951a1233cc66f82290a8230dc37f8c388d3b178434e86ec8297052c2f347378c7a1cda598c4930a392a5e1cf825f152d27a62f186ea84d708c4121826a877326fc1da83b90317062c4f481889317262c5484b2f84e2249a596c769120d18de471863696530fdc5944ac58a723102355c2630d560514562434d86ae0d32595cb5301d914ae1b1852a965328ec5024b2796ca04345b14a05938e0f2450283c2887f023c56d8515087d2c962a988990b7912ee243847f0995084630f83e5184630bc29c8c451b52271c6dc89c91a76305c4788c5d13ce25cc67b8d0d151e34cc6a38635124a2ba462b8dcb1b9a08a447e841319be232c6798d5d1a12254c108443f8622225414881c505322012119c43f08fa0d7c11984ba8e83271c08081030e8209c2591c791101a1faa590cb630223043c088454b8a9606b258fc96713952c7627a8ae88a8f032405f86648a43151c29044fb9b9637342078413082213ea345c37711a1016e4e589ed0d1607a402d4b1b811e094c46d4211931e2a5410883d8963310441e44a0786ee281a582c24f1b8528de0e783770525285e2908aeb0a8f2bc42a343bf878a28dc1df4819967e2f045828493000a285a246ccff1a022064246459f8b3e166a3a0c1290e812c5e47e88be962b33cc5814b1386ee2bf2194cd4f1aa20ca419689d4927b33ac27a893c962306a45e94b0f879e0f341fe803c961b15ac5304b0b98b6279a584c69b0ea6170a423c32f108d2c1e5f98a90960b2cfc5e089bf0926248c3be8516890312045f54b039a122a5201cc3770ed2178c37486db0156222c0488038960308942494aff9a5e350a0ebcd4f1aa22abc196832903ad2bf60458310954f22845534afb98ae08a466f4af995ca373257bc3770ad60a4a57ac56b11cd2bce2498c1895e3124c29347ad9a9e35443da88468a571eb412f83bb8a560eea423c899108d2bbe2938a2895db342454a8d2e8f671ddc3d94aeb97d22fac0ea81c315552ba669d8c2f139e316c4f389731856310430e8cf718ae34341148a8f19be188449eccf304c114fe00285168637238c703853e80bf315c114403d863600f402f453f9b86374c1cf853e822304444ea47b38f6624f2573c0b7011603c239bc7370c312b962088413035d2a9e14c8aa695c7140c3f34a73850a1cfc0d8829914e61e442e447d58ed21f52570c0ab10692a666988d430c2a2a646ac4adf810e249a54dc6cf0d9a1d8454d44e3848603d2150c4e305412b762e885ee95b7023c46d4ad992de25b44eb4ad788ae06b208dc6fb0235)))) (q (q (ReplayFast.packedGroup 6 0x105c437886d088e212a20ec15d083a076e0ed8b0c8a4b0d541b8834a879b00cc13089c30ed22544415882912961b5c48342618066270c4e58261105620a436b87690ea622fa130c44b19d6271c1c38da91bb6313427a8cd70066272c4128d3b1aca270c3598e050ed22f041018bd317ba308c104800b06ee0f346dd8b5301da08945488c1d185e182c4e783631616187c4b98cf71a1a18841308cf319be017c4788c0f182d124e1aa83f6882f21a4437886b10da105c40443df87be356405980a708c5105e15889010ee90ee624985248593224c51e425188c63562057cc1711e100ce4df80af04a227244c385e30066113c4e589c30ed21acc16482fb0a36038c4e38437082e266c1dc44179392183c36b829b082d0ee64e485e3130e1ddc3ce816103620bbc3d083c484a300cc05789cb130228e44df89c7086e259c4e186b30b0e1da42258921142e266c1e283ff077202bc490844b138600cc4e586b312ce26042c380ab142e2d7c2aa875306ee23dc42a8123109609421dcc8a116be1c8c2aa875311ee048c4258a73014e0ee2342c2850d0a08d24dcc37710a9228e35985868eeb2d0c5b545c586b613361bb80ab069508a61bd89f8815f00cc4e18229015e113c4e485e3139625fc359851b137e271c21b88a1133613320b0c5c502c21c5c0d844cd9392272c359897f12ce15543a9858711ee0bbc45d88bd078a0dec185879f157502be4df89c7086e1dd40578cd7137e00cc11489c3138e10dc6268bc11aca272c35989c912fe146c3b485e30592038c6ed8e0504062f4c5ee8c230412002c60789670a721f1460d85870c2613341778363097a33ac1bb8b45044a2a44055821110aa3492057c835056a02bc0588a308eeb10741bb84dc8ad30b0c1cd84228a4b308c57742298452270a1efcd590c2a0cac2928568879b0f8419b83df0ee908a622588a3147226fc4e384370066272c4cd83c1078a0f3c1e689dd1a4a26e41c38da91bb6381469d84f5045226fc21b8a39056a09cc2118b130d8508a666b8c4d1aca33ac5e0820317a62f744ff82251522308c1048c1d185e273c005860b1616093430f83e512e633dc1308cf319be017c11489ba93bb0b8418a48bf946e0cc2451c9dd18462f041018209001614e430980331396259c4df8a391c0a2f4c5ee8c4d167222fc1128cd715220d8c60e8ddb140e228c1bb8d65138e0e1c21b8da90a72112c27a8ceb1472308c26e8a1f0caa022c2f988e114462ba452f8dba94ff14540524a5f87c20f7c5894a2398321554249826314fd287e4e383871b5214e46118125078a26e45748c0f182d27a6450823893bb0d6c50348e58e820f6245fc2b509aa076c384883490870ad44d5424993261d542bb422f849208ba364c4a108ed0ee63a9869b1252204c4ee432f938626fc19783b90066271c1cc84370d1a12ea294c1a9143e15ea25dc3770caa06a40d58ae68773271c1cc84370d3615543a98031114206dc09283c1144611fc25d826311ee1e3c1bd830a865f00cc4df89c7073210dc081868c850f0244493410381560ddc4e389bf046611442228157086e0e6408189270116195409283c1078a0ee40cb8195016908f631e8d2f0c323524472412f8d461aa423640778d0e1992033c29916c100e62aa8753006100ce4e189bf138e0e6421b80390ea615544508033089e019c03b8a09117e1c54265878f025e28bc54089e8825f155445084cb0f1e1d4c4e487a9047a1b240a2812f16e108f63a9855511420a1c11e85110a061f2c2308383150501de3a989c9092215ec3b4869b0bc6261c2ae8abd0f421a640d84067937e271c1cc8437007200cc6ed844f00ce28bc25e86bd09d605742b54067937e271c1cc843700ce28241974067937e271c1cc84370ea6155434d80311782080c1048c0f18362f4c5ee89ff044a2a4460b8c310a5227246b2800b0c1636a461188f10ed21be437d82b113ce09340338a230252232c42187cb00ee08a429348438d8e210a4f4c8cf13d22c2245fc9c7086e0e64565847f151d1a6628185470b310cbe25087530aaa1a6c55e8031114227244e386cb028a04ac5b688d1078211fc25d85bd0d32185c3c7832f06f622fc2ef8123075d08a65a9881880ef34ec27a8ceb0c3e303c60b8c310a52279c29c8a5f12f233dc68686210c4e259c70388a11b72272415a8cd7045231346928ae91092256420740678df61be43b487530aaa22844e388f702560f0423f84bb04c6185c3c781b10b021b5c3bb4039807228bc3ed4039938e26fc119803313920e6421b844f0d362a1c2438967144628145428a8b08ea0494033807709562da43b485e30072146c37486c706ee0ac404880ab0206195407c81b50a2a039a543c9c7137e10dc0558a0714c210740724a09890e259c54240e795521b5a072c0e501cd22e617583c089231da434d8b4284a32b3c14c87830a2206c41428a3c847b2b3c14c8b5a84631f2c2114033937e271c21b8399097e00cc4e183770aaa22844e38399150e1274225844f0d361d4c0a28031157a1b2c1e7812b078211fc13186990c2e0a640d881cf00061444530803d0f961e0a019cddb138e26fc119844908860e6401980ab011e0ddc5038a6106aa1c14559849104821ac2019c9c7073226fc21b8a870896113c0558377140e298450488a30f96270c34d87690066) (q (ReplayFast.packedGroup 6 0x1c343af81b088171b3c20589288077010401d8316935b305c61889ce803b007400b8087054e0c5a4d3c1cf06892076573816e849727fc1068bdd160e30641258ac4874f272414683a710392676146888c93131b5c596435d81560d74475496382ae10dc2b4495d937e180410c450d8d4e14324abc55700ea16f2325c8cb0c95253e06e80eb0b7924f61bb86550682022c493492191d62804161856a923b204c4ac40fd81fa2b7a0e3ca951b95062e095870c830b062c4df40d9832e071a06ac0d501b20612480c2ef0732161a479cd3b127912d645084b490bb0e44226842889ef037c27b43cd99ae0f322adc55b0a1907560ea89bf0acd1c2604880f0868f1c241ad834684872044489880482170cd442e40f589a20fdc0218243021603d2478c2bf148123ae1bb834a91cb1b0c21e842c8b1f2284283859882b32284283858f0f1e05622c7c5810eb21aec1bd81230b1d05660ac87e480af015c1e048df8536269a462c5d116a122fe1f286268eb70964186427d8eb609f2459c7bf0cdd227e3df84da8b6719d42d947db857e1f6c54087108fb70afc3ed486d92ce10322cac5d10b2a05242f7486b8ba22d5a434c5e112d119364e586a912ce12ea2c5c9c9027e237a13ec89f04f90d9e32684da8503272c354895c84fb264c4b1858a80cb2284173806504fa0a041b347bb939236ec1c387ba90bb072c4eb47a18d4a255a3bac7f3085516fe20682850b7d05be0b787748097012c12987a0907b1d8c2bb43699bb60e7a140c28106d120ee475805e90670a6c45947a186fe2b6a15bc16f02d206942b582b68f3b0de4531477582d20692297cc0f182e27da25ec8bb10b912ee2b98a7d0ae1111e62089e6875f175452e83ae86df25cc59a426b837609aa19bc9ef0371096e2c18b3c842327fc12d41eb81221a42081c35506de0d2a019c9bf006610dc4e340e591ca263a019c9c71bb600cc0728a130732108c5108cd7089e270c019844d01ca0cbc2298399142608c42aa869b0ea600c415889c902061ea44348808820703941cc8103006611342298d650a72308c5e082030412303c60d8c2f188a002c30989bf038227fc12a8b07182e23c44f3824d09ea381c67584bb024a0f0423f8d2504223132081c9bf020610dc4e34103938e00cc50980e50732108c197882914f2253c4a2844f13861a6c22681eb01ca040c01941eb8976266c3a98555114206dc1df86cf11ee0dec276830a838f065407a40e5888e113c4e18033089a114c50980e5138e31344e5882910561acc4df84370ed21b5c12489cb13921acc4b3897f104a27fc29c8c231782080c1048c0f183630bc622800b0c26335c1118ceb09ea35947028ddb137e070412a8b07182e1da442982b10df60cdc048871b105620a436b85e31b7236a41088ae903d634946e58dcd081e26742b685c7107620f44798511064a2654148874f0cde0c6406481c681af305c06b41c78706071a072c033137e272c4e186b3089a27244bf89670b0e284c4e38437097a14bc4e5896701ca281a25ec9cb089e270c3598447006611344e4845312fe259c2c389bf1b72284c4e38437097a36a46b28ddb1c0a07ac626452f917a22ec1bd8a17167a0a6a25ecb5301d907ae17782310a72308c5e082030412303c60d8c2f188a002c3098cd7044626fc0e08255160e305c06b8dcb1b9a104447e84bd0386154c37d81b903d512f629c8c231782080c1048c0f183630bc622800b0c26335c1118255160e305c06b8dcd081e23140334447937e00cc509843d146a271c2b4839d15ed105e6868620877314e451443ad8a5e14e4514425b84aa2c1a0c6c18d0eae26b206bcceb1846335c58e403380661a6c4e140338066270c1d6876906ee12f41494033875a270c3b4803304b6035c3a984c084b7270c3b483ad04b628bc35e84bc84b70eb412d89c9123a00cc66b8c231782080c104800b137e270c3b489c7088e14e43098c0f183630bc62282231c0e36a46ed8d6517a62f74675841709ea187c69d8b5301da08945488c1711e2279c4b98cf71a1a18841dc8c4c897b073c59d44479392083c1a8851305350eb64e180330c1e183442d89cb088e210c1d583ad15ed111e4e1860f0066183442d89cb1c0e099c3088ddb1aca1da412d89c9123a178c5e0820317a62f746118209001626fc66b8c4d138e10dc1cc84bd181e33ac29c8c1b09ea184c1b184471846080c104800b0a72184c1b184f5183633ac4e389cb1c0e376c4e485e317ba056c0a9863b082a34941088a91044a2d4c07644478dae034c3748989082a34941088a911656089220ec3990e250ee666b8afb0771058637481610de10f7e2b0845910650ee627a8d0d19d633cc5818a991a8e18d4327824719ae36e44e48953127a263c6e58dcd07b223ec208874115d60ee41e6cceb09ea2b521a8c9c912fe178c19b88530eee0586071816085471bec58b425b9472096c4df843d083a0ad42114261856a0d4212dc44b079a098451c825b0d461274236425b8066270c3b4892104b6209c20b425b89ea33ac66b8c4d0a72308c5e082030412303c60d8c2f188a2c2c4b98cf71a1a2f4c5ee8b39044a2a4460b88f100be337c6798b031532002c30983630c3e18841e68e07137e34ec6a386350c9e271c6d48821048e34946978d4307be096c4718d6507b236b46ed82a2882f) (ReplayFast.packedGroup 6 0x259c04786b312fe174c1cc847700da2e0404d81b7117a17844b4865515ea26fc2ab843711020a240ab8788851312c448c87690dae025c1eb8289041e04ac28a80f901a201941e244b1897a1b5c48c84b0970312f41bd4ad392322b4a258c4b104b6144c0688b810cc522061bb89c516260c7441288810b792e061098b5a8c331b0c30c4b7f86b6281a5bec4bd035910264e281c5003206c4423840891cb26fc19788e496f7015c0d74b798d1a10ac363844f0eed2dde4e5882513020f9a5bac37310a920ce04f831f10652dce0e7833096e326fc3df86010ea208640d88505055a2dbe26d812b0fe60f02580cd3b10a122ce05380a10ed2178c4594a23886e055c21449df8fe610d43f640b586da1da405a40758aae01d44ef487f9a4e27142fb8a228fff2c043ff457f8aa61bec43f857e95d306d432a4191889a2ba20c7c191031e03c2426c61108510ef64e580491099038e48c850910a625fc2f1877701c61e5c1de88ec8c0706b42e7860296d70e9423b4b69938a209439d4b61914224725aec3c90d6f121c23f83e6853f0a6414f89190a221ada52cc157124510b615a842c9003159438943958536272a170c2c307290b7617082dd0781168640085a0935f26bc52c893696b70ddc07b42ab8bba0aaa5a7cd4f111e35425a4c9cb104a0a025a2c82508dd2d0e4e2832f04f6132a59ec37706892cee4e289670b75275618c8315012212ac374498b97a6159c59c4819935a2c2a089c26302261efa165c51505960bc2116c67904591c3e221844913a912fe4e38391097d1ae635c852688cf0bbc255846707cd1876353870e8c37186c30e890d19ed089624e898c80bf303c4d6400d96a603b44c5805f178200345e98225103202ac09c8a60801b26fc006815716a603b44c58139084610dc4e343f383e207d407843ab8956146a138c9ff044904e616182c5015d0046138813905120fca006c05307560044006865516190eae4ff898b075602ba47cc65509b902be47c8679015d2ce65ee8b068a5f2c2c626405f8a5e017c6264b35889e1134300866689270d7c2494b2d8d8614da358c2410d6109a64e5867904d12c566178c448d1333ac27a8b148d072fa45f586830d12275a459c60111652a9634b8aa48b4b15542d24b2b864e271258ec2d313890f561ea89ca96331d2c4eb4b0984d2272a2bac57513952bbe3a98aee9603030c4044afb83621cc42ae86f495f322ec3d2873295df153c5214ae5889e10a2509c47f052914fe48d868f0a7e0752203c47f094211da11dc9bf0c0e284a09cc23b0806101c4454131826204e226cc1ad109629ea210ca0f09b21082113c27b0256089c4e34129938e11fc5728aef060604a40d74aef938e09dc58c413982721b42575cb4f1391180e3018abe95d30e4421448878952221a14ac49d05290f5624e83d495bf1bc407186e8827704ec16d4ad591fa2d2243bc55d10fe21da552c68f154a07521d7c3af139102be60780ae893317743b48731120907be24c800303dd0d361bb834c959f259c2aa86ce958b1fcc2278428894712ac24e84a30dd52aee16189a687f7271c13b83fb15792ab639182989017127440541b38116264203fc07300fe06ca05ac2b10de1010e02180b49553121c49d8474952b1f2c22e4a8f839e0ddc1a24a6b886e2172534c44508a227523f8c441095d0dc61b8835306951e264918429089e171a35ec2bf0d7918660d2856514d5134e4e3827509a513e64e483910fe1078627c850f03c1168e42587888af334bc6a48635124a18f42d186188aeb25f42ba8a690af12a1e1ec8a23864e356222bc60908ad28564e38393138e06bc2688a22939f26840e3495b8ed211ca2f8c5f101de06fa491c44d074a10a2484c9c7086e106a46fc2910f5227d244fc1cf06ee0d2a426c9cb10b6256a35cc9ff0d7120564268923137d1f4628387590b491f3e1cc89c68417082c5f4820904062f045df8a1517d50b3e40a82ce8873271c21c89088a5306ac29446c18f9e1e443e8889e8c2f1b0430b4097812e273a2dfc5bf1389092e04b88de847f08fc12549899312270a2cac595137d033606689be82b305644df40678146019a419c09d106508a611489c294fb1f2c1a24a7b8c1e2dba0aac82702a9294e56789c493d32be44e542498492270a48bc9e91389150648b85408ae3272c2be8a7b0ae1101620289c287cf0f9c4e5427f8c1a09fa482ca530de11c26109870884fb241413e44bd905212f250bc827142d0df6453837c83df07bc6a745758aea272a00dc2b51651005e00d801703a929e61e783028c6f271c6d486368ab7094c2ad44b7939212a425b4537923214dc4e4455b811e26422a1c5430ab5283e2108a0f085513be25584ee94cf0e6c3494a6382de117235ccaad0d71297e3df821a897712ec4e54a5d84f60daa51cc9c30d5208a2518c35906a60fda517c38301560d2a511c277140907be6a887b503dd287e0ab89be942726fc2e7884e8a77153c29d4405880a299c20048a3939625fc451437f86fe03ca4fbc74f0d361a422d1cdd31b86238c4a983271ab90bd62f885a30b3a155c45382f493cf18444e146b997a626fc5df8567160109fe35c827e8c47270c35486228497092c02f49dd9ab60f62100c13f04a60802010c021035d047e361811e894b271c21b84a5138d273e2ef87669377))) (q (q (ReplayFast.packedGroup 6 0x1de40764575863e15d21d9c335076615f240cc5490b02166a06bcc0f0a72035a342c87d0cfa1a122a8c5510f7d20560b780b706891b7e1388af089c71da437442f986aa138a01fc2f90dbe00fc0d748099856111a356caf3107518de35689c481db03b45838a91133e2cda302c60717ba2a444c58bc1166d08464df8bbf0ace08420dfc6050c6d05260a481be82cf181c0b347ef9a1e2a4a3e4cd0f1531188668786208f67343454c479792f233e230dc9730c35082e1058c1a8f13082c60e400b8416002a104c20918351d261048c1c8e870824005451d902a1472293c8150a4d1c9640a8c1884ab27fc12a420d93fe0832076c0ed04a91c7e3f9844f08551c5e3d989c88e2727d44ea46c18d8226fa30bc6bf0c2d05061778140845b08b44e5460395a2180a352c4a116d9168e04f85a289331a9424c4097813e025a2ffc6010eca1d343a445cb917a172a0bcc38102f10dae21a836a855717fc15546eb95aa272235ac8b11391128e25084a284971ad412540678142019a364c827135115fe2ae857e8597113c165469f8f9229ea0aac69f02a91a3e1bb8b1a8c7720bc39046378c1620644f2460781da08322fccc230a722c520ebc69b0136181c2e7824a83a71f6c50f41d183ae07440e983288bd725444a5882b105226222eac44f089a198a28cc555118513a631989cc88671fbc21943b98a320ee2220cda90c5224943a18636857726d44df41bf8b1e11040df414187220aec0a084e88b97177c45845a7940a276c2fc452d860e275c4888808864302ec54f43158e0a1f0a186cb170b950bde30086110e2626fa151c15d11f109664df87510ba217bc0a485ea83331d8c4fb417984b2126c186414d92362c9c2968516822f229c1a540e380ae28aa039c97f039e06644e285810b06298414d8377113e038c03981b70bc219544b489bf02ae271c1cc847f086e045c17282d3062a1ea43c44117878204ac13f4073839e298416282c30332271403984a10cf213244e340738dd60dec0718199138a227c45381cf14c21f2c51b85810b060a6c52a86b312fe271c1cc847f0642045c2f285db029a0bdc2ab807302ae05a420c89bf127a0f04283812b0c7501ce1908199138a271c23f81cf12fe1acc375858314aa28dc5308581053623c444f80e306f6045c2f285db029a0bdc2ab8399114e1f2c039831f0f360a8c44f88a70f9628dc2c0858305362954359897f0fe610dc4df8507064616643f3817910260a643f8855d0b4e1a443b5872b066a257a151c3c115ca04ac3474073833227144e3847f039e25fc35986eb0b06295451b8a610b020a6c478889f01c6045c2f285db029a0bdc2ab87a5114e1f2c36481510f1601cc3f98437137e141c19185990fce05e440982990fe2037c2d386910ed61cac19a895e80e7155c4e3847f07321f2c1bb83c107922b9409587170aae022c03985f30da60a8c2ea47178caa12944df86d30a0e0ac43988a650b311b264e3847f07321e943e585e912760dac1e0812b11ed1a3e36982b10e622a843c1414d938e229c3e5837704f62be4172883312761b2418a814d06d71fcc21b89db06d50c56045868f11cd05364e3839915ca1f2c48e82c5058619540a689c7073211a402383150a760c0c0d883d709d9053630c89bf0a760a643b84117833227144e3847f07321bac3d280e3113e229c0e78a610f960ddc51b85810b060a6c52a86b312fe053413d8af905ca20cc49d86c90e2e2b9456281170b1a0daa38bc5c711da0a542f983ff011614ec3af86550532011c4ef8302829b27144e3847f07321e9444f88a7039e29843e58a3714aa0bdc2ab811707820534095815702d226fc49e85070a6a18ea364c2c306ee05a40b78af501161a3e23483168c771b4c2cc85b10fe1045e52a87f3086e26fc28387e70b32204c08b86f10dda1c9406f890e86430dec3d285810b060a6c19085e30c762462190c199138a227c16983250642271c23f839911e20dec3d280e3114e073c53087cb146e16042c1829b0d6625fc347831f0f36178c36482c302de106402b81af000606cc10986388d9305343f98437137e141c19187e71026203c31c876b0ec61cac19a80268d1f0b4c45385e306ee0a6c35988c10f4a1f2c18889c70ed2246438d8adf0b8e019c1eb81b102c627820a6c9c715ca1a3a071c199138a227c45381cf14c21f2c1bb88f1146e16042c1829b0d6625fc46087690bc62464071837b0f4a171c31d88ed074a05342f185810b060a6c0cc89c5123225fc0e78a6101c60dec3d285c7074a18ec16282c30cf2196c4e3414d8a122b7c0a6871700ce21cc25783170622141c16a82d3137e0f5c50240e385361acc04f81b70caa180c4e389bf073211fc21b80e303d21b22375c199138a073c34b443394d210cc214414d9232146c56f829f0f2e053436b87a511d91a5e1bb88548d1f23b42e383ff07911856001863881c7246435985e30ed22b7c4e3809f012e183409580e30f660ffc1e344b188a20c32256c5b10b561dca0ccc5810b06066222cc5f70c290a2634786970ee506664bf8289039e1af453087cb056a06644a584bd0d6626220ccc4bd035a178414d886912ce1acc4668993132a1cac38f8703103e1bac14f88730ac2158c22c8427115e12b4553819908710a264e381cf14c20ad425e84a116da0ddc1a587050586) (ReplayFast.packedGroup 6 0x30e06189588b4b030c571458d8d52272a2bcc2530f5d15b659b86ac8ab31bec2ac869080c72714412806283972d9c0e5448399be120a29fcaf30a7e1c922b1c317125115865798b30891b24542468aee890b269c2e04109893a0e4c23a4087810e042407944838f2e22c223dc39908e602ea088c2e102dd00fe4e28023054e00fc3fd8483090a044452144738e0a101a21cc82b0c99109e14d856c87df27146938578817f23d40d840bb87321f8a012c0bf017600921f5c5ab15dd0f2e4e5849d074a11d21abc7570da50cd670380731c090c7645588a913ed0c5e3b5876315b10b3634d86ff0bdd0b06036834e84732f4c3028245102d08ae1cc89c683ff20bc4e141e5934224542d781c683972ccc16687ee83170ddc56d40dd8a6234ec6a140b587de22dc07c4083918203c2007c013001e0574400406390da2712027c2a7063900f64e4844d09f100963a985a4803711fc542401183f607fc0784009839e11ca003c011139100060418227139212741d28001052a1a8c1ab847b13860ddc0038941128a250c4978981115a26fc21b8009086e27241d283fd07961ccc1488afd0fb20792004c00900360a444698afd11c21954361898d008e00943b0853a803710dc39983c10ea6062a004c6a313920e944a088ad137e24bc4a1894513861da43e3800913020ddc4e4849d074a0a443cc870115fa024432a822b009e06c401e81e4801317a439980b507821be409587530da1001e1bb8357044e272424e83a508f6270c3b482950d461f1c04e871b07d6001c31180631292252c2d185e9138a0b0448480b4800f089c1ab89c9093a0a541bb83a513861da435189bf086e002400386fb0e461bbc0488311079e213448389350ea6207a003c227139200241fe89bf093a0a541ab847b06ee0fac35183a513861da438d87c7016a001c0e789f91292252c2f44007844e006c3e3835708f6272424e829506ee0fac003837d123a006c11389c9052a1a8c23d8357093a270c3b4871b05321f1c1bb83eb000e0df43f680091b520ffc27a8ceb19ae3134611823917a6303c1058539162a2c2c508800d19be33cc58187b30016184c1b1861f082e0e1c6dd81b10b92218469d8d470c6a193c123863d138627241c38dbb1aca0d2c6ed895311c6370c6e9839f06ea2d341dd825f0f7636b41ec8b010bd61e344cd891705ce270201ec003007902d613d878f0f1612944e281b10caa000c0148a2a801326fc21b8001044e006c3e3835708f6272424e829506ee0fac00386a3074a270c3b4871b013a02d4004829901ba113c4898b2d05b6213401a85e504920df427188730ac2158c21389bf140a10e40e540dd8036089c4e482950d4611ec1ab849d00020e944e187690e361f1c1bb83eb086e02d40048299000e019c0d880dd100a194c271809110e60c5c50283c7008e15ac4cd8b1d069503763c587c7044e27241d280b50002270c1e3812b008e15ac1be87eb0ea603745a341cb84f61fb206ec58d11ed02d649c893b0e662812004c753103d001e4e482950d4612741d289c30ed21c6c1bb836d016a204440782b10532179437780dd0e46024406f831100c626fc21b80070d46018c4df84370dde03ac4e18769074a0ffc1e7884d0492241c49a8995103e072c58c400785b6113c36e80090c8a001c19a86cd02560f1a031c9c30ed2188c49a806287d71a8c4e483a505221e8c3cc8afd06221954048804f0dde0fac0f2873100062c3a3a2c5ab0a9e166223dc22713920e944e1837708f626fc21b86c713861d4c4d38b4688f7270c30089c30ed21d445b98a6083db10dc0f64357844e272414a83a5062a079c0008b0c8473089c00d80831392000411c89c9089a0e9451189bf138618043b482950d461f1c4198751013224d44a0881f16e60a64160877106ee045a160c27b0f162dc213cc377165d08e61d283150f8607a453141ed82ca109204cc099137d027e30087d481331d444ae40838132027404f848708fe11ec31b40398fe6217200dc01b04f209ec4e285eb06ad006e01c801b138900e600d89c3056a089c4e483a512aa279c2f580010472089c4e483a503da17ac00980010ad61acc3a98519086a00e437c855512ce0ad455a82630fd2000c55e84d101061d1451b830a847323943ac8769146e0cc20f6c2b50bd600040f68035156a1e3c11c41ed938617ac472875908ca1a8c16081ec921b1aa428c4357938a259c15a855506ae28022edc5db11fa23b21abc8a706ae132a1e1c76b10ad089e48c87c70f4a019c4e1890d117625fc2f186b311da0f0c4e18601137e01cc1d289f9097a27143e388bb0f4a24d44a5871d0f3617a44dd89c7086e089a1e1c97f117624643d285e311da270c3b486b3097a271403983a50802252c39989c708fe0ffc4f083c3140a1fcc095884e921b246445d87a5068725fc1a1487f93861aa4385445988b221fa473c52715e2246c24046e99232289a012c9bf086e00922b0cadf0ac21ba23a0cd3b0e81188620b88af0c410eae542846f08ea1a8c1d548cd84aa262c5e0460597a61812458cb330fde22be4868cf29103023c00f44fd938a15544b3850309fa1aaa42ac5b10a65205e579882d0e49010e07f80428dd727242f386eb102d095612a8b071522267c138483b8a7227c20c3c187169520ce34d88ac905f01cc4f94779960e)) (q (ReplayFast.packedGroup 6 0x97c6e78dbf1b5a0f644288b0319e6337c60785ee808300ac4e480730d521d4c4ad8023138a26fc0ab847b00560e644e48919086e1d4c1bb89c5139225fc35481ff0ed2178c4a4804080b726541e1404182522722011c9c70056272412d805b0872264c4ca897f1bb6381429c8cd7018636e46b28b3f041a1d0c6268d3b03a633ac27a84bd00c2073c2c0872b0e6a0dec5a9829b049606dc0eb85e106ee04ac2e689bf178236a410e892102ae10dc12a853711820d0c575893d0e9219bc148851700461ab418c872505b201046928983042901864b385550d521d4c3888a8d137e055c21b8b470dae0634415819b1202288a02dc02b0aaa27243a980730e222a3452189c7137e055c01585eb1142259c2aa86a90732288c21b818d16860cbc0ca819704ee06e41bb8086805700ac02d89cb074a0ddc15a89c704e6205406f405b938e272c015837700b6073c53e89a7022e227c1d2849d025e1d4c1e584870a7620844e2855516be2a9c3f98a59124626fc0b4858f0ee616c449e405b80560ddc4e383cb090e272c1d2849d025e1d4c41089c50aaa1c4454688a116aa167c52289bf0256001451e8157086e0cdc0c4402b8d36271c4e58a2100b600ac1bb80610e561cd40e789a70d7a271c3e580c31392272c3a98399123222cc2f1866f0ce21b3437d853b090e0eaa030c05b0ea6256a02dcc4d167e2f041bb8d650a7201840e789a715762d4c35e8ddb00b501864df8157139603946ed8c4d138e0afc6758cd7041a1d0c5e082550e92182c1b184f50c3e26fc0ab8db91392381c6b2875300c210dc2fc8c0f1616305c5088b41082e337c36e8cf31606193c4a9825d08ba1554450859f037a36a406b40e58176271a015c83306ee272c4df80e5052600ac05b84cf146903965e083771aca2cfc626853916a60d5c0e789a715761af46ed805a80c30ddc4e589ed00c21c144d34061939612841bb82530962023c4df815707322a2c21b8acb13da11d44e28705090e0b042aa8a8d14022d2c03081ba80b733ac106874304aa1d243058cd706c613d430f82c51b7227247038d3b138e36a402d8c230bf2303c06b8b0b182e372c6e68a11168223ec47e841719be145c36e8cf30a4e24945818a290c9e0f344a980e486af1d4c2b741bd922a1bec4df84fb122a06f42a780ef0a160d5a327cd3b0c9e1b4c6a346dd9a7618ac3138d47064e349424146d38f6622bc3e446ad89c22d3c35646d196ca16c45b14251914209442cf46cd853228940d846ad8cfa23fa2f4c751014602cc435421799d613d410b439799d62d9c2f44279815609e209dc9c9072e04ea32fc74b107919761bb898c8c6b0e4434945ed938a0a1413645e989ea2cca2d2c44d0722288a2bcc53918462bcc61584c7181e2bc229ac5c10e1203a2294c3d9079a1d02260c74107b111767038b0107b2263a02fc74900be14ba22cca29079908f61f284830c52249411e442d8e961d8c37b85ec866b1534136887b16a109b62a688270b7903e605180b31189037e2268435085900964e38515018603e4012869b074a11340398581039e155432f87531442288c4df88a10a0e195c591849d0af20ddc23a889f0a6a121c06f87a104a32d843c7837a804b03e42aa80c30cbe1d4c22683a51142009424e812f0d2a11744918a9504a21c144e38a2302c626fc29a85e884a3127445083a50aaa09b44e38163125103e606189c501f201cc41089c681f3030c4e280f90186197c4e383a5089a288c4df887e81f320844e340c381f2030c4e340f99396272428a84c1039e1aa42c08583053615e44bf865f0b49038e4e5897d13b1030e26089c916a6181c3a18d65066a073c07188a10cbe145432e8c230a721a6c3098ddb14420e6466b81d319d613d45308377113e1f2c60782090bf2088c30f80c30cba130451089c906ee073c53087cb113e038c34d88a10aaa197c3a985150a0e14d459180df0a21030e4df8bc10382288c0768c4d0066305c585827b05ce2d0450880c31a4a337c241841719e62c0c6978d490c6a27444a9825d131e0f6422c83cd14522bc459b8b110a5203c469d80911a860e8c12840df8aaa06c439886910122037c07c80db0b1d197626081cf0a2a15e232bc7cb0f8e212c34686bb0b9e1fcc21b884e83a7074c4e94645939610e621c84268983197c34d87530982195a192c967104a2162071c3250cbe038c4e586a91392160c2c0829b0a2a073c2bc897f0b4b272432e89190a220582192c65f01c6272c35487530cae130207dc2b51651038e4e28645146e335c0e7869706ee045c54785150af2308c5a986070e8614e4309869b14fa35944e48073066a13d41938d271b72197c3a989c71b5211fc4788399082a0f4467584ab189a303c1b182090c3e17e41f28b0b14222ccc31489251bb6038c19280fb1b9a103c4638ade81f70fbc39b8b0311c633cc4a98cdf1aba04e46a380ed0ef203ec5df8bdd01e22c445114325938a19144e48073138e14540e785790d36197c20a84ab1232058432e40e3938a000c2d2891d06421fcc13d855701c50a1e34d87530a0e21a40d684af0fe21d1414386908253058421d8325000604a2322c65f0d361d4c26086568bdf2cc441d457986ee15e22f4c73103621a442a780df0fa10c9600e832516b117265ee87788b83261c381414b9206136a099c1330295) (ReplayFast.packedGroup 6 0x335c67584f506dd001e00389c500460d6c2664007804600c40438d25189a14e46118b530c0e1d0c3098ae119ae0d8c03087db19d613d430f83e501560ddc6ed8d6512ce015c22689c7072216945df80ed0e9217e45858a111666001c70280e501b205a41a28a0701b624f206cc06100ae11344e3803101b210c43e5802315c206443c08039000e16940558377010e264c4ca89670ea21aa40eb80f110b6081c27f87e50e5a210420540f1897a075c4bf89670ea21aa42c380f10a9a03e42de850711420dec08c87d081e3235c25e897f12ce1d44354829b0d7613fc1c7872d05620a644a786ec81cb271c3a88d3b026a1104465855501f1001e02b8391004600c4055837701fa01843a8844d0d5212740bc8a61140e040c1af80f5000e01cc4ad400786be04d409d800712790366419806180ae26fc0ab8a6b138d015e4e380311392015c0eb8023010e271425e837709ba1f2c030882b10b61aec06c40619392008c0188087138a015c1bb84dd0f96281c0eb84bd01561aa41bd806081bf272425e86a90aaa0dec45087d1020a249c04884c30d760a6c42580d981861b62030c0c301b6115c4938ab90359015e0118031010e27144df8157086e281c021c99b156100c601182610062271404380228063271c01883cb139611f41d284791042015c3ed84870ea2127434d853d0bd20a64226802300c2228426680ab06ee0d545308a7d01fa03d416189cd0ee61dc43f98039000609ec0b4816f157a24f40458845111617cc02e818f06760e1419e82d1059d00c60188261004500c64e38031004603341bb84dc8063008c0188087138900c66268cd70a72308c0188bbf04061d0c309836316a603b43a485f91616186c34d8db91392015c70380230fb6271c67584f51422105c6b28043181e305c5a08cdf1b52376c479404386ee02ac07e8dcb1b9a260c4db84110826010c37d8279042607aa018c0230062021c4e2403182ae015c3a889cb0046271c4508399086e08c4503823306aa2a2c018862f08520b34222845114d2222c13540318bd21a6c3a889cd014202b42a986fb16ae00c43168a5c81af337c34440cd93961c144f6408781561a5a030c3810eb5015e01189c706ee02ac4e589bf02ae0e6421b82330176288c545844508a2222c49380d90116061409286548047008c4e3402b901a1e6440240238046113401586a90ea60e4406f80cd0c6a288c28380f3167e08340118391089a288c5df82550e92037c31a850709ea335c6ed8057026a36ec1c38d650e86313469d832701ae33ac07880871a4e36a4072837713fa08343a182550e92182c1b18b531a76202c11281d5164e08dc03040e59c0a14e407240f1989a2cfc01180df00ae36ec2268391026a035c31a871101e238146938ceb064e08345118bbf04aa1d2427a8cd71bb60e1c6b287431a7614e46d480e481e727142aa896704b612d438888a10c6e195c39a85cf164608840a482ba81e333ac1bb89fd0c6a335c1068743072211345118bbf04aa1d24305836309ea376c1c38b531a76202c11281d5164e08dc6d48060819b037c4194087913e229c1c8844d14460ddc16c85f3011604440c887f304760ae41bd405781be008c0158057019a18d4395873501e216041c886570ea6141c2c1829b039e0ddc35484bd138a27f4547889f022e021c0b48111083224f404587450be60b4c16a82af0006156c3e284ae81e3075c1bd40cd8056015c2c18581053601cc0e780df019a0ad41a683bd1389033606f80570a0e00ac2c18581053601cc01186a912fe075c19c857d06f6212c0a8889f12ca229c3f5832306d6203c0c88171120e197c3b583b2810f0e4432b8507089a288c1bb8753032200e40b1838f019a06c4143874514a1015e01580df010e008c3a985070e22271402b80390c020d9c43f405785c20e441bb86a902d21a54088856b0426022c0d98345069617cc153841905a60b5402b40df804616944df40878b4a008e01189c706ee0ad421a8a6701bd01064238a0c807f129c2584023938e2724015803f03ae01047028023138a0c9c693853919ae36e46b28b3f041a1d0c6268d3b16a6035c67584f51bb603cc2c1858106f60a6c3d28da9010e055c0784087977e09543a4860b01ca0d8c6e58dcd0c3e23ec47e841107ca145c5528627046e021a079c02b007e1aa43a9895a81e3272429b834281cb08546078c1681af114c15f896b0f3a05a4218403f989a335c59f820d0e862f0412a87490c160d8c4df8157038201047028023138a0c9c693802b139225fc06186a91a762d4c1bb8ddb007e160c2c0889f0536229c4e989a719d61f2c27a861f07ca189c043823716ca2d8c59386d10b1216ac3b485e30a6e057c1a18161038a035a06fc345143a1a3206bc2a711bd021e4e283271a4e35945798a57161628445998d471aba254c12e898f07b221445818cf319be303c2f7403f804626fc0ab896306ee272401587530a6e23045a38641007e0bbc1ce83430ad61e941a28ae90dad00fe4df815713a614dc4b18377086e030c4e487530852108c118844508a2066c0d481ab034e0b1457380f301e218640d283eb0682011c01f8189038a142c14c88550d99010602089c680c327141938d271aca2bcc52b8b0b0c360f9431389250c7a28445998d471aba254c4718dc31ba60e7c1ba8b4d0776))))) (q (q (q (ReplayFast.packedGroup 6 0x97c2fa892513ba0092030c26b0f7a0e7c0f5819f045d012e0f589b711d1010e12f8d43124a098431e8953063500966d682cc80470094025802301560ddc1a24023804603a40828061137e271c21b81571396010c5174061938e02ac074838301da001c01189cb12fa041435489d9117a01842d280de80c31d4407680231396001c354897d020a276445e806b0ba20182035c0e9000e28bc1af80ab06fa0ad401189cb020a20944b387cb05860e0c35480ed12fa27645bf8a5305de1ea401289c7053210344e687710a0a1e0413d815502561894035806f04a602ac0b782b7011214543c3892680df01bc5628429033220120aac0231396041435487510a31018612c860900c104165bf89c4820336b4127826b0f7a089414340e9800e03b401189cb12fa1aa401280e913b22d24412896705de26544c981010ea22dfc52987cb0d1e14540f182a115ba0a62080c0231396001c076897d01d21aa44ec82ef0f52009412989c7137e288c165818a81d32dfc4e240bf8c4e2c2c49280310c7a1d1c1128953145a0a4a045ca2d04f1008e4e380ab004a14941bb802314a101a6103895302d22d32012c0ab14c2271c05f81d30116001c0af8069137e0e6451187cb01da001c012844f0f062034409869b0ea61554080892880d31f2c4e3808b000e02fc0af8a2101da074c3d4869b0ea20734034896711b2089c03981550e0e0a6c35d87630ed607842f4853d050a0a643b981b114e2226c24a40698ea2271c0458007017e057c1cc80ab0d360b3c07483830bd201a429e857f090e041423a830f124d05a639c81ea81d3001c05f89c703a60b3c045815f144207343a887cb01da1ea41cc89870d3622842f482d90a7a1c8c43b896d107e1d8c3b582f8817f021c4e2408b811602ac530408b800e03b44e3808b13a61a6c3e580bf137e16943b4813b1232030c3c140bf8f9605a44e3808b13a602ac0768007130e1a6c3a8808701d2259c4ca8993097a075c1688377017e028c2e8870302f20cd4395851515ad02fe15a882512ce294c34d89871202075c25e87cb05320604454886110e606ac0d684ff0e5a240c562874f03261e0c4eb810b0a1e02fa0c0c2b50f961ea445082d881d3021c3a882b50f9605a404580ed000e261c34d818111520bfc0458007030222ac3a882b50f9605a405580ed130e1a6c433837d01d201a429e8723107e25bc4b682fc85ff228443985e900d2028437d853d0e4615fc2df869d0e560c5c27b878f035a13fc1914069856a271c4e982990706272c1cc806f0f9602ac517837d06be27343b887f3158a09ec214878300d206662288515033106064e389cb07321d4415a87cb02d203b4003808b13a61ea44c3869b114217a416c853d0e4621dc41f896f12da060417ec76305f30c1c3b842d9939a1dcc56287fe85a31cd40aa86ba82d3021c4e2408b81562a8c0b480ab0caa022c1bb834b01b6249a167c169140e036c49e42cd9b52271c13587bd073e07ac5a6819f86ea0676323826d070e36e20c6c793073e36b43de41359b5a09aa07ec9c9089a0e4407e89c907220b0c162822c81fb04d421540ed938e2724226839101fa03b20b8cceb09ea187a09ac9c9089a0e444e58455076a2a1207ec135031903b662685c5138e27242d289bf138a1f6c5df820316a603b41c88693000e376c0b8882512ce294c16789c71392001c2e289c50b4a26fc3ed8bbf04062d4c07683910d26376c0b8882512ce294c07e87f3059903f60b480ab138e27241c8868d0caa0ddc04580fd124e03fc01e819d033e2b9a167c039059b001c2aa8a170cae03e455342c78c7a254c1128a2d058308bc13ccdd304f10ae64928953055f18f451682250527374c143cb4d04f30e7c10a4259937e16545248258849f093c31f4277849e3712136c8e30c7d09ae4718dc484c335246af425f9a8e18aa12acd471abd092e3a186128017002c309423d8e86182a119c00b0c150896702851e842b381429142079c0e147a0f5ce070a450796453834a833327ec17c407980f20b1a0c9c1930331075621389ca839721e434241c1948e13f20dec575139506ee1d28314812b1a9c04a405b80b6270a0dcc95b138506ce0ab8a6a835f03b429f40f98ea203e20d5c26d1389042608489ca83530d0c4e4409d813a168a04bc09b012d069e41989c2832b065428e419b8b9627220cbc1cb072d065612a872482e333ac27a8cd70e8614e4611861306c6187c3a48cd70bf22c2c0b8418f8f721dca0c6c08f096e09e20c4cdd3073e36b41ba87bb0a5505e64c3853482e327246b280f51682303c60b416782ce2c1a0b1c3e50c51035e66b80d682bf272c4c08b4882931f2c500413b930e1704556412f8b961362080c7831022203c34d896f062e0402094cc230a72202204ac5810129046645488068223273c2d481e482031e0c40888130f520bc42e0831d0aba1b3207ac4f519d6284420b8dbb138e0e1c6d48e0719be1a2436983ef0a6208f44108d248037006c4e540f392362c9c50a40f192ce2d7a072c50706021f9a06cc2c3167901be2178445085101864b384bd136206b202bc3fb035d00fe4e2835b073211fc2e9847303ce0d3c1a3866104ea0bfc17e402381560ddc0808253140e29843e7803f06be034438282c300de05bc21940078046001c055808f04a62d6c06d84cc8063) (q (ReplayFast.packedGroup 6 0xdcc1a24295938a0d442aa88a10b3d099e4e389ed0086270c4e3816b07a2271412d88a10aaa0e643a9876904ce1444281859f0b321cd4064829513d2272214ac5e3123219ba0b5c3990ea6001c34d816b126a26544a58949128205f420389c5122e07042aa88a104b6146425a878f0b32166c35586d7035a1cac19e416b800e0e6434d875307a227b423883d508de271425589c9090e1554450825b0a7a2d543b4851b066a246414a89c90bc61da42c087350eee1c5c0b587e8852b167c30b8337061d05f634d87530ed205f41cc82bf15020bdc198417d80021a7c0be83990d361d4c5098295138a26fc2aa88a10a322b3c0e086ab086e2d0c30b8599109a0cf41bd417d93920c3c039851b0bc6246428185110dfa1bdc21d85470cca05f43bd85a0815b02840568a4c850b271411a833a819726fc283875d138a245c1a88a530aaa22842c780cb0b5a0c8428086c10b7a05fc19140618aaa0a140304335894611c20bcc5ef0ace2b245e081788087010c4e18335137e0d3c19a89c7137e270c34f829500850d3e4e480730dc90a562838753052a284c24389c50aaa228425a8049110504164df8753138a0d442aa88a104b6259c2c788830192041219ac04313860cd435489c706d61aa424e84c9069e2daa1b5c9c907320dbc25085d3069e11da19ac9c300861d4c1ba836b0086270c3548753066a271c1c9800106fe127c32d89c506a2155445089670a0614442d286cb0b3e12d42cc837b0dae032408e87690cd90dfe4e38001086e0e4c35487530ed22604391832513660a6429b82310f061cfc288838306a20d1432d82c3058a10a41ee8619036a26221bac9c903fd0dbe35487690f890dae02189c306ce270c34f8753008612745b58487138e10dc50989c50aaa22842f5899b0b7a1cec35583bf000613441bb89ee86cf27243a981fe86af157437d86ee86470c8c3c1891f04690d464e288a100c50d3e4e28343890e2d7a021c9c3138e0f444e2825b0686010c3e38a03138a285c4c443439386010c4e3834313da12421a1c043066a0d0c4e487a91232019c4e189c707a2271412d839913da099a17ec2fd04e10d364c385e30ed22bea1a3c9c5050a06c45048a3c8687271c1cc89e884cf271414282c104ce2d1424c848714790b064e2855511421c542488499142e16fc3c784d88087271c10689c3000e07343a4823d066a13d46758cd708e227b424e8c230bf21a6c3b482230c3e0e641e8846f1a4a121c1f28c4d13f2241c58585810c1a2844018884b000e07346078c17185627145aa89c90a7236e45a982c1098e376c6b2804286831b4411f42c191422cfc35c82c116ca2d8c2e884ac808736a469d825f124a34944e28cd719be035c021404b99d6012a19ec11d12550c964f3890680c31e4419240439a7636a44e3864f1a5e254c6a1804300c2372c6e688fd0826192a19dcad90b7508e659f81cd04722bcc19ccb6516c6246c2d58480866f034c0b5433586e60afc4d3899710ad0c762fb8a8686370c9c54e4319864e18a2180c6d706010c3e4e487690bc624640b0418d831a0e1c080cda90202271a0cbc7690d3e065a0acc9bf0eb2141c45087f306d60c3c424815916ed01be6938d2f1aca01ba18bc7cb06890c561cc8a848097035c025430f91421fcc1b5838f09b61e442f84197835a1abc2ee89048113065c04443079a8613d457643018d661da41a842ff841208f2044ccdf0e8e33cc4a98b0315fe02220d4c1a9035909b65b782ba821b0de42b58344808b0114086837e83531e9c0d4414b8712052c4eb418984da28b40c442cf97a60b3a160cbd3137e2f0413882c0811318a43c989250111012e6d489c7138a34940cb8d2f04be350c492826112a6009451687930c8e353c6a887b5040e22640258b4c831b36a44e38db912a628b412e8647044a2d3410a839f0f7a36b44e4818d16561e4a160caf1105a0b0217ec09f17810be634f89c9052604ba16cc4f30d5a244c33342d191561502167c9bf177e159c36f427384e62bda0afcceb16ce0e5c0af8d2501f6035a154c91905522df2166c9190bc60c22044cdad011106364928953145a191c15c82251b9637345a6841311fa0854465818c8597036457b42c7964e0ee2160cb3f15e21df429388e7015a145a15bcaf1105a149a044c277049e0222157c377068903b66d489c7139236ec1c380ec852727243d2828793920a6c13cc9c9123206a20e3c1c7022222742ce426b930224643d485e304b30a6c4764253860e2012117c39d0caa0ddc1a241e38f522464288806708c21f2c2fe41e19392178c48c81e080ef144403b41e185f60b7a080c6290f262494080416d82da1dc2076c0ed1389074e193806e839b0834466419f939626044ec40df9682037a0cccd250061064e6dd89c9138e36a41c382ae830333ac66b8a1101ae0602045c62916062494045418b939212a41fb858a811718f46978225153a022a0c0ccdf0dba193c15c408b845e254c04540df99ae34ec06b8cdf02be1884327825f01bd05e60ca89f082df33ac50884f5082e27244e383871b5236ec07a806996ce337c36e8cf3124a2c0c31e864f00d105a637c8adc82bf13d43d940259b520092030cda900c2271a0aac6e10d9d04162e782ba81db0c9c074c629153a037e12382c681130894160406f8c522a7415c406b9b52) (ReplayFast.packedGroup 6 0x26fc06585070c02001c089417d97a62cfc1388d3b041a07343a4823d1a4a271427a8ceb0086335c626836316a6187c1f2823914ae2c2c018818104be0ae43a38d4f1aa21ed40be889909022c9c11f4159938a15544b388a10ed21a7c35487530a0e1804089414f829e072a089c4b51106177415585cf0436251c0898220824f271c17083770722023c07485f3023f0d141a582d705aa0b4c2528af481db0ddc4e3839104ae023c2f982d505a6169c1fe8a310482278a02cc539138e27241c883871b76010c4e18ddb051613d46758da91aca335c59f820d00b216944848bd3039a1d2411e8c4d06c62d4c30f82c714ae2c2c508841701da0a2c27a8ceb041a272402189cb1386271c02c85a5039a1d2411e8cd7189a0d8c30f839116a60b1c52b8b0b1422105c5e98909070e36ec6ed86a90ea636a4607837705c203a418b81e50696047c60784f519d62cfc10681cd0e9208f466b83630c3e295c5858a11082e2f4c02189cb13861aa43a9809f029a09140b58cdf01ae0ce44b385550a7a13a208fcbc104e205ac66f80d70672259c0cf899b0a7a2d7c55382e705d62702076cc2309222d040a68cdf01ae091436981d31a620f345148c0f056d016602189cb1302270c3b489c713920e441c38dbb1bb60a2c27a8ceb0d521d4c6d48cd7041a26fc5df80990422141c2b380090e9208f402c85f906ae088c14c861f189a2c2c508841706ee0b8408b831706961f9c3b8827b00722f4c1388af31682337c06b833916460bac5b84039807206840d1881c80b308341088749047a010c4e589c30d52271c3a98769137e00243008567177e27241c883871b76376c14584f519d636a466b8c4d168e0d8c30f80ed1616284420b8377151e0dc41a58359023e272412b839104022a6c02c818a823f2f4c1388af3023e09c460785ee823f337c06b833912ce15540ac82ed05ce0bac57a8127078103b610682110e92303c4d640cb938a010c4e5882512ce270c4df80990c02032a074c0b7023e15aa06fc4ad16c502264e1869f0086037c114804313860a2c06f80e9037a34ec1068191039a1d2411e8bd30d3e13d467589cb0d521d4c6d489c71aca335c1938ddb01da17e4111861f189a27e45618b0b16a616045e08a111312075413884170526349c11c8387011108a632289c481132d0404440ed837a272c354869f01da27e42c08293131106f64e384370d3e272c354897d1692271411483910ed20c9421483d3060604ac13f81bd063e22ec544829a8453272c34f86a9033606f445d822881d3270c02189cb0ea626fc56140df851613d46758cd7041a06440e68749047a010c4e189c905a203a407685f90446187c4e58753138e0e1c6dd8da91aca376c6268ac316160cd450880de81db0ddc34f89cb0d521d4c04784a90ed226cc1408769064a271c21b8391062210a42f9834b079e03b2140c9c51396259c354875316aa2b3c37184df0502048c42d433b938a15544b386a913f2241c2c0860d0c6d03a6168820d032207343a4823d17a60a2c27a8ceb0086270c66b833b178209c4626836316a6187c11c8a571616284420b808b181e05aa045ccd719d628444e389c9070e36ec27a8da91aca337c679808b01ae272c35489f9039e271c21b89c9072235940748d2f1a4e266c1bb833d0695022e4e28d250a62376c045433d85ce22e2074ccd719d6284466f80d70da6271c4e483871bb603a219dc9c30086272c3a98ac285a3270c3a989bf0086272c561419193861a7c02189cb0d52001c19e82d106760d040ab89c7086e06421a0c19b037a22ec114433d938e27242d280431396270c4df875315850cee4e586a90ea626fc2838601076e06f418f88bb053612ec1bd854912ca25842ff859b113a052a19cc6d3138a0c9c03742e98d8e0cc2145c0431396270c3a989c7057e0de43b48045086e003c1bc8345021a2dcc3088568808b1da415f86a90ea626fc00483448083023c2aa896711420de43a981cf016e02f42b58b7306c2167c2b284eb0516084c13d89f5008a0102172c2bf12d60432132c9c91396271c4cd843704b6155445086a90ea62094071897d05de22f445d829b04ca25c41bd81b5012a1b242cf86c305ca134c1758a0085cb0a5459d873b0bb2218c37583c480ff2c9403f82e905ca2dea19bc44b0722283a19acbc117a609c44df8b530471080604784a9040109be007826e86470d1450780b7017a0ea217bc373068906a614d81a8858f073417b401796a6005c163416b967e05aa17cc5291b590bde6078c1680c301840d84267914201820becb3f1a9e35443da87ad113212041a0416b82f20ce42f740ed85aa0b4c1e440e99b7636a4076853101d1022e599808a8087271c0b589c300860bdc0be849104ce24d4537894905f2127c5af865b13890be64e485d90d69099e02189c302d6271c17b817d161212420bec0070d36099c49a8995129625244a0817d0ba62d7c4e242679466099c4e242f78732271a133c34308dd041e1cc859b0b3e141c0d889bf09da10dc083830282d7270c02189c702d6099c17b863b05f2271c02189c30ea605ac13382f714260a5217bc043138e270c1338073139205ac49a8a6f0e56160439a82f700020dec50983218ea627141a881050aaa228428185a50b320cf436542f7857e099c4e189c707321d4c17b876916e6))) (q (q (ReplayFast.packedGroup 6 0x270c34f8753000a1a8c03fc07f159d044600784f519d608344e18007039a1d2411e8cd7189a0d8c30f85f91616284420b8ddb1b7627246b289c71b520e1c0c08b41181e305a041c5e30ed224641bb86630a2a020a086c9c7070e36a44e28d2701e634bc293845901db36ec4e28d2706320c6c18e892512a60622074c821139101864508060817f17bc0c040899682060202bc1c30a9e015a032c9c903ee2db413c4059811e22342f983d707b60b54032404592a606344e3400f801e01644df8711057e073c17b400f801e271c20e89c313ce1d4c5a382bf150101062aa88a10ea6167c00286a3074228245af80ad068d003e02c800f1386271c15f833704c9003e00789c3057e2a043a98b4713ce10744e3400f857e29044e189cb008a271c007804100b21d4c45088cf05ca0702020c2bf00b220ac41483050dae0b94020404580b2272c15f89c304b6228400286a30ed2271c022833713920dbc429807f039e0c1203fc9670ea615542cf8b470fd2183442d406d8b5e0a12032c2d31409016602c89bf13861d4c00286a311e206e202cc9c5000a1af401a80bd04de271a02acd3b064e1d1a022c9c306e601144b582bf001e0432021c4a903ea0c42002c9c30086272c6b289c71b520a2c34f8089132a264c6ed8059123203b400289c5114200441bb800702b225fc3b485e31782040404a80550086272c4e1828b01120164002897f0ed2178c48c8011000e27144508101012a23041bb80ed138e266c25e84370d3e1d4c1c88065072210dc0e7807f05860ba2032c0d9095202fc2c087350552145447580b5111a01741eb83c7078a01b403240bf8ea61da421b839105d20b141bb899b168e184436b8889036a221a02acdb900aa05f400a84fb0b02220414381fb16d902564e2855512ce228448c86a906de146c31c87e90f3e28f44a3817511d901564e180430022001c4e281cf002a1c445e0817c8023272c4e284bd0aaa259c450869f0d521d4c3d480e3104a22f414d84cb0b7a0dec06580950f9a1f5c42f836c800b03b414580591232010c4e589c30112264c4ca869f0d521d4c002800706ee25fc3b485e301d201540f2831702020444044800506ee010c4e589c30516016407687530ed203a402a80070d3e02fc2c08735050e1b6c5b68515002102fe14584f519d608344e18005000e07343a4823d19ae31341b1861f06ee010c4e5808900b203b43a9876901d201541a58db912fe0c9c69d8ddb1326265434f86a91b52271c6b281b9168e005430680bf138e10dc354896713360b9c175885b12020f0205fcd27066a0f9452b80be822305841b7851b15be18e44a388bd05361bdc14f8497024e15240bb8a428203140c3bb85470e6a168202ac5e30ed225fc4608377138e10dc48c869f0d521d4c0e780b7017a2dcc2b286110d8e15a411886550c320494181805502020a443cf83110e2607f430a82a68203019c2e386eb050e251c2a240e991820ddc4e3839105c217cc08f807f872210dc05b80bd16e618641f1884c800b016448c89c30d3e010c4e5800503360c7c0d485810e41013e3d489190bb21ad41c589310ebd00563a98111091a140c28888130a661a040e340058086272c02c897d138e03b421b89c30d3e1aa41c885e3029e01642f189c30ed2271c1c887a90086272c4be80ed086e2464044869f0d521d4c00286f90dea157c14d826b0bb6051c3af8767090e24cc57c83c8800b270c02c828b0086272c4e3875301da1da40028391086e073c05b80e905d2005432a400583c61aa462685a517a62cfc00285e312321a7c35487530c020edc04f8937063e06e4093834c800b2f041388c0f0a7213d46758cd7041a07343a4823d16a60b1c52b82230c3e0e4421b841b070e376c6b281ef029a06542238a11082e05e466f80d70da60d3400282671a4e34bc18d8953020217dc1e6837711820b842548017068a0d2c02782c500fe0fa430c414f85f60a6c13583ff060604ac13f8767063e2be45ae40ed80b2270c3a98043139626fc28383b70196271402189cb13861d4c02c89bf0a0e180404c89190d52053c00383770316053c02c89c30086272c4608377000e26fc1db86010a0e026448c80891326265435487530be606441bb86010d521d4c3b4800901da0d2a0c8c97f0ed2178c16689af0a362b7c004821b0a2a1bf418b834b03ca0e2405a82d505a612bc2da837b05e9062e3b485e3059a002410d8515062e079405a87450f7e0a641c68770829f010c4e589c305160164089c69f137e0edc18f80990d521d4c3b4800903c60d34093863b0536044c26c41278b020dec14d811390961e6a065c4bd096a136202cc0431396270c0448ddb132626541458da9138e35944e48dbb070e032c4e389c9070e36ec02189c31bb60a2c27a8ceb1b52359466b820d00b2001c0e68749047a044c09385f90446187c6268b0b1422105c0c082c71681044e10689c300b2001c0e68749047a2f4c1bb8769138e27241c38dbb0086272c6ed828b09ea33ac35487531b52359466b89bf177e159c300800904e20d2c5798a570446187c07681291422105c0c08b411899032e06585a5022627142aa89cb12ce22843b4869f0d521d4c50b819f104a220c2de860d0bba048c10d814f0441044e0ac8bc102f9032e4e285550086272c4b388a113861da434f86a90ea6) (ReplayFast.packedGroup 6 0x5b42f34025938a34944508d2f1aca376c5a98d4312a629843e58b23181e145c62681a7042e0564035401d803a272c4e18007002a26fc3008753000a00943b48b7300b500964e18007002a26fc00784f519d6335c10681cd0e9208f42b38bd3177e09c45798a570446187c6d489c7139236ec1c38d65189a2c2c6ed8a11082e303c05f401d9386001c00a89bf13961a7c3b480251386001c4e58015137e35940078da91bb613d46758cd7041a07343a4823d0ace2f4c5df827115e6295c111861f0252284420b85071a761d4c1938627124a007466f80d702be193c02289531a86064c69783b70196349a012c159067500764df8567039a2f4c5df827115e6308c6158539098e303c16740159386001400a801d004a271c3518035143610540f487530d461c145478a7508f625044a489350d8604c43af8377133a10ea01ac9c500ca2d7c2438314804b003c00280151386007435187690e36271c01289c5073213bc5af40258956105435189410002262404d8a38803b271c0128035003a27142aa88a1000a005450d89c30ea61a8c3828315090e1b3c365868b06ee0b244d3830a806b009400e881b138d009600e803b002a00d40128db91386001c6b2800f0ed20734002820d0e9217e429784f519d6335c11e82230c3e284420b8d3b0ea61a8c6ed804b001a04e40048a608087270c3a98698804b003c00286a313861d4c003801d138e0424243853b039a303c60b8da909ea33ac66b820d0e9208f42fc82230c3e14bc50884171a7600d4692803104be271429c8c23007624645e98c4d168235946ed8cdf01ae24943278d2f12a6350c01287930086118c138851111662f02021c79309821ed41e684810a4100d66d489c7006a36e469d800f09ea33ac66b820d1386001c0e68749047a17e4111861f000a00542978a11082e0c9c313803b0bc61da400e89190ea61a8c20a8399086e12ac56f8ddb189a35944928c0f182e2d0466f80d700d2193c207895316f21ddc22e87cb0c1a15541284035802a007424e83b1138d007600a803b138601cc002846900ca11ac23287530d46010c0f48a750e0a25044a48935015a007400a8005138600ec0328035138d00764e3847b0d8609d43308a0505220ddc00e830c8087005401d89c300e6001400389190d3e1d4c35187690bc625fc021803b1386005403985090122003c113800508d2019423587530d4607fc5a389350dae0ddc2a483110d960f5c09587d30605010e02185491486151c0b0894906cd00ee00280150076079c4e4849d0e0a26941468b0c80ff05ac0b7403b802a00144e1803b00ca083400381cd0e9217e42978c4d001e13d46758cd7041a270c00381cd0e9208f42fc82230c3e303c60b8b411bb635940b74065938a2284232846b0bd6271c39d899b086e0f0201dc03b00b3272441089c6807700544e4849d000a00ec0f38705134a0a34586403b800a00542358465064e003c4e189c91b762cfc1068007039a1d2411e8d3b09ea33ac66b8c230bf214e4111852f0c3e284420b8627189a35946ed8b53181e305c5a08cdf01ae193c4a989c704ba0e1c31e8da9121228b40798dd30d722a5c51482f90f7500564e18753000a1a8c4e5801500ca0c9c4e18007002a00ec05480a3081e1df410681cd0e9208f45e98d3b0ea6003c27a8ceb000a1a8c66b8c4d06c6359430f807f1396270c1bb803b002a271c21b836f07220b8444683d706060164092856b069501fe6dc8da91bb6303c4d68c171616284420b862703020ae42f7805504e200c45e081691a4d01964e2855512ce0512023c5cd04fd00ee00a89cb13861d4c00286a3007636ec4e489c3000e00543be81c50152028c59f820d039a1d2411e8bd31a76003c27a8ceb19ae271c48a8c4d06c6359430f8b53008e12a432e8c0f164e26b460b8245161617bc5088cdf01ae057c20b864f04be254c12e8ddb0325011e00784f519d608344e18007039a1d2411e8cd7189a0d8c30f8d650bf2027c58583351bb628445a084171b52060201dc9c50aaa259c0a240159386001c4e5803b002a011c4e284bd000a01940e785810dae016a032c9cb002a047a02dc1f10105011e4e288a11232270c34f87690bc625fc19d8101012900564e5803b002a271c01a89c30d3e0014023858105360192023c9cb007600544e3803513861a7c00286a30ea615bc03289310536251c2a481550a1900d61708391086e0ddc0028059111a0d2c1f080350d8610a200ac9cb1386001c01d869f002a003c4e18007139600ec28489c7072210dc69d832709ea33ac10681cd0e9208f466b8c4d06c6187c2fc8b0b1422105c3138ddb012235941bb85f3058e2d0466f80d702be193c0228d431a5e349c4cd82dc802b36e40218581001e270c003803b139600143518da9138e13d4675820d039a1d2411e8cd7189a0d8c30f85f91616284420b8ddb1aca1d4c2b781b900b6264c19a80150111010e48c829b05260c0201dc9cb022200ec4e5811113920ddc4e389c30ea600140f8876903ea010c21b83910be6106c1538991138e0e4421b81cf006a2dcc1748655109a011c53c403b86ee00144e189c9138e27144b3855509521a7c0f8876903e607d419d803b13862714450869f0ea6001435181cf00fd00ee08f85810e6a0fcc44080f70c6e14542ee85d5007613e208fc9c51142)) (q (ReplayFast.packedGroup 6 0x83400682110e9208f44e489c7070e36a44df8567177e003c4e58d651bb636ec27a8ceb19ae31341b18b530c3e303c60b89ad1616284420b80391a4e00c400e81d317a634bc13880d7166220ea01cc50713861d4c00286a3114215544b380490b1e2c8c1288a3e803b00244e4813f070e003c6b28dbb167e00c40e98d2f01ae17bc11b891b164e00f2006c0151386003c4e58d651bb636ec4e4875309ea33ac00286a319ae2cfc10689c7070e0e442d2843717a607343a48c0f047a305c4d682230c3e36a448481ef029a31345858b53142209140bc841719be035c04586d3132626540e9806f1a6215544b38acf079a0a840068bc10a0e012400e84b51095007628386330e5900365a9801513861d4c00286a3167e0ee400b87ab00ae0182004c0151386124400a8039001e270c4e288a10ea60014351800d0f52261c3b4891906ae00240078015001a00144e187690bc624642bd801d0072271c4e28555114200ec021886f058100264df800900961f2c530404b80ce1dca022c7cb10961a343f9823a80771ea41cc85550ea61a8c0d9843702ae2464061823105e21e0c4548813101a20442b1813a801b359400789c3003a376c29c820d1846092c3a980050d46335c3b4800d13861da44e480150072271c4e28a17001e007400286a30002259c26c86d70641003601d89c7139235946ed84f519d61a8c66b820d036631340e6836300be187c0b7800d02720024530403b937e084400487490bf2017c111861b02de04e453040399386003c00a801d0ed214e41068c2304961d4c00286a319ae00e44df82110c021d242fc805f0ffa088c30d803b0f96298201dc9bf0c021a8c4e3839908fe200c1ab8d6509220a643a987690ffa141c34f8cd7008a04e44838b470b0200ec6ed816f0a360a7c37b86fd115622a41be814b02fe1f9a022c2990bfa039438f873e807700044a486028073270c00a87690ea6001435180390f961f1c01d82fb0dae1ff4530403b801e00e46ed8d650f8e1f2c4e18015003a1da42488539167e0834611824b0ea613d467580050d46335c4e483a508b6283c0e687490bf2017c111861b1422105c4e3847f086e02ec40186c7064a31341ab8b4716a60dec2ee85d50a2224241638b4119be035c07a86d3129201841558bc1181e043201cc9c3001e00543b480050d4600e42bd87a9027621cc1b640399386003c00a801d0ed2124429c820d1846092c3a980050d46335c4e483a5138e11fc21b880306ae06cc0e687490bf2017c111861b0072113c48f8913149614dc442884d1bb60c9409c8b471aca16040b78001049225241bd819715821bdc37e874f0d7e1dec454803a8073003c27a8cd70a722cfc1068c230496001435189c3002a00744e489c7074a11fc4018357036607343a485f90446017c30d8ceb1422105c2488299070e10dc3b487530e7e1e0c5a98d650a2200e409c8c0f19be035c62686d31b5224240a686b914520f3469880e900c2376c076403b93460aca01cc6c70ffa17f2012c9c30ea62864541401d802a270c3a980050d46272c01d89cb1386003c00a869f03c2271c1c88981000a1a8c00e89190bc60bec14d81130fea10dc1ff83030256025c3b3831f0069007600286a3002a272c4c083571386124429c8b3f041a308c125800f09ea33ac66b8c4d06c6187c5a9801d07ca105c6938a1100c22c2c36887ab0bf2059c3a4401d938600940e789cb189a003c00a8491000a1a8c4c083570532271c34f81e10ed233ac66b820d003a270c01289cb1bb631346dd800f002a1a7c0f089c707220e1c6d484910a72308c6758cd7041a10dc2d28909058e07340f78c2b16821d242fc844719be035c50886d300de227c4cd833c803b26fc10885070c02069c3a485f9049226545858a11003a2f4c1bb82e103ca00e418b87e6807727144508555033e096c50b89671106048c486403595f21adc5024025801e272c4e18015138e124400286a313020d5c14c87690ea618ec43f8b47137e1834308853710961e0c39f865310e6138a00ec0151396260400286a30e46270c2c18581001e36a44e38bbf0a0e1d4c1c38391003a36ec3d481d70536170409d837b10960c7c45186b70e661e6c4b0826d0362030408c84b2803b003c59f827113862d4c0d78b4101ae335c66f86d31bb6073c4e58d6518461d4c0e98d3106ee0ce41e68117062e15542c7896705120eb407c80de802b001400a89bf003a009401a8025138e2b2c00e89c3002a26fc3008005004a0ddc4e3847f03ce141c3a986a308d61c145478b0d090a077443f80ef133a09d44a089490c8609b201ac9c50e22073c3828a60804b003c27a8ceb19ae2cfc10689c3000e07343a4823d002a26fc2b38bd3177e09c45798a570446187c002852f1422105c28380991a761d4c3518c230af214e43b48cdf01ae0024369864f004a270c0038015138e007423f800f000a1a8c4df87530ed200243008099006a270c00381cd041a1d2400a89bf0ace2f4c5df827115e6295c00e852f001e13d46758cd7047a088c30f8a11082e15e436e8da919be035c3278247138e1da469d8d651bb6254c01d800f003a270c00a89c7137e0004388804906f500ee4f58dad04ee1ef40ce8a970f7601cc43f403580b2208448c85e306ee1ddc53e839908ea12ac28d8adf05621cc414f879f06fa) (ReplayFast.packedGroup 6 0x1607d800480b7001c28380ca8073350c3c9825d0071016601a8214801b01244e589c70d4200144e187530ed201644f3800c80b3001415a843d084615a41ce8af680732c143238029169a085401c8da90f610056370801480af254c029ca2d006901461058232809f1e24119404b80761e22024c005056a270c51b875314c202f405b84cf10862d1a022c5611075010e611872e80831ec401c403d8d5203c201dc6050c0e172201ccdd506d100d66e98368805f376c10340299bb60892012c41704bd007e1f2825e803b105c313401b95e6295a00bc24d02e1001e4e18753000a005c00389c9000a0e944214017946e2d1a00ac37b0a9500465f48beb03b2077a003c9c31396001c4e48005056a00544e289c7072226ac00880051392271c1c882b509aa09ca00ac005056a2ca2008c9bf0eba259c41288a10432103428080050fc2245a007c6e3159d002633986770aa1001e4e48005138e272c15a83911386210c3548753000e00243b4800f120e05644df400f887a1094308800d82ba1614165400981f6001600a801700120014007800d13861a8c008822b138e006c4e28a0916bd00463a989190bb200440ff8949043d005e00289c30012003400789c90022286c35183a5138e0ec44e28a0916bd004604c86a308d603c438289c7138a10dc0f68a0f0cf2198413a83cf13c1003e006801513861d4c00780050d46272c00b869f12321764008801d1396271c04c8437123205042ec897d0f52007c02880290caa00940da88fd04b100a650783e10cc215ac1bb8344803f109421483d30049007616f804f0b0227ca00bc9cb001a270c00286a3002e270c00689cb000a1a8c00e8d2712ce2d7a00ec9c3001a02644e3800f139202a405189151b76359427a8ceb041a376c2d28bd3039a31346078749037e2d4c60b89ad0c3e2c2c1f280311b52074c69780d705fa05aa00bc9c512ce2d7a006c005001e270c00a800d002e004400489c7138a1c140f38377161a269c0204017801e00344e1869f0012001400f8a1b002e0014004801f1436007420a89c6802f26fc28389c7082a089c1db8705035a28044538016803b003c4e18015003e0014004800d12321d4c351897d044e01cc0ff8705126a252450080ad114e00d400e89c3001a00ba00ec0050d46002400f800f13861d4c006807303fe24d452780150e0a11ac4be89190d3e1ea403383770f06271c21b801d03360c7c4e387530d462664211834500a2073c2c2856b0cb209d40144035825e152408389c6803f003c00f89c3001a005408989ca803f270c0068015138e272c002801f0f8e00bc09781b5006a014c1cd856b045d00d64e1801f0f8e272c00a8005001a1a7c017819b06f61d4c09785490f9a0c7c35185430a1a06d453b89c7086e1ea411886c304ea052455e88a70b3e06c44328ab6805f1f2c4e384370722109450783e107a6198418186c3025606d413f884a803f003400a89cb001e270c34f891900120014351801f03360c7c0d485810a9214342a188730e7d00a616f85490a861bac55e401f8d3e271c21b89cb12fa24643d486a30722095c00f8515003a0b0c01283d307fe10a402886c30ad606d4014802f053623b42ef831f035a161c57c829d067e2b1c518401f938e10dc1c8841b1396095c3d4891900ce1d4c35184610f060ddc36688ab0a9e015c152812b06060f4c191842905860144361856b005e0d2c00f8241146100964e3843712fa0c0c095812504fe195418f81b5053600d40d6401d938e283c21183e100a219842b582ae802f270c3a98818801b00544e1800f09ea33ac0028cd7041a27246ed800d074a3134607820905fe0d8c30f8017003a2f4c0e68c17135a14bc0128039000a003c4e18015001a00244e483a5002e00740128b3f039a08346078209135a14bc60b8bd30e0a271c27a8ceb189a335c17f83630c3e286c6ed8a0f0892110c23a847916a611f46b28b21048a01fa01cc9bf177e159c1388d650bde05ba012c9c50aaa22843a986a308ca0d444618b690142029c0958b71057a0f0200ec005001200344e18015002e1c144e389c9074a1d4c22680fd0b4a108414a85810209005e00b800500121c140064017800a002400689c91436005c1d2847503ce280417181da802f003c27a8ceb000a00240068c4d19ae083460782ff06c6187c00e81cd041226b42978a11082e305c5e98ddb139211940dd8d65004a26fc5df8567138e09c46d485ef070e337c06b86d30072270c00689c90012001423281bb003a00944df8a0106a60d645a989c70ace18045df8bd3181e31341d28a1b0ea62cfc1dc801716ca2d8c48d814d021e134409b83f10b4e1c3c169820500f100e61e68d3101da2a3c3884025801a2724004800508ca06ec0f489c701760b84361401d801a27240048005143600740028009001a27240f4846503760e9c531401d8762271a006c9c9002a270c3a980050d46272c34f803b041a00341088749047a27244e383871b5226fc2b38507177e003c6ed8dbb09ea33ac66b80390f96303c60b89ad0446187c6268b0b16a6284420b802513920e444df8507177e376c4e18753008a007425a8d26804b2f4c13885ef19be035c1bb83390aaa009201dc9c506a20a54450855512ce271c28185810b32220c064860d020a16944618123023a15c4395821a8073)))) (q (q (ReplayFast.packedGroup 6 0x28403440b1938601f44e2858d163e06c43a9853c80ff0bbc03f40ad9386003c33287270cd101a64e489c3001e1da40344087924a254c029407d800a02ac4dc40539b52271c4e48dbb070e014a03dcb53166d01a62f1871680af33ac66b801500aa249402b40538c7a014a02bc63d00ad014e029802880af015c014402f80d2001200fc07d00f6007a014c087005e00a2052c43f0009026e2628004812f0d444e54019858a006204ac6231395024e12489ca8117245c4e54087810e2d32028cc0f001e2f4c0284089981e003c5e9820a810f085400081ea800f001c4e540838106272a032c00100c900be000802e807b00f44e54047808e272a042c2e9139502061b789ca80ff09e44e5407580020332039c0b5139501c631b89ca80c70004116405d88ce272a02dc00104d1016600083d4809b000441840439182272a01fc10b139500e613e89ca806712f44e5402d80020132013c00108d9009641589ca804320a44e5401d9326272a009c9951395003645e89ca8003003c4e180050fba1da400686230d66271c4df843700020e6404389c50bd6259c3a980ac801b00143ee89c700021da44a4800d10fe0aac1bd400d800a00744e389bf086e252c4a48935000a1f74000800d0d66001c3b4869f00261b5c0d685dd0b6e2b7c378821b02561afc0438a071142098c5558182803b021c4e24013938e26fc21b8005073206d42a6808706ee22841518b430851003600280ab001e270c354800d1392004c4be89c70fba00fc04383770bd6259c53e87a91232018c2ec877f02661ad41c587c11292051c289861d004d004e4e38399000a270c00689c90fba00fc04388a1044e004c2f589670c021b5c4df854d086e01fa009c08f094200144e3800d1392003c01f808711422464468837701561a942f5896711c201cc53e8067036210242ec889500d22b32006c025000a26fc4e186a9004227144b38751138e180404c85eb0026073c0818835074a095c503837711420d7c18b8a0b001a016c3b9827b0fe6000c156812b003a0f12012c9c70026073c0028a61004a110c0dd8a0706be023c1bb82570206007c51d4025938e004c0e7800514c21c1450380d9074a10dc21486c301c22c92010c00500260d6c44f4013800a021c4e289670bd602ac5308705058a281c1af88a70a4a0364047837704ae270c35480250e1626fc24f83a5003e004c57a81a50aae01c406881b500ea255c0528b4304f61e3c4e38ab30dae10dc24981c9080a0cc41248429097e0f144ca874b02f608d422f805d0041004e00280ab14c21c1416280d913861aa4012870b137e004c09e8619138d00963b489c2803f024c04086b0803b0214268401982ca02c4016401589ea33ac66b8d3b1422007401283270331003e0448004801b04543b8400792fe001c4e18769002a21fc006835b113d00364bf800709ea303c0448bd300a231344c08015034e270c3b4887f039e20d466b8363013e180449f892d003e33ac30f89930ea235941058539011634ec6dd897b14da271469289c700322d4c01d89ad161600343db89f10e5e003c611401f92fe001c41a8089139229b4255828f16ea0dcc22582bf138a0d243dc89c707220cdc411877500b617943fb87f90611005600a897f000e0d6c2664015938e270c00f860d0c1e271442d8967137e25fc4e48a6d086e0e4442689170aaa1d4c13d878f0d9e0054019401f989a29b4607897f000e022404b8b0b13861da41248bc1040635945e9805109ea14e404589811a7636ec4bd8975010e27146928095057e0ad46758cd706c6187c0218031003e00e44a9825d0c7a36a402c409797a6082c4d68b530c09010e4bf89c9070e271a01ccbd30e8e00e45a786ad15da1a0c10d87b716721b9c02189f0812b25fc003837701560d12045c97f000e022c3e5837709b9022e045897f0156001a045c08b138a25fc003835b140d022e4bf800701160d6c503408b93861da44e38095086e022c000897f13920e4c4a0892f128a001c5368835012e02b43aa89c30e9625fc1fa80b70116271c4a0892f1286025421b897f000e20d404b89c3000227241c9894514da0ddc1a588a701361fac13d832f109a25044e1876914da241a05bc007106a165c39640ad9386170c2bb884d0dae033c4508b428137270c3ef84cb0136152436b409b93861da420080b90d8a2afa04bc9c30ed22504536827d121617ec3a6863107ea1cb204ac941034e26fa045c97f0fba001a044c0231385020e0238ad280ff2d0c4264009937e0aec1c488910011019624187b70e8e2bb44a98d430f2601fa02ac05500c901fe12e8b05049e00bc03f4059805228b402c8b4c80ff00d40f58b4c80cb1edc032407984261392039c76f138901be56f804880b7016c0b9406b938a1a6c48c85e3130e1ea42bd890502760d5c03386f70dfa0db457d8a73115222ac43388ef15b213c42064063938a17ac4b38a5305321cfc3c1851106fa018a034c5150f29003627a88bf00621d1c00640659a763494183825480c307e42dc401993921ed4465846311fe0064288821b166a179427c405f9a9e3544231889302862d5a02dc9bf0a0a19d439e805b137d0116607804480b714142d9404985320fb4396851114b500e654e80dd04c100364a98aed00710016002800d137e270c02489cb000e0edc3ae805b1389) (q (ReplayFast.packedGroup 6 0x6c03e89c50aa6270c34d8769074a127455486cf001a139c3aa80eb13ed006e4e4830f075e1a4425582f309ce006c4e340358dae06d406988f9094600b400685e30d22156433282b10d9a1e143438184806736e400f402993861a6c3b484ab09462b7c32880d307be0132011cd651a7601f469284f519d600140018ae119ae003c5a986050156298416280d9015e1edc5768d430f260074626853917a6308c00583630c3e22fc02585f9161600c43a38953138e007c6dc800f16a62f4c6b2807d1a4a34ec27a8ceb189a00140018ae119ae007429c8c2300160d8c30f88bf009617e458580310e8e254c1fc8387049e00a401a8da90269007e3db8aed1a861e4c1fc8b050c8e36a40208028803b00140558a6100ea271a00dc399155100664e1800f0ed2359436d800d80fa349427a8ceb189a335c29c800f17a6308c00583630c3e22fc04485f9161600c43a3895307f2014a003c07d1a4a13d46758065070e271a001cd65000a01f44e289c30b1a000c4a68021004a0d7426686d706ee27ec1b28317000e246448f8a4b0032007400c80071232113c006807d138a000c002835d099a0ddc26e89fb062e0d941af8cd7163e270c2c68d65189a095c0478c0f011201441b18023135a2c2c00f801b1aa2074423188cb065220dc41c88130f0a04dc20180370ee2061c20f82da803b1da4049801d09ea33ac6268cd70a72003c5e98c2300160d8c30f8d3b00fa34945a9804b0bf22c2c01880150e8e254c1fc8052803b270c00787691aa2118c35682d9106e204c21680c50fd5006e03e89c5129a13d4675861f002a34940188d3b0e8e254c1fc8052803301f44e2803d1385001e03e89c5000600840128005099a0ddc26e89c30dae270c0078769138a2c7c002869f0aaa036c03881b70bba195453f866280070014570800300fa271401e89c2800701f44e280030f220062001c01b000601f44e289c3001a2c7c003858d03621cc4470894f0dde12a4345401980fa022a001cda9001a359400c801b00fa0ddc00280ab138e0e4421b84f519d6313466b800f17a6008c02783630c3e000c06c8d3b1a4a00740078bd30f12303c4d6401d961600c400a892500a6254c3a38d4f1aa20cac557832d097212fc199828309160014055834b06be122200dc00d00fa271458f800514a602ac02182990036270c34f401b803606d42f68511003a01f44e28b1f14a600cc16281ed138d00ce227807d138a0a641d48a0f0f960b0c3618785085100763c187cb1679006e00d800501560ddc18b401b8086006c43880468037003c0228a4b089e010c03e89c5163e294c14c85311386006466b858d1aca349462684f517a633ac4ec857305de00744e38da9086e213400d807d138a2c7c43085550b79006e159836d0f561e8c01181ad009e1e2409683630c3e006c053800f1496244c48f89c5163e294c4e18005007e2f04282867514be14cc3b285930b2201b200dc01b161600c40b1892500a600cc4a9404780fa271458f8a53053221d41b64045808601f44e28b1f14a60a643c18511012d010e03e89c3007a271201fc00f17a62d4c59b4033953a2bb402287b68033003400280ab00ba006401f87cb1679006600689c7072210dc4e18081008e071405980a9014601f44e28b1f00320014055864d006624641bb80d9008612a418b8061001e279c01780a500f22012030c42508520b141f08313011a049403085150a2601cc0d680ff0a9a211c2de4061801e176405980a91232270c00280ad0cfe1efc0c2403f9386163403e89c501c623242ec8b1f0032193400e8013007e27144e1800f0a9a06ac43c887d0cfa1c6201fc9c30b1a01f44e280e3052e00cc00789190dae0e544de85130dd2192445a880f046a00fa02ec07d138a155403e800d00ba270c4e28b1f00320014055891906ee01840f2826280c306c418b806680bb270c03e89c5163e003452988e106ee010c2f94023801e2f4c5a9803a8033237446a83e6801b01f44e289c30b1a272448c803300460174326800d13ce180439386d70e6a1c740da8729138e10dc0428655114a00140c289c3138a193458f894f0156178c04580d506ee1e440398aab0a2a02b2006c9c3139201f44e2805d163e228c006800501561f2c59e400d9392270c03e89c500ba193400e8013003201f44e2800d00662c7c4e1807f09b100660078bd316a61814027804b139236a44e3800d138601f44e2805d004600140558033123236e46b28d25189a13d46758d3b15c20ddc06c804319ae0d8c30f8019138601f44e2864d003a004c48c8b1f11c201842a685bd112e223c449806880c3003403e89c50066270c26c40199a9e22fc492876915a61b6c3bb81b50a2a1b0c039801911b603fc0d284fb024a18f40148035145a254c3a38031161617e41f9806080ff003c48c87a900ce01f44e289c3035617b4430887910fa26f429640699386003c3b4866a80bb01f44e289c313920094019805d0bbe136202ec07d138a001400789c31392009402180330dae02ac10e88eb067e246402e86630426036c07b405d9386272400280ab043a23ac19f851501b601ca011c07d138a270c4e48377000a00cc26e82c500ba271c2b281b50106008c002405d80fa27144e189c90b1a0bbc0718377008600cc48c8b1f00fe0a443cf83110956017401286d70162) (ReplayFast.packedGroup 5 0x2b840558a61000201f44e284f519d6313466b8539001e2f4c298801d1846002c1b1861f1aca272402c80890bf22c2c00a801102722d4c01d401180fa34940188cd719d601544a983f900a50036002800300fa27140008531003a270c34d876909c202ac0e2871b0df2175c25586f3012200bc00680a3169e270c00789850f8219f43aa805e801b27241d284ef16bd000600180050156298416280d9138600040068007092208ac02d400d800a000c5708cd70156298416280d900fa35946928c4d09ea003c5e98ceb13920e9402c8063011201442fc8b0b002e00c40b18da9124a014c4a98a9d15da1edc09c8b530075001e3e5800700ea271a003c07d13861da40354001800a000c5708cd70156298416280d91aca01f46928c4d09ea003c5e98ceb1a760074611853900160d8c30f88bf16a6181402585f91616001c0028003003a000428a89c30d361da41bb80ab0bc6003400881c50e360e8c255809101350046001807d138a22840028ae1140e0d541af80ab14c21f2c69d801d000214445a980191aca01f46928c4d001e2f4c02586050bf22c2c018874712a613d46758cd70a72308c00583630c3e22fc4e1869b0ed22714255849b091e127456f80111b721dcc00f8bc10ad900660118026800f27246dd8059015e001a006c399138d000600089c300fa000c00e869b001e1da400280ab14c20b143e58ae1138a228400684ab093a1c6c4e48919041e0b342f1851b0cca2b7c03782b10d9a1fcc40280c70f4a1fac36b827b036a0cbc267884c801b00044e1807d0006007434d800f0ed200140558a610f960ddc4e288a1001a246410785e30c1a199400c800f0bc6270c34d8769138a046c2ac8adf15a613bc3d282ef0139006600c80a301661c6c1d184d70cf625dc4c2809116ae0c443aa829104a500660078919138601f43b485e30cca083c4f382cd000a02ac53087cb06ee2b844e288a10532012436688050fe61a1c1488185162600b447c400d9a7600140018ae1003a3594006400180fa349469d84f519d63134002800315c2335c00e8539001e2f4c611800b06c6187c45f89c30d361da46b289c50002027c3be871b178212ac1018c0f01122ce439785f9088e27c4018874712a600cc1d28aa916bd000603e8d3b000a000c570801d015629841bb89c511420064525801b0046178c02c8029138e0004238401b9aca34ec00640198f96359400c801b001a247c4e1869b0bc6261428d84e30562034c073401b8f96359403e89c51386003c00287690d3600644f38601003614dc4e3401b806a054c121815b02a2270c34d876900fa27140158067100a1cc40d8880f0aa6))) (q (q (ReplayFast.packedGroup 3 0x1da434d821b0cea1dcc56f89c7073213bc0c74003800a35940078bd3000226fc5df820313161e24027856700fa349462684f519d62b8466b83630c3e000c00e85f90bc62c2c4e48dbb00f600c42bc89c71b520e1c02b400389ea33ac626800f17a600044df8bbf0406262c027800515c2335c1b1861f0156298416280d900fa27146b28789138602646928531000e27241d2805900c604e42fc87b716162bb46d4815f153a058c0434001800a02ac03e89c51386003c5308ae10f9600046a78d5111321da4006846311960a642888785000624642f1820f1166201403b89e70c1a1e940c28ad302422ba2001c0050006) (ReplayFast.packedGroup 2 0x1e03e89c50aaa00044df8003000e01f44e289c300722c7c2c6800b0012173c34f8070801316f44e189bf0ea2180404c89c5055a1b54004889b0fd1002e4e187690006270c00089bf0b1a160438540079386004c3b680948007000c00280ab1386003c00089bf0c02026403e89c51142298457087cb003a)) (q (ReplayFast.packedGroup 1 0x270c00089bf0006001c01080250012173c26c4009800a01f44e28003099a27ec1bb831706ca00044df835d163e270c2c687510c020264156870d0ee5) (ReplayFast.packedGroup 0 0x143ee807d138a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000a080006000000004000800088400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000a080006000000004000800088400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000a080006000000004000800088400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 91, 107, 122, 157, 158, 175, 181, 183, 205, 207, 218, 228, 234] 0x4100400a00000a080006000000004000800088400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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

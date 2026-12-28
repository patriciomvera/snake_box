import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c69893)) (.fork (leaf 0x1021842c821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xa213c2684b)) (.fork (leaf 0x1422744681d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11d80a)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21e434867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c678c7)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x102145) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x130830)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1a433827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1021fc3785f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe0dba24c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11f88e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb5563234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x10e18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a8a4)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63ac7186b)) (.fork (leaf 0x108175) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd4da2246)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba35462895)) (.fork (leaf 0x1c61cc33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x20238440861)) (.fork (leaf 0x17a2744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x102a03) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12689c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e88c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5602c)) (.fork (leaf 0x13a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf7de825a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3182b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb155b2b4)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x129822)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf21d439835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x101147) (leaf 0xd159b244)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394568a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf37c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x120890)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfe5f525e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x11018f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b8a6)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2744d895) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x109e0c416)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa34c62895)) (.fork (leaf 0xd619c31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13a2544681d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdcdb2362)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023846e8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc05792f0)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7)) (.fork (leaf 0x16625449883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf5de4258)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0x102169) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728e3)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xcf597242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043c861) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe25bd24e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61d439833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758730c)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x11620c05803)) (.fork (leaf 0x13e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b806)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc758db)) (.fork (leaf 0x19e27c4888f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x101153) (leaf 0xee5d5254)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd65a5348)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x108e0a264)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1a433863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021fc3d877) (leaf 0x144681286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc3d802fe)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x73066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12e82c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61b43582b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2744888d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea5cd252)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd2d9e33a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1318b2)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xff5f73ec)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbc5712e0)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1a224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf1ddc256)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12581a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744a88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x10c15f) (leaf 0x10ae0e41a)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b1360)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbf57723a)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21a433829) (leaf 0x118629450))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x107145) (leaf 0xce595242)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xde13c1780f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c31827) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2844f897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145e84506))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12781e)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e61d439863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc6d8623e)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfbdf03de)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6565234)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2444788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xed5d3254)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c5586b)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd5da4246)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1021f43a83d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc357f23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6a054)) (.fork (leaf 0x16a2744a893) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf8dea25a)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb255d2b8)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2444688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c336)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e003fe)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15222414809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfedf63ea)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x110a1f)) (.fork (leaf 0x14224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf0dda256)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x106a0b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd95ab248)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x13a26c4681d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe619c31843) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc157b2f4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4e01c)) (.fork (leaf 0x16626c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc758e3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc8250)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x122894)) (leaf 0x3603c0600b115c2b054030))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe2dbe37a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc8589310)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12f82e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb8569236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e27c4780f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x124898)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422744d88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b414)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1bc34867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x720d412815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc4d82302)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfadee25c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec35863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeb5cf252)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123896)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61cc31833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xffdf83ee)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbd5732e4)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c828)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43a839) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xba15426845)) (.fork (leaf 0x17a2844e88d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10c611266)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69853)) (.fork (leaf 0x10218428821) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11d88a)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20238460881)) (.fork (leaf 0x1a22c448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf45e1258)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678cb)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x103145) (leaf 0xcdd94242)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1308b0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1a433847) (leaf 0x13583a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4d897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe0dba372)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc658523e)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfbdf025c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb5d64234)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x10f18d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xecdd2254)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d638c6586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd55a3246)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106e06262)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2744681d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d479873)) (.fork (leaf 0x104a07) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xdedb624c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c436869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5702e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2444688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1298a2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10c147) (leaf 0xd1d9c244)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11562326a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc024e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfedf625e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb9d6c236)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10ea1b)) (.fork (leaf 0x12223c46889) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf05d9256)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd8daa248)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744d88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x10a60d264)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2744a81d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda13425845) (leaf 0xdd5b324a)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023846c8d1)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x87)) (.fork (leaf 0x16625c49883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12d82a)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x104169) (leaf 0x13783e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728e3)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x122814)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfcdf23e2)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb7d68236)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea15429845) (leaf 0xee5d53a8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124818)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10960b264)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c31827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc4581300)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x79072)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12e8ac)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11a804)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeadce252)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x123816)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x105603262)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbcd722e2)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf25dd256)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12589a)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20230440841)) (.fork (leaf 0x17a2844e895) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1338b6)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbfd782ee)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x85)) (.fork (leaf 0x13625449883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf55e3258)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe6dc638a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1101e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x10c145) (leaf 0xced96242)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd260)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1bc33847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee35c5b897)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x2022043e861) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12789e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61d439853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758723e)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb6d66234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x1478de))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xeddd4254)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf21dc33837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1328b4)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1a433863) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc357f2fc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x72064)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf95eb25a)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d61b43584b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2744688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd259d338)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x131832)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f725e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16224447889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf15db256)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b869) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd9dac248)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10ae0e264)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xe619c31823) (leaf 0x134838))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf75e725a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb0d5a2b2)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe7dc838e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd0d9a244)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe35bf24e)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x120810)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12f8ae)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd7da8248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x109e0c264)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1a433847) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61d439833) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11f80e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef25c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb4d62234)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12a824)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd45a1246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61cc29833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1005f93f0)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbdd742e6)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023fc778bf)) (.fork (leaf 0x16228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12c8a8)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10ce12266)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xade4178a2710590ac63378666830737940c18de6855f19bc0b8411b931e0a3c08d4115931e273c08a4097812e16ec4c742ad99fa344a155cd73030235d2153ce07054d0aa650684c8830b061470842a7830a383a152c4cb13e61302151c5f10bf618da150c9910d7204a435b429f8b8e163a14ec4d703fe131a14dc4d7098d061670581851c190a3650783c085131bbc376817084fb200413e428392c62602140c741147a1d1a04dc6eb0dd205c200cc019013509fe43a882c84fb1ffc0b84275929225344d3414b82962652138c679132d023604685a7132909be4c9816b08fe0692136c16b085109ae0bd866d0d2e199a0ebc1d7132509a6203826789da1302124c835049109961ea83bb04970d841b1816e8297052c40c8249907205d2123c61f13190916276823b812a093211cc11d023e05ca119c9f70de108b63f287e902e108ae12b89e904a5052e4ca881502962062112c4ed133108861af835d02dd086e7168e3c835706ac6394217835631c2108c1ab18dd083e0d58c6c841706ac635418b83162e220fac18b170d07c60c58b8483db062c5c141eb83162e020c6c18d16f507a60c68b7883cf06345bb41e5831a2dd20f1c18d16e5063e0c78b5c83c3063c5ad41df831e2d620eec18f16ad074e0c78b5483a3002c5a641cf83522bd20e6c1a915e5072e0d48af0839306a457741c783362b4a0d0c1a1158507160d08ac08347068c55a41ad83462aca0cbcaa5035a065c54b41c1835a2a4a0dfc98b0add06f64c3855e8377262416741b9930a0afa0aac98502a902664c48098836f1e2c4cb41b5931a00f406f41b38c9e19444d341b182f216643f8858e8357319c0008c68834b074c4c9419f9132226c0b8419d93221af450e86ba83332b2c566808f8b4a023c4ca418f96a205ec5a9418d96de2dc40b6c16d1325062e5be817f16fd040e59e8b3b161e277458840ef964a03bc593400b80162cdc5928b270312002c0d381a9166e040c5728af5160e002c0d4819b166e040c59c8b1d163e2c3c5888b0315e606c4571418995f2276c57d4103964e2c9456d89d115b9002e0d9810303522bdc0d38ae9034a2b640d08ac9031a062c0c78199033a06240058e3b1c722962005c00b14cd06260c48a74833b067453f419983322a320c7c18f1539062e0c58aac831b067c55d41038352069c0cd81a103462c2c5868af915f62bd45728ae715b62b7456a8ac3156a040c0cb818d152a2a5c5488a8501b22a0a081caa5153e2a8408181aa836706a40d3819b16422c8c5878b11035e2c1c57a8ae703632b4c56589cb159906be5888b0f15f2275c57d41ad835a2a040bb8a82835b063454241ab8c4e263a0d4caeb02fa2bb20d3c19b034a2b5a0cdc1a70352066c0cb818d154e2aa45508a95152e2a4454280d7150506a60d18ab6834f068456241a5834a068c0cf8ab8834b068456341a3955e000c55841a1957a05e455f419f8316066c555418b831e062c54d418f8332063c5454199833a066453e419d833a067c71c8e3714ad067e0058a64833b0624539419b8316065c54c418b831e062c544418f8332063c53d41998332066c71b8e3514a9066e0058a6283330624538419783160634543418b831e062c53c418f831e065c71a8e3314a5065e0058a60831f0624537418d831629dc0c6818f1c6238bc527418f801629720c6c18914d5062e0c5818d1c6638c4528418d8016297a0c5ca6d03132624534400b930a296a004c0091436002a0c3c0091432002a0c2c009142e002a0c1c009142a002a0c0c0091422002a003c00913f6002a002c005136e001a0bfc005136a001a0bec0051366001a001c0051362001a000c001135e000a0bdc001135a000a0bcc0011356000a0bbc0011352000a0bac98b130e268a0b9c989130a26820b8c9871316267a0b7c985131226720acc90f0015054e486800a82a31e94003414f8f42001a0a5c79f000d051e3ce8006828b1de400541438eea002a0a0c691000d04e6347800682531a2c00341178d12001a089c687000d04463328002821f1984001410d8b82001a084c5bd000d041e2c68002820b162c00140ff8b12000a07ec587000503ee2bf800681f315f400340f78af6001a07ac577000d03c62ba800681db15cc00340db8a92000a06cc5450005035e2a1800281ab001c2a0800481a7001c29f800481a3001c29e8004819f001c29c8004819b001c29b80048197000c29a80008167000c29980008163000c2988000815f000c2978000815b000c29680008157000c29580008153148c00440a789f20022052c4970011028e249800881430ff4004409d85ce0012043c2e500090216170800480ef0b74002407585b60012039c2d9000901c616a800480df0abc000406d85560002035c2a9000101a6153800080cf0604002406582fe0012031c17d000901860bd800480bf05d4002405d8166001202dc0af00090166056800480af02a40024055814e0012026c0a5000900fe051800480770284002403980ea000201ac069000900ce0338004805f0194002402980ba0012013c05b000900960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xeac6ec4183830637b21c9c3931bc20eac6eb4393830637aa10bc217075a35c210bc2ab1afd084610883ad1add08461558d7c841f083c1d68d6a841f0aac6bc41f183e2083c1cd8c92841f0ecc65041f1876232ba0f6c1ed03e20e6c64841f18766327a0f6c3b11959079e0f381ed0736323a0f6c3b31939079e1d88caa83cb07940f3839b1919079e1d98c9a83cb0ec465441ab835607941f28c5683cb001c63241dd842e07741f28c5483bb001c63141c9842207241f28c528393001c63041c5841e07141f28c50838b001c62f41c1838207c405e8b6703cd07061d08b92835b06b40f681e503ba2d920d6c3a1172106660e48393033207140d681c1076912062ad803d13190e0e6ab83d71aa90c8e0d7832102e215ac1c1416582f20254191414982f606440b2814888ef05e42c9858e80f305e403e8078816f05e405b809500f111d64c888ff0cf21af2239c96d07b50bb60bb8382856305ec158415f82be0bb2141c875110221fc18583c08013002414142e5931a173c172429f82f20a7a151c2a3131d06c62f286db0361091e240800907da142c2924099931a18645108246807300e404b80988233132450784c4822b045408c40b582fa02d2214c429133111c635f899086f70dec4ca446d80021e02235c8b1132d061e0c3851681c7038c4c6446182fa171222ec81b1329116e40b89948567000415944598302223222bc17b029110160c0840487030e044ca445582fe1a4a229c17900f1037606e898c81bf037c4c640e181c22632072c0e5131900ae0bb802a83b307644c9442b88562662219c433133110c62188998885f10bc4cc41d583aa264a228c16d13161a02227c17b0ccd113645a8996887b1aec4c8442d8d6a2642213c6bd1321109635b8990884722dc4cb4421830e25ea20fc009130110764568996883718dc4c7441982f2163a20bc63b131d100e318898e87f318e44c741df8c66263a0e5c635131d068e0048524831310dc21e89a4817b077c05e8b45168e2cf459d8103031202f45a2810316762cf45a38647164e2cac58a81a315f2176457d4189931a04945928b2b162a068c57c80c315f502f61fc81cb164e2c940c481cb164a100c1fc80bd03462c5c57e81c9072606640e281ad076a070454789bd1521100e0e58b2507f226345888b15017a068a0c4cb0f162a06240d140bd95f202f457d42db9a560b6c69642e18eb20b82200c0c7018a05ba1ffc6cb04910ff64c9819102ca06921dac3b51545072e0e58b2e874f0e9c70043fb874e37fa1fcc1cb166106660cc8ace87270e4c56f434399b20d0c66d43f7981e1c7460843199a5620ec6964317862e01dc18c43f3800a05ca1f2cc4d0352312a1efcc1b183a303c6088c0313f22fea1eec3b913aa0f0a1edc5e30e790f663a8873e879f05ac21843cb84961332029c0530ada263a1e3c8ff0715076e0ed8992871f06a43b58993131e122402881a4852f059c4c94271877e280c1dc41d1906e20cc4d341cd8fce1fac13340e7931a039c4dd80e2838f096c12a41af8d2e1a7c0b841a983520a5c4c941a98ee2263a0d3c5b90c61066e075823c831f0e3c41d8994831b1a843518170831710b44cc40ef82ee1542075c271132103264cc8431085201d43cb81ba80170f1c1e5818b031a06845b6818f039a071c005819b034e06a45a68b3b169e2be40d780eb15f62be459e8b3b15962b3406485eb131903ae5698ae701de2bec57c8b3d16762b6c56e80eb0c46263a077caf515c62bcc5848b1d01de2cca0e3c1c7160607440818b18839b074408181cd163a2cd40058b4e87970e845cb43c797522e620f0c3a1172906860f083c703962cd40d081cd163d0f1e5a581cb165e2c945938b49167a277c59d41cb83422c6c58c81af0347065c57f41a1832e071c582419783960f1c1e581a103460ed40cb43cb83322b421e3c39315c10ed61da898f153e15b455043b5953e014c550400798b2001c62d43b3992a001464b43b199460be465243ad875a263c6b283f31acd0eb66b288851acd0eae4c889971ba224146e943a79bfa13646fd43a39c3a061c70f41cf9c4a002471341cd838e2c240e78393034e2b920e3c1cd074606640e343a387262b8a0cccacb033226340458acc87432e2c3528b8c8737321c3cb8c8887272b6c04b8adc87232cec59e865b0cae05d21c6c17502fa05ca1c3c7d5070d0e2e4798a4311d90e262ce86f0870f1f6c0ba438591fe23c21c1c5c90aae15421bfcdb5087636da1bec997116628fc45a4379902626521bbc353069205ca1b9c16305d90dc6448889302e10dbe35c899086d7263c31a82ff06d319040ba436783f607f40b7435d847200dc07043378eba2642199c46708d22692197c0e30eb22642196c23902e600dc074432b8c2a0a1c071432588ce0d1c18f432383fa01e2190c7a90f5e05c2185c0bb131d014e029899286131054209816e8607265440c8a3f10350bfe4c78635021218c2179c81513290bbe457899685db097412a42e984be05ca173c2870e7d0906423884b02e908f611e89c704810b962cb861685c71b2436389a685c31a54376873e85bf1dac373874285bb1d6439f42db908620fc0ba42d993ca076216bcbc717b90b56607826318210b3e50f863a858f20bc5128828823304644c742c58cde265a15fc81d13290aee07f810f02e1)) (q (ReplayFast.packedGroup 6 0xeb2270c5b309c1137e2d984de84230e0c10842178706354c10b46078b66362a285c5b31b1911ee2e785d302e10a4e278847b07e20a4c28581a28c0b05a422b4603933218060b582548bfb0b5460d45fb867a10144d2447188fe059c0d2436f932211c4518836e869333641a48cda84f3303c13c8c108bef0d0401b831c8be30bc417b816e8bd72cf43238b3a848703ac33b8242826704cc09883328b771b9c16f876b14661cf227fc4ff0b7605c22f0cdbf1b4a36a22eec9910aae1d8421245d19b6a16ac6db433f8332153c5d7838c867b0cf419f89a48b931eb42e3c87510b117164c680e1138e03922e1c5650aaa03ba2e0c7410e8a177c14445bf8a1e1cf22dec445133116ee4cb893b0b5b1e1c177400b8a9e2e642d6800a8b6736042088d828a9f2d7c0758b60843726642a78992833326440cc8481043516b60d080bc88fb11f423245ab918623040ba45a9967a049459d40fd81fa03640b845a792d2223c49a45a5932205c40d7866d01f1167607a80fb03bd166e06c80d7080503c620d80f10805150e0a385428b2b190c32289a68b27288415f436b931e05d42b4836a8b23263c31f85ad0835010e01680430055163e23f8464853f16cc14f458d859a0aca1f1c3e310d626522c5c64b0c92269a048c4ed099901ee048807a801325340044589929e16e44124587978207dc5e141ad975e0eca0cbcd0b1a3e34d2081c197020606b22c2ccb91999160e5e086c5178516066da88c31b6d15fe4cc818b13fe10c22bec8390b5e20aa2bdcd971b5115e6601857797ce2fba2bac11f131d090669582411a5904de09b817280132424004448b8916264a2b9c1d1105d15c604980b48adf1f3452087ce8adb01140ea456189e626622afc7150abd023604685a301bd04d659e8b3b026a04ec0b9455f8e36269a2aecd231a7101ee03d84528ab731d40db8c7681ef03dc07681de8a7f14fc124882a8a7f289c2d8853e8aa70f441dd40f9884a03e421345519b5a36f20c7c18f02e5153e6ed848b1bb9153624f83ad030a0fec0e082a703d1152e38c81748a930efc50383ba8a8f2fbc60145458b3210622a1c1511059150600081708a7f09240ba8791105d105e20b8a25039514f64c7863f0b5e106a29dc4d7098514e62da8418857b02fc060816e836f06dc15e89948a6f241c47c88f484a709444f282528a6b02fc0608512827f242420f413d827e04f44d24533927613640ff84c68a631cf451987428a5f1a6434a81708a5b1aac35682ee882310444cc452b8352025c201452982ce115a293c6950561053e226814f05dd14963a8869b0e91148e4c887510d3a1d1a290c16f06ce052223bc5a908ed0b664c8869d05b9023e047898c83af264c16c81d68a3f1a6c47f88f68a3b0bd406085108a370a2c14889a48a331da43a682808a2f0824103816e8a2b06a439e4513881e10340b743c78d360f1a288c031032600aa283c5db08311406182830702dd13fe44a889702e113f644a84fb8f2611b224ecd931b4d083e6c38d5b041d12666988d44892f341c69044959a0e346a249ccdf19e9124665a8cc8876332d4667420b84160ec2247cc15184d120e60a8c2c88970e845ff444997d62ffa1f2cbeb18090e361c68bdc87b32e7c5dc41d383a62eca1d9cb9f17650e6e1cd849d1a390e6e1cd84991a110e6e0f2849719ed07960e283e519c1071600383b31995001e1cd81c503ca001c63e439b873632da0e2c3d9038a125461f43d9876a124c61443b58756124460b43ab8742123c60043a18742120c5f643a1871a0ed45ef438d83d60e845e441eb83a607ac5da41d383c6074c5d0435d832a0f644c84353803e00744c680bb06b90d261a987d90fc20d241c643a792ea1a1214cc9750ae1027e14c809e8747144c22542c18a2211220fac5110581055e2888156832f065c0fa41ad832e2cac0d683ab1685078e0cb81e307462cb20c1c183074d127e24f83a689f336cc6e144f79b62370a27acdb11b8113866c78da089bf363c6cf44dd9aa2085a26dcd291a7d134e6938d3e899f34a469e44bf9a4e34f225eccfd1a2912de66a8cea896b335c67544b399ae33b2258c1f1198106ae61981aa895f30d40d544ad981a307a255cc0b183d12a66068c20894b2f945fb400b80162f520facb2b03c5065e0fa8197160107d657e8b16839f38540e741e99c26073a0f0ce151c3107067098e18817b02f45de400b817a002c5df41a183822e8a05ec4a503c207d40f480bd03422daa252c1c1174d12860e08ba4839f385c0e741859c1206121d3cdf7074d0fee6f983fa8307373c0c1449f9b9a060a1c9cdcb07250eb66e48392842f358c10b42119ac20842155cd5f05560eb46b642ab855635ea24ecd05093333cc24bccdd07cb331c1d9c39b196507c664181f083db32040f641e798fe079a1d8cc7b03c90e6e00383b1076631e41cd8c8a87670ecc64c43b18762329a0d5cc470355077662181dc839331040e4420b987a0712003c4950416001c61d83e5189d001e0038c5c892b3094249cc1309232ff4247cbe909072f6c1dacbc507432ec40f5c1d31739078e5a081ac83a70eac1d081eb03c62d8c59f81d287430e845c743ab96520e8e57e8b1283332a440cc421b951e06620e7c21b039e0e8c71141cf839e38aa10dc21b07560e8c71043ab839e38a20c1c1831bc6) (ReplayFast.packedGroup 6 0x126466247399332380c2798e0486b733bc1ad8cef0fd633c21adc99506b633c239bc50f0e7d1cce5eb820117b117f65fd8c070bf907766d48d3503b91cc61ea871a8e5706a43a047298c6636b2392c4910e47123c0cc47218902264238fc3c114120efa38ec3ef01760ef238dc3ef01760f02375c5d70dd5164e1b283b884af0ba412b41e38e2a078c2c9471595f2030c57d46bb97e2300c35d47138c06334237cc6d90db605c20f1c1e3020617ac59346eb8eb21d02374c6a1089d1b860c8819304951b7e203863685db0f24176437799b20ddc66d469583923064615406380c605ca0eec66d1b2d072632981c88357194c2548c090356306c2588c2f096e07741568603097e33441c18ce709ea33ec34a84a08333194c0cc46d78ca60772257c653095d1b5632981aa838b194c0e241e58ca607922cac9370b290b864b582e08d9f031c025802a8d9b05b431789928aef224c34143df98360f7c1fb85768d93224c1e346c78c5616f40b9446f88de0df2360cbc10d962f0a35fc791106a0ada35eccd90fc2336a35dc2d518311ae66c88d968cbf11bc20e461f8b7a187a2b9c0f90cbe109a0c3c4d5030d09d613a85728d6f1d343ad89a68297052c4ca4631800a05d230fc62b0c3d052e318814a8cbb020c32e461b932a20d430d46b5933205ac317425b84c2096c4d246b3802e004412546b1891609b2357c25d02c61872356c5e503191aae4cc848904d91aa64cb88ff13211a9e4b586448ca730e41438c36817b02f45d78bb68917122c4cc455386ae154a302c64d0ca605d2205c1fb08161812352c5b901e10e06038807307011a8e04e808507010b2616482b28d2f26443a885b284db2664276826c816b176c2ef817080b3223c144893480af165c20c403b904a2914413403380ae016401d80b4804f009c01981d48d2b343c6de86939a4636b469c86890c651a463b585cb08351a3e18c8d3485c70b8c1b740f59322156407a461b8f12137207ac0f506dd06be05781ae85db0f4c4d241af835e0bb2256c76b0e7912a625684a9181e304460389f917f5156e3da88ec8a171d0428744e189b224ec31b44df81861cfa10bc21709c1079e10b84de839307240f340bd817a2f42270c50b09c10aae2858d9c83e30aac6988d4a83db07b42ad81f11985181e0f68cbe8c0707b465e42ab8556181a108cd4f04210a1e4c882870eca2632236c0b308d9151605885448ae3008c2b844ff89fe265a2b0c7e70c3514464a785610c0511c60c8847089fb1ffc27e45078db6166428342fb85f614421e7c99909da0f3a2a7c7d906ee1f842a740359b6a36dc1bf80348a53102c294400990fa0022346c50f09b2244c26341b9836e06e21ecc20b07b11a2e3da87b302e11026204840b02dd08ae11589988d13353410840e5931a00c407246878902155c07246859322155c2d946838ce2113a30dc9410dae186a2ecc3ef0789030e06185d913190e0e1c184de8d030d341a889a4872b0e5418c89948cfb21844ca403b8076013411f467b931a020c07346799a6a19b63038d49055519a63ac86548ccf008c00d82e90126094a332c8bd1b6d016602c805d047d015e02b805b047d198e34d87590cc21d221ffcbc11786160c1ff46618dca1b8c0b8465f828205d232ec0230042006c1748570872b34ac1ca8d2c824f008c0108b3d167604d4093898d0bd6263a32dc76b131d195e2d5837c884325142104337866e19563a08a390e7d0d4666c835119b519463e18cc488db0dc43c3846c869b336c1a68cd8893333645058cda841f1264107464f8b060d22325c98f10f6100a324c86110b1191639e8a2b0e89151611685448c87300c60c4593931a2c442c94571847215c2174c25d05d118ee1ab84d7099910a62148075086118e64cb867305dd18de27681ff02310e3e3fd85b708310a5e14b838e8c6b155c077403588822692017c02f006a0372319c50b1b3518c62cf81748c5f266423f84288c5b266423f84308c57110c4cc46298bce17940b84529832214a2313c5e708d5188e075841c8c431b9c30dc94f126906060c089a688d702bc055861a811f11ac4cb4047808e0452045c08b011d187e2d5800302e5186e3a8852f0e7d185630a899288d711ac51884228bd300dc2e245758bae17a42ba861a8c3b09544e7825083b3264c0ec89c103b5186e4c6803707c2039230cc75d0eb2037401b898c8c2f00dc0b94615808a184614781a48aeb175c2f185751319183e6628ce519621242070c0df00ae03821b4c63f06d117860908123134905760a6815d08ad16ce4c8867711fe10922c9c10303c616a45924315862a281418e454f82fe05d22a6c50f0e8913e605d898d0bb21d1a26ec9950b26116a10dc21b1b5e13e42f0854c8943086c2a6438387061372107c5b30706083a155c3830555082e2a784a08333156c10540078a9e156c0cc8007199d079e2ad81e6876b153c0cc83b5185907b62ad81ec8963156c25841a18a9e068205ec54f017907162a7855b03320712225c54f0332112a1d5c54f03320eaa1cdc1990ab6153c1cd41e58332153c2ad81e519e9074e0cc854f03a5182e0cc854f076a309a1c6c54f03320e320f5c54f033207aa0f1c54f0332078a081c54f0332040a1d0c54f03320e8460244a58016129224fc21b093d060e10d81828727086c1c943ad8436))) (q (q (ReplayFast.packedGroup 6 0x210e28689971276223c0ff88ff036e0bbc075804f0292092c4214845857a1522027c04f0a39210e1ea8549057a01a43554841911e1882406c2bd04c91a0e36e87510e8919c64a386710d06168c3a9816d046609523a2c73f145a1d1239cc5d70e7d1b5e60c86d68e33251c33887390aed0e2638c8388850b180c40641bf850a06fa33ac0cf0cea07a241fc5cb0fa520f60c6889306e220be4c7876b102d209e673836a8fab2c9c0f543f78e460fdc3fb435b8faa0d6a411ca2f0e8912f61ea83c285fb167c25741cf85fa12f20c2c185039d20864158a4110511ef625f87bc8fb707fc31d412d825a2cf20e4c4830fb6072209bc59b026d207e69a82108bb302ec2ec420983fe1054184824b0fe902de10480b689c71354271481d8bca0dc240dc20704d107a6368854b0de107060e081e890332cf43028b3a902f263c2dc887f0b360a62230c5a10b62118240ac53b14260a6a409ca13098520464488690901f040c1d9480d99a2202e6738774879b0d5c1e683c28fb3092c133429b86ae0a6a3cdc7d91a1519fe4a3814a847f135c044823e89c713442f0413d967a04f459d445989c61e6a1c3c38708b119ae44986e30cd619fc37448079b221272145cbe717de0f9414548059a4a34e220fc953083d200e27681ff0c6e089c30e47f797ce0eac16a87228cb308243fb44598cb2116209fc953027d1ffe26b86368ff720e4416434b89c6134408c434584b60d2c1a247f7851e09123f2c24906051ce637a86f08dab173c39c41dd83ba36e230fcdb50c3e36da2c6c94f0b4d12f61b0858c895f05d41248460851b218414641ed895e07b2258c6d503d9078636a84b0830b06140f041c1830a07021b5c36b09791e7e1b58d108eeb0dac68740bd817a1dd236bcc310dad1dce5e6877280b325ac02c471781861c5a3c5c69b0f3d0cbe143832e8d731e2c4c646918fca1ae22b8c691131d06be05581ae88db02bc236454581561512247c0210ae111c6238899282ab03ac0aa41bb8f2e06ea0ccc48f0331011e4c7811f008d1fd603e80b6800b2cf459d800502691fce1ab83d10a91196e05d865b0e851fc669c8d171a45020604081648fdf081c10485f08fbb21a4210460b8c160662398c2eb07aa1cc4507871c87af09340268254851b0f5c14683e28f071bbc34546bb9832120a10dc357043511763ee86ba868b0d1417443b58f0611720e4c3b503911f4e36887d28f7b348c3de47ed8b5e11823f0c2d707c9123e22582d5091d194e43085cd0ca51f7e2a68a2d0e6d1dde67287768fb332e43ec47dd8fb6306210dc3cd0781065e69c8ccd0d12338c10b8197043504ae59e812b16751efe59e8b3b0f7e04d2256c75308f61cda097c0b5095904b659d812d025d1d0e3ee87428fa71d4c3e987dd946a1d1a02bc05702e11f6e1fb8bfa8c1f183c0cc4005800a18120cbc777032e19b235ec9710f561f321edc76b07b50aae1558dac837f014c0df460f8e4a123a1fdccd919b61af41fd44998eee126430747d9999a1f2a145c2d51831071e14581c68faf30bc36b46c79b6a1b1c6db47d38da21d4c3a1452b8d5e14aa3e7cbcb0ee51f364778a4911d51f2e67187768f7f05fc3024345868a096a102c203040a05ba14fc6e5053d093e4f8824e8d4f1b9c35344db89b61ef669c83830d1212823dcc2d717e11ede04b82528e4b0b5c22444938e4a124a3daccbb19991ec667187771a151e9668f86788f4724ec49a463398560722097c12f1349154617582ed067a0c72250c4f50c66154425043e79b6a1d946db42fb92d6223c28f40b9809602e417d4299816a05c409bc56b01dd04c60988136850b0a642b14187850a0f9c0c347a18f3212523cfc2010e7916d60b885078b6a141a3cec4e50f37134426447998922124a3cac4d513491e4e4b5869b0dba1cfa3c7c98f10fe16e420d478d812605ca3c5c5590c820262191c17102ee0c8a1b4c36901311ce637287388f0b25c434d873e8f031364264477f84021cfa3bec3eb07920ef23bdc25b0c391de60bd83210ee3174c23d822d0d711ce62db80568e6709242cf83028e2f172c2eb87708e2b1b8c37283210cc20dc435c40ff81fe05c21f1c3e310c20ef227dc787112213ea35cc78709f5107e441841e859f1f8c167429f8b2e0a7a0a5c61b029513f63c384fc8ca71a2c2afc87910b114ee1ab853a805b05f40ba402b805a00aa1fdc7d902e90d6e38c87170abe1f5c0ba42a787f60a9a10dc73905561ae410d41ab86b61ce40d5433f8e661c5419f44a18e721282249c35b0925001e39987150ca6001a1dac7150e660ed225ec35b09790ab61ad82ac88971c54399844a87571c5439983aa87370d6c39987150ca60e6a0e9c71503a5182e38a87330c150e3638a8733071907ae38a81ea82071c5408142d78e660b5a1d0c7330e2a0e82252c7330949002e399800b17ca2fe20c2c73903090a9e39c82a68eef0d6c67c47758e662f8a3b9c73317c10dae1ad8cfa859f1eac1b54041859e106a015c0410055132e26589f509851dc64c783ef07710f0e1dd89d90785152e38b854a8b8f10041dc436b90c225c42eb85c683cb263c2e5887f0a7a0daa0e2c73306b61c540e284930e9207923b2c6c702fa16aa295c16304ba0dcc29582508ebb00dc06e475791fe1a6c4764483890607223a7c0eb0a511d2e03381728e93) (ReplayFast.packedGroup 6 0x2634180850f01e2263c1f783bd07c6265c4c687590602143c1b088e111ce1214370846506ae0d94466869b08820c4c367824b09f605ec102852906221b0c23a81710282165c3f2446d8e62263a14fc29f133111064c6830c853f03c44c7850f060200640e7881b0b8d03c64b580f084ef06a43a340f181e2101c4cc40f78602013c13240f181e2143c2ee88e711c21214180899711fe26343ac869b03fe1e7429d846d06c21b841b1846508d2119c13b848506021b84232846708d207fc29d879d132e23fc4c687590b961ae434d80f70882266213bc24b0a4205ec07584250aae09dc0b8829f08822662236c1ff04d2266213bc27708d911060ff8997131a006427084ed048e05ac30d81c706d212042a840f786021b8436a85b90ed6265c47f85cb0eb21a6c43f8177132e03dc339866f049205c4415878709de1e042dd40f7932e10941be848101ee1b3c2c84369931a172c3ac82a106d103c602783d50e620c0428785dd090a1a6c00c862d06c21b841b1824b040a119447088cd132e1b0c2908665132e25944b08485060200643a6872f0e4e17dc078887108820f3a078c48513320f3c35584ed0dbe22f43b28797043e074407882b70f6d19962fb86648d870df40758529133119964cc852902ce03ac23a846f01f205043b28249085e10c43cb885082bb057416581728c5b143c15284ed1331188e07c87648bbb143c1b282a509da26622dac5dd02e10c7e19e8333063d16762b9844c86d326343ac836880670ba4019817283bf0fe451681de8a871d642784523933205ac31644f188f61cfa202c1ef02e502161f4840480e30214038423b851e08ea25dc1a90501110645f88bd0d6d10ee220843b134901c6038842a88fb0214038847c848f13c4148824688fb26640b5842e85031d642e5828086db208c291430f851e09ba13bc7970d5509ce11685b4811f064c25d405f80be01940ec40778ea21532036c27704e605ca035c6c303a10066180850d00ee0b3c1b680771332265c03686e111fe1d641b2806b0032263c04784070d3611f418783bd0802080c2948311052e18dc14784dd843e180214bc2970e2a13e21b6c01907de263a03bc06d132e006426e8485131e014403b8999131a263c398869b11fe101c4c680b90dc20ebc1cc824b0406057429480eb06d9137600c83ef131d1166203845887730a3c42241ad835a2e62036c50d00d90e8e091840486db263411c85c5090200dc212817301060cba036c06d080e2662186c559013203ec1b7406d860201b400c898f059e014424283c307de0c3c18683b90672119406380c500d212ea036c06d13190b0e3328db480db00644c7830107aa176200cc06d06da0d940358019131a172c3ac86b9011e1b84161840713310b0e0ff850d090a0c04232879d132e06dc4cc83cf09c2021405184dd037220e412482c30b5605fc1d1844686eb06e40fa82d0862305dc2ab824b0e9e109207bc54302ea19cc2b9406d80da101c4cc406d9332023c28684ed0549006643f8999080e1cac286806d06ca265c47f869b003216e43b5808f036e013c398824b0406059c29480eb014e13b44cb84c90c5e18b426c87970c460adc41c85aa814f03dc2ce843c80db2664203872b0602143400c85b9011e0a941ee84ef11020fbc01d83d50a92030c3e081a68067020c019401983fe1cac2868301011e013c03680190352266413486e1014d01b6286806d082a203200cc72b0e62013c1ea850d03fe265c180808f036e12143ce837511fe1e2c1b183610dc2092c290846502f603ac34d831113321aac27686df09c201c41148231043e0bbc0dc860104a6224447082c3052202d43a080190eb2211c01c478b8a1a023c0ff826913311cae395840713311cae4b889970a1a0c044cc869b0e561dac2f1878b009e0f5443c85b9109e1f8c047848507b61d0437186e50eb21a2c42486e1073e0ebc125858f00ee057418885c50e2a13ec11c881690931434134472b92e2013c1ea81ff0a1a0c042f1808f13321aac31b869b04d201a41b186e1075e14842c7821f04620c4430088490e550bce17782bb05e5214627782c6909f014c028840290930a1c3ac80de908f04cc06e437586ea0db4261484589da210e0b5824c8c0313b430044358ea21be439f40a789da12140b580a7010a01c421a464397de190c319418788d2061a0d6c3d9035a1dca0d3c76b034d1e563cb882480ef01c403b8338814f05ac12a80a704dd18e604b8515123e2092053c04905d1023e047898d059e029c20389988b8f0fbc2e340a78a1a0c040db8485014e0d5c1b1836106ca1b8423286a90f2a263c4cb893b111e0bbc075852106221b3a053c50d014e0c0424283ef078601441dc80c7018a0c3419c830f00d212ec23240a7931e023c4c683010a1a1c5c3ac81b70d72265c49d88ff111e18e405347958d52023c4c68759036e172c35c89971276223c2ddc4dd0c72092225dc19102dd029e0ff81b70fce092426e837501222662047c08f080e2662047c04f036e023c1b183610d52265c49d888f05de03ac290408f836e265c49d888f11fe0bbc4cb80eb127606dc447808f09760f54180850d0bb2263c2f1896d090a07fc0a485bb014e0af403486aa814f0f141f683e913320f3c276816b0122029c21d81c70f2912ee1ea88430a1a01b425d84151089)) (q (ReplayFast.packedGroup 6 0x692225c44b05aa120a20bc417131d14e640085388b8718fc41c87ec88e706a41478473131d04e609481390de10b7634d82dc885b0cbc39f430f946610b2025c9930326012c18745c1931e21fc0d344618a960924230817480ef1a6c3b586d100ed16ee4c785b910f21dac2f1841a805b160c016831287b725c41ed459584021b74133451f86e2147a2c8c79100750b6e16d8003031d13c64b584f080c7018c0b0817284fb09f4310402b860e00aa2b3c9970cee23fc0a74251812e16e412845558aaa159c077458d8032264201fc03f04a5093e05d85c4849b093c1264587929e15422b2c7a91021157e40984c68aa31f9c44787a28a5b2644297842489e713cc4cc451581a603442d48819131d0bf606980cd01a20bf2283c0bd03422e620dec98d007a06f2281c6d90ce10e86448883c85171b4c38c41c983920a2a186c30d13210dee203837a871b06341d04369871a0da2202c38d0809081e103899489ff035433a445d8186196a1afc87508b90c3e1878992863f0c7c4cc41a7834e263a154c2a9098101fe1af807e83bf077c4c7404f8ec6013a27dc50f09bd07f60fe87f489df1fa436a44e78fd2141a0c7c18f1a55137628682f50799132e00f801b062513160128021062512ee4178170890b06a43b5824c890300f406f42b98572265223ac69b08690846347821088df05fc16d446d92721652031c1db0052018a07fc11101fd1196102853a8867266421989e9085d1176440887f06161c7a22ac1a9051e17044c7437b8a1a13b43ed418f9a5a0e540c742b985720dea1c0c6a3070210ba0f9c1f303390b2e0b981f7033909660ff81c680bb0b2c4cc405580ba015412c402983b600a40d244418e8228dc39e442187a21c6a092c403024a18f205bc88f0ead01fe03f80b6883f266428982cb85961aaa209c4d9127a132a205c69b13210ad615a82c8880b0da4319434f812e08cc37886f704a50d1e0fb81d4868b0a3c288425d84ba097c1a28347069e05ca1fec16b051e096214bc993090a014414b43df97de17f460483de83df07bc4c943c9850e080439f43a186420a621b4c1e304162edc3e78bf107421174145436791fe23b20e4c3ab03910cf65fd860a867721fc2d78830864f263c59385a903a50c7e203862e86370f1c4c8431397822f0c4c98587080905a60b7836702d2095216bc85f08410a2e0f1820b176e1f3c1d982d705162f9c1d582d509050c064038dba80330c0400c424789da13120e7c7e30abd061e3ac873882bb175c16c4133932e188c1be412f8f0e14b207dc25b09ce0952078c2ad097d00662868018809f240c3ee401981e200644c7828f00a207fc2428999080e05ac1368245059a023c1374019932e013c078898d03fe00642428999080e1a6c0b58247039a13b427088ff04da071c31d861b064e0da4240831b062a11a423383c90aa2096c1a584bb0c0103c6027898d132e143407d875901e21a6c0978a390e7d04be34d80fb0eb203c43a040fb890a030c2e585d7131e1c5c1f786e106c60d841de80fb080e266207dc5cb131e174c2e7846506e20c4c367877902dd02c62818186809f013c4c7850d01720144242829707aa092c2ec4085852a068a035c76b07f9013e02784071331013e00c806b01e2265c34d81ff0bb605e41ea85f7009e12144cc81cf02de059c04287e9016602ac49d86ef00b213bc214851501610216242850d02f226640e7808f08ca119c027816f0a52059c1ea85f7030e1164042826d09da091c31b815d038e087c099831f04a60fa402a85fa81630ba42884085816602c4372812e80d7121434d83d5003217dc027899701e226640e78205081601ac2f18879010a24ec19d86e70b19021603580191332102c02781cf040a121428683d50bee03c422c808502f60644294865308ca09b4123863704d2057411483af01f50cee4cc826d09da1e5c16582e90c0218e412940fb826619ea07bc2cb06760ce2042c50d009e073c102824b04d101ae00c8999009e073c10284850a1a1a6c4cb88ff07aa17dc39880f702f60644294846501d601ac49d888f09fe177c07d406b80321cc44cc804f039e081407b852901d61214286819108ca059c0bd840b0d36265c47f83d50bee061c0788459082601ac4cb84e1133101ae07d889111c60dc446c85c304da0f3c27682470c6e1e5c0ae8765043e05f4099865f0f1205d4042876b083e04bc3a086f30dfe1c0c3ad874d08aa01ac1634085838e094c18f833d00aa021207dc9990a5203ac0b3819102f6265c23782ef0f0e05c41e787650aaa159421e80fb0d96076c0d48416882726640278019039e081407b852901d605ec4cb85df016a0dc43c384e105dd102e02781cf040a14340e640f78a1a0af407b43fd8dca14c21f1c2bd07750c463cb82b685cb160c3608174855f1d4433b8426853f16840f44297851e0ff2103c5810e661742078c97112d603c44c783ef0602143c1038413082a265c20085c70b261b8412588ff02ee1b3c240846d131a1d641f182e50d36239c27d82af0849081e14f820701e21cc44c74207933203c44c78207131a0c0428788e111ce1214370846501e2263c1f780c3077a265c18986cf049605ec3b842078882265c1b08401131a1b84466869b040e0d8420080c70eb21b841b2820506220a5a103c28f0816081c26e86de8883) (q (ReplayFast.packedGroup 6 0x5b427281f28c8f06a4029826f133110f63dc843c8b6b1ee43f041f383e6075209cc677132a191c2d189470bfe08cc09c861b08c207fc30043b187621242297c9910a5e16d2323c9950c8e168c4a381388c8f19fc4ca46438f42083a307c6d301d1183648388fb11dd17c60ff85028afb1dac1eb457185d21442283c8750ce91406147884289a32fec16a860e85b70b6c6cb44c7964e1fda260c343101512f616a8642887b300c019c2d50d290086011802100360a1c3a887590066263202dc3af1a8100fe02d803e885f049c189441b9972141a1dfc20510290e861008814870b022c30680e685031a6c1404149801e145c0a4437399760ec2178c91b123e1d1214cc2f507aa0a6214dc9990856284c21742998a1a0f8a141c76b0d49095e26c866481ef122402883ef01ed078e3c68256832b06544c941ab85ea12f20bccdb5117e36da0a0c5cb05b1045e407872481d3202c36a87491999011e4c783ef008d02a61b38996813b1a742804087813a021a050c1e30ee62ebc1d9407d91020a0c50783bc80f708bc11b80de80f3264c17a89910d3617c417b824b03fa263c43f807d0082143c4cc84ed0fde0bc415e807b02f20be41ea816b132e196c1e386c9082222441b883a1085202d414c856b0a5605cc343813b087901064c882f500821a3c4cb404185e20af43f782f50d3626642768da50be20bdc125807b02f237141758cc505f20f546f884c709820e144cb8d9109b2104424588ff078e264c4b8816b077e220402082f704960f5417882bd05ea266427687ef098210444cb83c712e20efc440869b132623fc26385f10ea219dc33e807900fa07f41178227012e263c06f80e90b96191c2b8871d083501065f382d500f201f40fe829b0896345c04b898f164a265468084b506321c5c5f787210cde053c22680a10e5e1c9c396832f0082149c08b860481430c6425a898f1a2e0b5444089711a82264c0b5899711fe13646c8869b09da19f4177814f089a32c405084bb0ed619ac37181e50a4e171438886fd01f215cc326857d101212ba050c67d09aa13440058993038e0dcc38f82191846109c30081410152079434085c50356028401a4721931e25c46a0838d097605c4390859b19620dca38fc98f01be03a42e5864700810dce00581a904aa0dcc611821906ee03a40d580270d8d1c760d48600870b13044cb841107091c6e34d86968b8f171c0a4466d8fc20b5434a42db8cda0b6c69a4719931e2c942f581d28e2f2e64081471597320db2381c5af0ff51bfe4ca894708b50abe15789908def0f942fe40878312021c1d1467189da07fc33846f390fe00ea1adc35b0a951b5e5fd82d518061b5a081c1030ee62ebc407462f894a18ba365c3d907ca12a42fe86ca8dab33a43ba460799d21e7a1b5cce906d512ce30384b28da7181c66946038c0612ca283c60319a5112e2838bf28893141c5fa400b8a0e002a05ec0bd17e50f9605e8bf487b302f4005433f867e0f921b6c33f08910da619f8bf083c7078c1ec420b83c6082a081c10307b106960d2899283f302ac0fc430d86d2112a0e4c19506d900be017898c829b0da40e440c7861a2632062c191029902060628080808301044c7402b818e00aa367ccb1035911ae2e9846a8c5f12a431746cb8fae12c2317c62f096106b60d6850683c32fec16a84aa835b002c0d68bf30952308c0f041af8f5e06ba361c10304151a8e1b883c68d1f25ac44783c6835f15ac0d741ad97ce308c0f0868f0d4606b408181e3164e2c443b5883e8d632fec16a81ca8d472fec00582d509551a3e0058bf509510fde3b5883e86b3141c5f3800b17e612a2187c30f13210cf61d5833c81030d64040410990720424410421b85d6086a1fac3d505ea0ef214ac2b902dd068e14a83f503450cf61fb833c87e70bd4132412b824e04ac1f983908d07019c11e456d9276265a22bc1a90a6107de358899282b7264c0fb815a882b1a6c4b5868282b7264c147856c829b05340ad841508ad19f601e8424849f093c4c6462b9b6a36dc460862b005a264224cc4990f9504a6094814106f919d63d587fd06ae19f442c467189ae13362868407099912463e587770e92124231dc63b132919a64ca863b04090b364cc82cd0d55197e1ed898e88a71a6c32f443d80fa114c0fe809703bd0c3e187843c8ccb24f42af43db8cc20f6a32fc5d70cd1196e245847f0f99194e4c888ff0339130e1b287e709851926276850f03fe0a6a31fc40711d918f6203852c8c770f8415c46398eb22642319c3d505d61c72317c3df0fad18b6276863a867720e419d446f8a2e099a0c7c46f031d188e4c8855706dd00a64c98999079e09b403a80288c430f441f144b589ae265c2b28994896712cc25a874919a10ece0f183b28c2316e443f863c89ff1d4c2d1894709fd049643f81248a03264c0b5861080e305ac03843dd8a020f72305c7e30c9112165db87ce805f00bc01b831487f31dac3a141cb980e306a05bc37106cd00b6360802c80c725ac05b404d931e072c1fc8097090900a60b580290c0221140268062834b05ac02981a504de1f322fcc9610ebe1f722eec96b1081171e07584248b8717fc2fc83028a5b13b4154448d8b3e170a241c4eb034712340d141f9932223fc2ab852c83e707cc4d281f903390ae64ca808909ae0ae20d2c0530916) (ReplayFast.packedGroup 6 0x1a3c34d875110061d144c74149807604342b2899909da05ac4c8868f0d361a5c01e88ff0cee143c02f81490322080436c86db0e761cd408c852f07aa089c4018237045e094c4c780dd012e04920c8c03b13320434287805f0292251c0b589910d1e19dc3a881c9112606420e4c03b13320434287805f02921594276816b13221a3c0ff8637044e200c1298601131e025c0d4887f016a100a0dac947133205ac4c8868f0cee1d440c8c80309ba263c43f807c829325944b0894713221a3c34d8697007a23fc3a8867701f21b4422e829f09ba251c33b88d311be15bc1ad86f10c6e0f542d1807a821b00ec4cc89910d1e1ffc4ca40f59332264401d868f0ffd023601d8991078e224436487510da2117447f86770d3603e434b83d5128e1b4401e807b036a130c04681e90f1220d437f408d807a023407e82e68077143401d8999080d01f64c785a10b5e1bc408681de807726443a8803b131e01f42c6887f09ce251c4cc847f04da1e5c07a82010db20734381832109ba236402f87c881eb01f44a389910cee23fc4cc847f079e1d4434d826d0f2e00ec4c7887f01ea1fac381874511c2137207ac0f909da07fc15281cd0e8a0bc419d89210cad03b63c488c1083901f64ca83570ce2266202fc0f501d9015643a807c807702e421f89471332101c01d87eb06c21b8412585170292017c2ee82350dbd00ee4cc840708fe09b44c8875102d613b421483cf07aa10fc00c859506be06ac02a8191039200ec14a443f887e2662219c4f30f2a10ca21fc99506ae19c214fc0d3053d10e621f8439026906061618179030200d2209c16b0cb10f8e4cc8513059a05ba1f0c971131e178c23a899086bb26544c8875703fe104426b824680ff0a3c276816b12e21f3424589910ea223fc3ab82af08222244449815b079e10a4314877f0c3a0f5c3a5406f93221b441f1405f933211fc203828f0051015643a8797051e13b40b58991017211fc3d5861500be0d740b987c902fa236402a89910ea2101c28b806f0826137202ac0550cb900ee386870b1332101c23f826d0f2e00ec03f42959332101c23f84ed02d610a41e781ff13221a7414784ed02d611fc30e83d700ce23fc0b9815b055d08862f1876f12ce110203fc0b9132a01fc4ca83e104420a520d3c98f0bc6069a250c76d001112662b486410c210a2e2e78544831b1d4c2d184ef0aca063439f8645051611ea248c79703ed068e28484eb034511ae34c8634887f04d421f813c83c3002c0f041b3858605e40d981be88c336d46db8581088a0012109c5830d82084a228c2c302f2269a1f1c75112e21e14313881d078d0e9e65d8ccd09310e266088263181d0096012802306ed0b5e06680cf07f5035606980d507f509ae00d801d06ed091665881f2842718c4189420d932a080c110866881db07fc07641b5842608340da41bf9b6a36dc16185d1037b22fc2c541398d1237c4250412f92e21d5447e82d681db06fc076899913221d4433b88ff0d3616cc07c842701ae06f42b183a70272139c09783710db209ac08984508273287c4c8869b0ea219dc4c688ff0cfa03e41ea8245027204bc335807b0b8a157c1b286bf0c0a11821a7c3d5049601020dfc9910ea219dc47f869b01f206fa0d8c75112e21b6c2cc81b1069e14920dfc1bf08490a0e141898e8553131400240ed855203b41c442a9855226443a8869b0b6606fe06b81bf03790aa64cc899505520d5c4c683e10c5a0f36206840f00810aa64ca89990f5626444b884ed032e0aa43ab43898e362642154c4150c7909be2358c02848b1b4422e41978822223c154415d997212dc1568713098212fc6918196827325ac4478560825f15940ae40f583fe04e42e5898f051e03d44cb85cf0ba60dc4097893d0da21d4c4c884dd0cee0e2209cc12f01661f4a07ac997025e1b444cc875313221a6c33b86530b6603d43428815132a04e42d18947045a1bc437e8576825f04bc2e5899909da263c1478245132a265c2e785d306e2159423d818d0be109164cc812f0bae172c4c7816b09da0a3c1e682f70fde091428987da825f12441378997128e1b6c36c875313221a6c47f86770b661a14157852f06e204ba137c4910dba1d4c059826f133220544ca404180820f8a26ec99713221a6c47f86770ace1672248c75301661d0a08bc9911732160c08b44718922342a21ecbfb087911ae1b48b9888bf1b0c37b8b9906d21b5a137c2010e8502ce02981a90166080436e845f133211c4137819308c7101c28687d888bf265c05986db0e6a0f0a1e9c5d30b9e0dc210dcd03101506763e5860682830fbc10d40b3932e0f4c0598999132a168c0d4875313221a6c47f8677051603d42d98685033a08b409c40b3932e05044cc899101661a3c32443d3932e06a43a983d3132a26644c889470b4619dc11981ff0c010f4e1e9896b0c9226621e9c997028202ce4c883c3015602cc2e78474810b13a41f880848787264447f8677078e1b24448852e86bb1eac4b8869b034a2662112c583072107ce65c860e81d332c438980e9006632e20aec56b04e50506286814112d60574370845f044a0a920aec053035209bc4cc414183521d4c029864713da0654231815d02820d744c8846b131e030c2e786e109ba0f0c138877d132a0f4c1f885a3132e19dc47f83710aca14bc145826b0be2))))) (q (q (q (ReplayFast.packedGroup 6 0x6c633c82ab09ee03dc0c280ed075a36440d8427d931e1dac2e5827d08da1e3a17bc5cb07f103664b880d8844b2c3c592871483df26342e587590d7101b6135806d0d0107765f38bfb05aa0772069cb0f05ce049c5f38b0f173202845f789910cda07bc069821283df2f9c5878b9901422fbc4c8898d05ce089433641dd83ba1c8a0b0c16103dd0bbe3b586a685cf2f9c5cc807b05bb0b5434a42db8eb21a6c32a41ef83de0752166c96b05b90a9e05e810c850b0a1409c429f961e1c644c6418f8e6605d20a1c6790362365c0f88da9031e050c1358642852b1f5c12283890d290a2e1d38d0a84ef2f9c315872505aa1c8a0e2ccb1038909ce6d284f684a717543054237931e2c9c2d4807a846b07cc09c422f8b8a19ec30b4221973202820fdcdc5075907e64cb88910b5907c61c9818283bb1c942178714831f0f9c0c781dc83d336442bd41df86221b320c1c0f5030507661d381bd9a2e09142ae8689042e342c0de4029891600a2054c411015107261c18d0b02b106fe4cc816b09da0f3c214874a837b36440accd171b4a347c0a086890e5213dc0d88158836b12540a441b19b4a26646de8dbf1b6a36dc2c08da9088a0b6a01dc03b132d065e385870d104904fe3b6813e808f263c05d804683231b140ec418d81da06120acc0f702b1060e07681c082bb040c5cc4139897e15741c1813882b307041d680ec82a732c430141499a6a07c20a1c49d1b7505066928d3a825f348c2694125894a12aa086c3d90951002e00584a881fb129425440f79be2127a07acdf1030503b66f882a681bb022c20c40db83f6171a06cc5d70a0d02be05781f881af1b6c14540c58522120a042c5090109023617580f680ff174c235407d8406031203dc33f01420da203bc433086101be3b585cb0931019e0d4857c80bf1c44387882080ab0ab4267403b80aa00ec4c888ff0d360abc34b875113321224037805f0a1e019c3f1812f01ea080436c86db0da21a2c3ab87cd00fe13b40b5841111220dc40a9898f04da18a406b887904421e5c285804d0286189403d406780be01544cc8489132223fc34d82af0ea201dc276816b00fa10444488893079e0174398898f03fe02d4033850a80fb00ec02f850f00de251c02a89910d361a5c47f86770ea20d9c06d8731131e04343ef407b83a220b203bc05f00aa264403b8731131d017e03789471332264434d8697007a23fc3a8867709da017c4b8807d0822223c44888930c521dfc0d884c904ce14bc1d7839900f501f601d805f12e2264434d88ff0ab60d9c42a87b30869017e4cc803b01b234040378319128e01542448da513221a6c34b88ff0ea219dc07c8b991b8a350407e805f0822223c448889301ba0f3c136805d1be2023468b8bfb19621e5c3f586cf06861cc44c78b2509ce09cc081852f01b62c443e68d9101da00b43df8baf061a117c25981f302ba0ab4691865109b61c0c2e8405f81fa01bc4a3803b13221a6c34b88ff0cee0d9c06d810d13221d4433b869b00aa01bc07e873107aa0bac02f894709be01f41de410d8df21e1c17740fd9a82266401d84ed00be0364680806f0632251c02a84891b4a264434d88ff0ea219dc07c8b99034237144b0896b12ca37c407e808d06c2345c08684111122224c1e7805d19621b3c398898f164a139c13980b5020614bc0bb83e50bfa2c4428b84c91b2203b401687bf06d207ac36b8603055a04946118735087a105c0f981bf0f79049611382770c010436037896512c2266402f894700aa12244c8869b11fe0abc3a886770e62263c086873b0e6a105c0928535079e0df426e81590379049639a873b05d60f544c88751077a220417f84dc821b015401d89910cee266403782eb07aa1cc407e805f128e01f41de8535036901f64c88751110201f426e408d80aa02341ea854881fb01bc4a38055132223fc3a886770d3603e414f84dd01bb26443a886d108ba1a6c34b889111260f5439882eb131e0ef42dc876b04e622042cd406f80aa2664244803b132223fc34d82af132a0364287806f09da05ac06e80f504021b6436d868b0eae104444883cf00ba18a4033844081bb265401d80d90a1e0d5c4cc89910d361a5c3a880fd018613ec3c986db078e03741b840fd932a00ec06c850f06ae266402a89910d361a5c3a880fd0dba1b6c1e380dd06e103f63ef8141131d019e0d483d70c02019c0b98049068d03d6287869b0ea21cdc31388550bca0dc43ab40dd81b60d72037c03b01b20d5c02a899100ee263c175806f0841036601d835707a2266402a89910d3623fc27680d901ba07fc0cb82eb06ce156c2ec87b307c103761ab805513221d443f980c30f26023206cc35712d625c43f9808d9332030429a82cd08dd015601d8991011a10441e389710a1e23fc3a886770d3603e44cc8535081a103c50980d9128e159426e85a1053e0f5402f816b079a01e41a784b900aa05dc37c82330c3a01f206cc03b011a266429a899108220f1c4b8850f132a154c206868f05ee0efa046c99100761a3c34d8697007a26640b584ed021a15940a480d9132200ec0a486c9021a15944a3869b0d2e19dc3a886d101ea023439b854d01fa1bec378408d8da2063404640d98322080436d86f902320f0c06c80d707aa089c4018237045e094c300898f01ba025c0d48124832326640b589910076) (ReplayFast.packedGroup 6 0x14da063c133133204e44cb898d0a1e031c4c8413983fe2052099c98d0056263c4ca89970aca04b44c8412b83da054a089c7d70c5e054a03dcb9900f504264cc89930826044a015c02b133204241ab86708213265c084868f1321044e4cc804b13260a5c1f1410f84ae1372084c02b06ae00ac4cc810909ae07fc2af40b38a1a1a6c28786c9078e2244256847b0db61be42208321016601fa084c991132e143c01589990a1a034e34d88ff071610443ff40c785b60f4c1e3409b9b4a36646d48dbf060207c204cc09b0b0d01be0c789948057265c4c9898d005626444ca8565027e26344c88995025623fc34d875902260d841b1806f1b8a2384370899908fe101c0b5804b0a421854075813309da148a037c98d005626440958baf161e044c5cc83b306c60d94611820b04420f945f383df0fae18bc3ac8d0100de26542b288ff12c225ac287898d059e350404684ef0632345c34d87591a02266410086e30e7619841908323018e05dc2ab807f0c462c9c28980990542034c0a284b3055a12fc08784f3021214fc1fd87c5196233140c6410f932a0c646808da50992364426c814b10ce32c4228823480df0bdc59380d309660ab44c6802b132226540958baf161e2e641d98c230eb20bdc59380d312c225ac28782cf1a82023418c8d170d3634046d28d91021e0fbc175806f10ce0a3465884f903e61d9c228813880df2e644c68995059e3504658806e821f265418c8d01198a32c4087413f8da226542d18759128e19dc37884ff11fe13bc34d86970d0a16941b881710a960924158878906f21bd42f987d2825b1d642e581af0cc20fe2089c12b12d6143c4cc8113080e13b4152411398462c3c105898d005626444ca812b175e08841f28be707be1f5c317896b0a1e0b3c6a083190eb234044cc8dc5025a103420784011b2209c41f78cc502a60ab409f802b132a04ac2b2850f133204b4207840d080225ac100866102ee044a09fc2f7164e2e641d980d31962043a096c9990256143c4b584ed054904ae4cb8995005626442b288ff131a0b3c277869b0eb20b6c2e980c308f60dc435186610cd619bc158850d05ea191437a87050e0e03e421282490bde17b441084af0b2622042c841138abe099c28984ed02ca025411183fc80df345c4ca83191a022c3c050820b07ca2f9c31783df0fae180c15684bf0706265c6d28cb903e604e40ac8db51b6e18ac68588c10762265c587898d0b02081c1c8806f098d043e68b81f3099e36940c6830d02710296419886f10ce0e1a046c965027d014630f80cd040d00ae046899913260a3c0ff860104c2098c68b8bfb161e082c5f380bd05aa072c15384ed0cce265c0288cc5132a0c646808da5131a0b3c6a089910056143c284850d0a0a308c6e2868f0fae07b40a98d91055a12fc1c18b9901422fbc6018695048a15743448729036213dc68f81831a1636f41d3837f0c3e09dc09681a2805701444c98999011a265c27681ff0cce0a3c300898d132a0b3c4c88d4104c6345c3578bfb161e082c5f380bd05aa072c1538cc5063234046d28b9901422fbc60186d703da054c15684bf0056101c6c88dc50d1e308c34a8245037a0e9c09c82770b02187c09581a28057264c4cc808d1a2e265418c8d0100a22fec587820b17ce02f416a81cb054e13b42098997131a0b3c0ff866702d60a3c3008991173202845f786d703da054c15684bf11fe1a6c3ac8d410aca098c12680970d5e0ddc6628da509c2073430d802b131a1d644cc816b12d61a3c23f81bf014a1bb423d8194814b1a3c23f869b131a1d640b584f10cde056c329402b84ce04641b08d91043e00ac5fd8b0f041602f416a81cb173202845f786d7133213b40ff86af082605dc05285211b8902965878b9901422fbc601898d0eb202bc0d78673164e04ac1b68c230d761c8c0ec402b822602941b0899908fe1b84290802b037d02966e280a51126043c07c8653089a109409485730492170c17e40a5931a1d644ca83191a0211ec0b880c70b2e0294658828482271a6c3ac899500ae186c47f899511260b14089844d0b3e15ca089c8ff132a224c16282b101f2194c21281130492170c25741a3891a1f520b0c22d00ad029630d89951b6e16041038249095e116c2ff88a50849015e23d8056811b07fc4cc8993051e18044c689950b461d4c4cb89470aca264419d86770df208ca028c98d132226644c98489051e0144046809d014a05844cb40a5814a26544c88993003237144cc808d161e082c5cc80a107ca04342fe898d063213b45fd8d0117ce265c0ff82d50cce2fbc18982cf0d1e1b5c6018d4103da36445d783b318460b743928723196212cc0f98cb907620ab426781c8814b141428789951322264c00c89990912014404e808d03460a3c0b583ef131a1d64276899703fe1abc33381e304b223fc30e85650d920f1c1308543082213841e781d502b6009c05282cb0c460bb42fd82bb113e08b441d845a82c305ac0ea899109da23fc33b81ff055e0f5c0b082ca832b18540ad82d9032a023c31186ef0a810d1e5878b2505cd0c8e2b28322867726443b0833a867f1e9c27e433b8d3e1a1209fc87d027d0c461ca8678831b32e466687cb037a265a0c1c0f7075a060c287818c85af0f9c36382d704f2124a186c26b05ae0f9a036c02500d90bfe6018bef02b9)) (q (ReplayFast.packedGroup 6 0x26620fec4f30fb507c608f85e8836b101c2f1898f0bae14341ea80c303fe18dc149826709c6171401881fa833f125c108404b9326178c4c7819f009602e44cb81fb1332101c1ea850d10a606d40f841fb90aa0d5c125899502f61a4431441b581e60ae20cfc5e50bce0dc44cb4091932a340418c81b48097012c04885e3131e02e44c9404b90a60d84025863a8123215c42985e50bce067c49a84d901220d5c4ca8551132d02461028999080e143404841f190a61194079899480870304021418984be020c4c7828f0126123c41d82b7045503ce4cc84070a1a012c27682a48097178c4c785d70bce215428680c31332101c0158997127606240fe81ff0122264434d83d505ea0f1427e8629051201644c9804b02f611cc28883b902de086407981d483df104431f41899276253c0c441e9932e112c38b83df0fae07cc31786031b4a345c05941d980762f9c59287170a8e064a0eac4ed080e1acc15a84cd05d2088c3ae41898dce169a087cb25021d02ce0788d910aba079c34489990e5209cc07b818501da05640c1862b08c202cc2bd4165933213b42148164827b13b4357408783120fac0434077973226644c9836d08fe04f403b41c987be044a01dc03b005504e62058138832b1f5c6628713052a202c32785b483270e2434a4043860e064c021411d8d6e1952071c083023a038a030c0610d0503d639480f482cb0ba412840f581ea15ec0b281948383207c68b8d1e837b00ec4c9419980aa20141c1868909ea1ca407b8159032b03b40c2c1c10a1e06120c6c7b506861ec20a6c88110ea0fd2068cd010fae07b40a980f1048a157434482170e4a1c8c6c880d080c734040ca8d2d0706340412289950f6a06543d880631a55034668087d7048a00b40a080cd196234044ca807500da050406882408287203c019413d826a10dc09e413f83e601b62ae86890e5213dc07b81c101da05640c1862b0af619e4392806c81670cf4059411986322012087c1d3021d045e5928b99101e045c087cb25131e1c94154871480db1c8c03640e98016088422440d78e2e1122019c5b50065031e34480c681a7265441a83b4818f085c0d1407586e611c2027c319027d00b6662828a8057013c286804f1332101c27687db009e14340278995005616344c9402b932e26540698999009e101c276802b0fd60a92015c98d1332031c0278407132a034c015898f1326264468b82cf1a8221fc18c81ef161e2c942f58bfb175e0a7c0de8b9908fe0f3c27686b500ea1e5c270820b02ba0f9408685fd18461f5c0958cc51a02369430d802d087a066465880e90f6a11c402a88050d12085c3818d1f0ba219e427a82ab1b22050a069c0c703fe264402789951332101c276802b131e2634140869b0eb2264c0d482f10d6a21143cb80970de502ce33c806d86e611c468f406390960502027c99703fe263402787530056263c2e5899913220cec34d806303521d0c28586d90db60dc443f83230a7a26541ab810e80c72644031804f1332031c4c9816b09da00ac4c7898d04aa211404b80b30d36089c40a8119132a104406b85030645018e027802b131e10544c8404f81a6265418c8d01161e082c4c6802b131e17ac592815d07ca031c2fe8c230fae0d1c5fd8baf17ce089416a872302961b2c2598993133213b40b5825903fe172c0318d411b4a26445cc87590d3607240c6850f0a0a14242858d91009e06a43b7876900ce09540c0826300da1234405821300aa001c1c187b1029906360e480d3132a00ac4c7899103de0c646808b0f041626342f58b2502ba0f9406385fd18461f5c1a386cb0966172c0318d411b4a36440c681a910fe091429e80550ba20e0c27a80f7038203b40ac87290d12345c2ae418d818e26640e48d9117322644069899506323404587820b131a00ac4c785eb164a05741f285fd18461f5c1a38bfb175e2f9c11282d50e46052c36584b303fe018c6a0899302d613b46d2825507ae057c1318377091a202c30f821300aa001c0c6414d89ea20140a641c98d1e2642069c1c90a1e26644c8868f01a507264cc899103fe1a3c40a4063931a0754015898f10f226340e4850f00c607fc4cb85cd1332135c33a824708220f1c4c841d5859e26520e5c69b0dd507260318999131a00ac4c785cd09da21e44b887ab0cea182c14e899480c7265c4c6802b131e1734031899080131dbc004406385c20b343c18062837b057413740c7818e00ac4c7898d0ed60a044c841659b7205920d8c97108a506361c187b109ea20140c641958296202c2ae8689042e1ed43d88d1f0cf20aac27b80f7032a07020d1c2ab09ee03dc0c2819581da07a40c1414d81ee1a240a68184831f32c43cd40c7831e031c2868999131a00ac4c789910ed6172c3ac869b07421d1a0c7c995132200ac4c7898d0ed6172c3ac869b0e8e1b8c3728323132d063607b868903820536394815901d9050668f81410d121ca413980f7038203b40ac81830c3e0c442bd4007829a0cf465d8006830736fc0fd41659b7e0e4a07acdbd01e905666de81fa829732ec36940f79b8a03da097c827025d051641384be827f0dac2674139850e1cfa099c481131901061ea80408153101c0544085890e0212063c0c7131a265c015898f0b9617042b584a10ed625ac37385b910fe223c17782df0d420a8c13e85390642) (ReplayFast.packedGroup 6 0x1f6000824680ef00041a5406980021ffa02cc0010c6d012e000829c80730004133402980021322001c1bd17ce32c42868c230052000c0258999080e20541a5826706c2265c6c88039000614344cc840709da099c05882f507aa02ec149805901c6264a02cc3bd132605ac29180810146009a01cc0391a82038c4c940399a2e0c640d68b99034202f435887d702a634040788bfb164a040c2a382950aba079c6d280b10d121ca427b8993131e2664276840704ce07345fd8cc502d6148c18f847f038e1e5c064870305a6027c02c8291108a0f5c01c40599b4a1ca416a8b99164a040c2a386950b0a263c4cc84ed080e073418c8d170d021ec400b80f5013636dc2c0861f041e1114460801b00ce12540b281e505ae2c4403b404b8a1a265440a89988007143401482f51332101c40a834b132a01fc0e682670c6e13b41b08997132611fc040816b0a460c7c21480c908ce1e5c16882b70582022c00180590a1a00a403482b71076062432e804a80d305cc03e824b0172012c4c74059850602ec149877d00b201a2045c839132e09242d5817f088d01fe071899280d302ec1b2899901620bd403484ef0b6e1b9406e807f0102264a034c565132223fc05d83651332101c28680290d3602c417a83d5064201a405c899280d3092c0b889930dc211fc03e852902ce163c0758467066609ec03480aa8103101c28686e10b1d01fe23380e7066501a63ac80ae80b305ec12580b91325012e2ef85db0ed616e44c8869b093612d44cb80b50cc223fc1b8866f0cd6149c053824903bd01163cc809080872ebc0a1402f810a1784127402990fe0c2c0a64001800226443478996804f0fac3bd40179a2e0c643d2401187aa08ba000c0011331003e0078011060e1882004c1bd0055000627684070a1a0024000858d132500263ed89948003264c000802b132221d41bd899512da012c17a869b0ff207fc2768407132e23fc35a8797002e011428c87ab111e002447b81cf120e217c42d8274802f1b9c0cb8530800301a40ff816b08fe13b4203850d00560dec4ca87e7005200540008011002e0c1435982b307960b242b683dd0f2e265c44083d507e606ac4c880c3131e1624017896b03fe05ac23f891f02720b3422b86010ae2009c0ea402f80b220942b581af04a2013410c81d502760592014c02f06f626543f381ff02d611fc27684070a1a00344c8808f0d3625ac4cb893b0aca177417d81f71212241c0148523085203243cb828f08aa0b444c7874d0eb6055c0e88043058e05ec48f807e805f0dec4ca802b00d207fc0b5847f09da101c28683d513221a6c006896b0f5e1ea44cb82890132148c21480c90aa20b440ab804302f6003c29485430102097c0df8215043a00ba040c34502d2263c03fc0b508ad010e015803b03fe0a6412584a700860184174815504790036015800d002602fc1f9406989da101c28687db08fe13b420386b508fa01a41ba81ba808b263c147804502be26642764045932e263c02289971322012c071896d131e0a3c05d87f90d3217241ea899908fe05ac03f896d051e26640b5847f0f5a05dc43a825303e2078c276823b02d901fe4ca80890116038c4cc8177132a0204204808902d611fc3d689910d32012c4b6828f07020d5404781a500fe03bc01e80fa811708e40f186870656056c1b74045808a022c23f899881170a3c4cc84ed017205ac11d816d03c501164c780bb01c625b44c8811f008a04541cb899908fe027447f809501122654045818703e102564c7811f0176011408d80950086038c3fc8999081211fc4c8809d022a0e5c4b68875009603fc4c7811f0176011408d809500860cac39f8289000203cc0b7861301b503fe42c87a7051210b207dc293062e093c23384690242048c07d89a481cb2654106853a81c72664071850d080e13b415240e393220d5c4ca801910ea0d841d783990ffa012c4cb8999080e11fc47f89710cea1eac088850d0dc20ea4203858f08ce1eac4b88875009619d44c8869b01ca0d5c4ca8361075e0e643fe80ff040a092c22c817b01c60214083898e822305ac0ff84ed0c6e09b421480c90f2e0b440fa81b9022213b40ff807d0a5208a4118802f045e00fc0b9411188c602e428e8031131e014c2e283150e061f4401f854e820f01ac25d40ff82ee02e432f40e392e20cdc43a87ab10b211fc20380b102f601f40b3852901d602ac0b8866107b60e3c4c785e1070902ae4c880ab0aaa12ec0f880e30bc205cc2e28429007a13cc18781910a7d03961ab89950aca265a025c5e30095022e19f82888097012c4c789970a1a179c0838999080e13b43ed899509c2022c41d865d01ca030c1ea85d7009607c417a85e7020e08040db8787051205c43308111027a06d4192817281cb0dc44ca89970bce012c4298855109a264434888ff05e5022e4cc8997080e1434025898f09da1f6c4ca84e107aa0bd42eb85e70402214c42680c306060afc04581b70f0e0a2407f866104d206d409e81fb064a08e4072416d881210a2079c1f1131d039e2f0827b01cd012e2f385e5132e0dc442a85e51322215c2f3851f091623fc34d804b0bc6263c0fe82070bae13cc42980c301e608244cc83d502f619bc227824b06fa05b40188429086217142228238841315943144207932602e410441fd8a1a012c4ca81fd080e))) (q (q (ReplayFast.packedGroup 6 0x369404a405b86321fc2027cd17009d006608f803712e2264c4c8869b00b600644ca80890aea186432a810880b700f4167824e80a3028431c8b108017002c07481e101ae2c441fb8b26809f05140978319043501365fd84bc807b265c4ca8991007a01061e38999082201a201ec08b1331007e0f980a2803b1a4c06d400792e21eac02e899300a201344cc89971122104400f805909aa25c43d5887b008234046c881ff00ee13b401e8da513221a6c5cc8c2305d2029c0b5801d0cb61af42188baf1212014c3a0873d03961d6c3a68b11000e19843808136800f00245f381a1017a2c9438b83df0fae18bc407816b09da0b540ff8bfb0c02096400a81d90522070c340814b096610e40c08bc11016001c02787b1038a046402d405d932a01044cc405b833e079c06e405383521dac300403d93221a6c026801f00a210440ff8971133213b44cb8891112600f44c9899902c601344cb84ed13221a6c00f8051082221ec3d581ff12e2007432d843100ca076c0eb81a908ae014c02e403d82e6264c053816b0d7a019c3a0873d050e1d6c3a6805b007a0e3408280cc80bb192c380852a80b7020c02d80d9075e0e6406f405b83fe00e41ce83b7059e0382028c993132e0142020c1ff09ae0d5c03e804101522642028c971014e0f1c4c8404d92e2264c053804d0f5625c40228996809b265c1e38990808b10444cc84ed02d610a432d869b132100ee4cc84ed091201c200fc999131e264c00ec7ab09da0ba40ff897102d60a3c1fe80a704aa025c04688750076135c4ca87e310b2216c00e801f132100ee4cb805908220c6a00fc69b0c1a047200ec83712962082000c00903fe0b545f38045003e0074015813504d6132c43a89710f56331400183d51846265c6c88baf017226646d280010d362642000c7cd121226445cc80a9034201a424289951a020f7c0e483190fc60b3c01d87d710b22c44658898f164a217c19e81d3080a1c4c2c28195005a1e640278119092e079c0cf80010e52052406d839b036616ec5fd404592e20a1c02087410caa06a44c98991132e25c41e487ab11fe26640f7860104320162020c69b132100ee1678352805300ac4cc803b03fe13b401484d5004e01740b5857f0d560cc40628439019e13646c88997010234040e68da517f62f9c16a81250632345c6118b99034202f435887d703da010427681ff027a187405d821900b5010659281030a8e1a5425980f1008a2e6459281030a8e1a544c7887f13221a6c18c8d170f5625c416785e30d7a32c442c8b1112121f1c0f9885f175e045c026855d0e4606cc0f380750082036a022cd410706011458880e50c36014406d87290d1209142ae40459a2e0c6401d8be7034202f43588bfb05aa04943eb81ed0206151c34a84b301e236441c1899703d632c404d404183821ca2013c1ff133213b401484d502d6071c01580e307aa010409e86670c3a021405d8219044609741968429010e11e40c58027134a01cc1d14041819e00ec4cc8997184607fc0e684ed005213646c880811a0205ac6d28bfb17ce0b5409283191a2e2c9436180bd0d621f5c09580f100822c9468083191a2e0b3c072861b1a820e0c02880db0e521a242ae82450d2a151c38b4041962203b42ae80411332308c66281ff010234045fd83190382011406a87b1196203ba022c999132e07fc0408d0109da0c6434481c11a821eac4b88cb1008a1a6c4c84045964a263c4cc816b00562fec32d8baf085207643df80eb00e9010639481e716222f9c4c789971b220b545fd80db09ee36d46db8581019202442228183069215ec5d78c23164a05742a38695198a340468b80410e4600b468f804481df07642c240ed80762f9c59286c3017a1ac43eb82d517f6091434a82fe81d7074c00a4051931e16040bc82c303ca1da43b78067134e219c02840cf83fe163400140cd8fc6242448381d1092209fa058c0970b6216bc1dc898e801b00ac053850d05ea0f5400680b10776030418480ab0b1a07fc00140b186ae26540ff800300322642051c997014600aa052c0cf019a0292048c0b10121009e1f88026802300444c64041821e089200ac03b03b9004e009801506c60102001c0030055039e01d899281cb23f42fc40018002068a03cc0790055038e0ff80010f3903460c6802c8193118401540c38a6a00aa04fc69b0d921f342b280b500d60c8202dc2390c660b3c00840459962011202bc36106ae00ac15e836500b6030c068802b0176369407180c9184632c4059899717ce263c2dc817b164a265418c8d0110fe17042b28baf0d7e1f042b586610e2e1c0c02b899117320b94588880f013e16d40c940e3931e05ec5928d170056308c4ca800310fe17044c98baf01720a0c35f856b00761c5c5f3899117320f7c0898cb1132e203c38b8995063200ac6118d010aca04b40b88661162211dc0ba82e502fe00cc0ca80a281bb1ca406dc4f501220564058c0b1030903461b0802b04060af2064c991019200644c940c9932a0d5a063c99300760d6205cc99300762f9c22540b3837a00aa058c00101d9000e00080028157000407240a78002038a051c0010165027e00081e8813b00040cc409b800204fa031c00100c5026600080d080db000403640958002031a048c00101ed023e0008140811700043244081800214b203fc0010abd) (ReplayFast.packedGroup 6 0xef419a83290662159465881ad06c60c6468b8b250d862f9c05e8d411846003c276816b07be26445cc87d70c0600540968b111b4a09b421584a30a260184018831d007604d41738baf003d00560038001000a00ac61180b317ce1cc459286c3017a003c1ef87d71b222e640268015175e203a00ac007007a00045fd8d410632345c0d6860301e20e0c05982d517ce308c6d2809a801f001c000800500561cc459281031731002e07e800b17cd00164cb8c230166003c6c880070002350401e83190006340468b80b917ce00542b2801b039203c41c18da507be1f5c5d78cc5002632c4389801d00560f5461180b305aa003c34a8999000e005401e856500362f9c009862b0d8e187c1bf8033006e14540028b110032264200ec0db0e521a242ae880b004a0c4c019801d0032264200ecb1107662e6200cc007007a159400a8baf025a2c9c5cc880e800b02cc002805909aa07fc03b8015175e264c5f3802b00f60ecc1938b25173604b4017400f8166364400380011a8200f418c80031a02345c05c8be7184600542b2801b039203c41c18da507be1f5c6628013001e1b1c122855d0d121ca400c857b002e09ac0c7401b93221c5c1108b27025a2c4200cc4f70306024200ac993000a07fc0038001002600ac00a850f141e2664276805902d6265c00c89910e2e0f541e38b27164a02ec280813d0c3a042c10c822307820cb417c8044803336940038013016607fc4c9899909da0054282800500ee0064287803d0632000c6808d17018e308c05c86b10fae04ac0788be7198a00046a0804d048a157404a80170f6232c42c24019869a0d441bb851b02bd00564c98005000e009c01e400d800e00046a0805c801300f42b2898f0d36019a002c999081e01e4003803d016626644cb802b0002002428785650632030c2078265006205dc1ea83bb06ca345c1de8a351b2213b46d2841103fe0b540018d0117ce33146a080131846264c5d780b9018e26445cc8015173226442b280b305aa2f9c6118695000a003459382370e2e203c588804d006613bc33083ff02e2017c1584015802a1c5c40781c907be003c07887d70c561b1c30f809904d6145441c80b117f6018c02f8661067a0ac40324015964e0034592400f800e00f418c8d17000634040598be70002350461181c907be03c43eb8383048a0072006c10b0202140409685c4800b2e644c880b317ce308c4c78b250e2e203c0268033025a13142c18b11000a0b9a004c9970822001c1e38990800f00344c940039332264c1ab802b000e029c2868407001e02ac2c68002800f001c4c8400383fe000a003c08b0082265a000c99712e226441e386c9112218a4000802b12e226441e388910d9218a4003869b0d7a00243e387c3034e0f5400c400980121eac4b8803d0aca00042f385e50d5a02dc4c84001805600040034009801202e435882d517ce2fec0928c230fae07b44cc8993091200540248baf0056011c43d8341099636446d282eb07aa0d0c4b88013007a345c18c87e3059e2c4465885f70442180c0db86a9009a106c0278023133205ac2768259091207fc01e83ed07d20e7c1d28331003600a4299829b09aa1044010402386721e5c381861f004613441b9819d0aba079c06d8729103e347c3d88d0100822642011c3b31731008621d8422802b00ac003801480370e7c1d2807e802b179c2f2837112e221543ab899080272664276801b0026143c4cb8991002a176c2ef8371078d006e4c7809303fe097c1fe8992802b308c5cc81a10026143c0598be7017a264434d81ff04be010c285805107be1f5c0158287047e340401084d9132e23fc01e8083048607e43178759162216fc00d8d4109da049c1ca8993175e05ac1d9803f01762c9417384b31b4a012c662824500aa014c6c88997072a05f401185690ad61744330809d002a00b2029c0530c560cf40688119002e0252029cd91072a2c94011809d005a170400a404b84a221fc20187bb0f8e23ba01fc991004213644cb88ff007a097c0158083050e090c0fc875907aa0cbc099803f00d61b8c1c6401b802600ac287801b000e014c4cb401380262c9427681ff04be024c1fe8992802702cc0258c230025012e5cc81a102060f945f383df18461f5a009cda5002613b41ab804a8027004c034806f1a82006c003802a80d302cc13c806917f634045f38cb100d901be6a08971132e014e4c8869b0bce179442a80b68087014c4c940139732040c13c869500e200f409380b305ce2c44277899117322f9c0158103132e05f427681ff04be004c4c88759132e23fc34d817d007a00ac05680cb11261b8c33786e906fa10942b987090e1e1c440a381510bea053c414866306ca1a32009c1b1002601bc0cd84d90086265c2b2803c808705c40bb8513039a186c172804280df26443ac899711fe1a6c01e802b015e109407c842706e208b40b886130c1204a4069806e80e32fec073857880db364468b83951732068408183e5021a12c425980f1070609e44cb812702fa006c0f9855d011e1a2403a87290e46036c315817907ce0234036899713221a6c01e875901ca156405282e280db2c445d783aa80d336446808d17072a2e640d0810307ca043425884b301e20e0c4cb8cb1016607cc5f3806d175e203a033c3c7013e1b2446a80b5020d01960b08b1080bb)) (q (ReplayFast.packedGroup 3 0xc4c68b8b99063203c440784d10296202c02d800d002e32c403a4009932e00ac007800700020014398805703fe266406180390a1e00244c8400f932e3404007850f1962004400a899080230014175802b07aa001c0008a0f078236944cc83e90a0a14240598be70e622c946118011009a1c5a008c0b31b22001c0008d41007a00ac00283191a2e06b46118731164a1b0c5f380bd0d621f5c30180f1070607fc4c781f300b61a2439480db1b6a36dc2c0837f006a230422185bd04b609ec098804303ca004200ac0070056000400287310011003e6808993133202cc0ff802b000a0bac003800107aa1524398898f007a) (q (ReplayFast.packedGroup 1 0xa2000cc230166001c000800500561cc459286c317ce02f400486b10fae002c0f68baf0e2e01342598993001e02fc0608d0106863504009803d083e) (ReplayFast.packedGroup 0 0x31332001c01e80010012143c4c9800f0186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008090000800400000000000000800100840200004a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008090000800400000000000000800100840200004a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008090000800400000000000000800100840200004a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 58, 77, 86, 91, 100, 115, 174, 187, 204, 207, 215, 230, 235] 0x840008090000800400000000000000800100840200004a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

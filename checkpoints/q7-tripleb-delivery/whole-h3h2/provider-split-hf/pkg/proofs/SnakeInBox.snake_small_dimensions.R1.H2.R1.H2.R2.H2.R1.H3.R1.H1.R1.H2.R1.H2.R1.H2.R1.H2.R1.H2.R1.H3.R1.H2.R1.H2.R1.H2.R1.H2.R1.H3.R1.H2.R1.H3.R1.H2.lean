import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc758730c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15222414809)) (.fork (leaf 0x1161ab) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfedf625e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ca38c52865)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11b806)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1161fb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10a163) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd65a5348)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbe15c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c728e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1298a2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d81b) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10fe18268)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1141df)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe65c5250)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b45282d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1308b0)) (leaf 0x3a43c86d0d61a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbc5712e0)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12581a)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10c145) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xecdd2254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd2d9e33a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc3d802fe)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf025c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744a88d) (leaf 0x146685508))) (.fork (.fork (leaf 0x10815d) (leaf 0xdfdb836e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x111e1c436)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0xee1cc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744c821) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c124e)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1d2394628a5)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb956b236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf25dd256)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x2023c4768e9)) (.fork (leaf 0x13225c4a889) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x133836)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043f841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105603262)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e88c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12e8ac)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744d88d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1a233c668cb)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629451883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c738c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11d80a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12d82a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10e615266)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea394718c5)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d53a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd4da2246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11f88e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2dc578a7)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x113e2026a)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe3dc024e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc8589310)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x109147) (leaf 0xb8569236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf15db256)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5786f)) (.fork (leaf 0x114197) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738e3)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe9dcc252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11519b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b3364)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x116a2b)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe6dc6250)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1025fd260)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca31452865)) (.fork (leaf 0x15626c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf55e3258)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x15687c))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da394718a5)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4561234)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeddd4254)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x132834)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc4d82302)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62d459893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1358ba)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1005f93f0)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239452865)) (.fork (leaf 0x15623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba56d236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2bc53827) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12c8a8)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc56891) (leaf 0x1558fa))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10ce12266)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639471863)) (.fork (leaf 0x2022043c841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb255d2b8)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd1d9c336)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc357f23c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b45582b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef25c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11161b434)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1662ac51883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc838e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150870))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbf57723a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf75e725a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b1360)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x15787e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x134838)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10f1fb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12b826)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x109e0c264)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12222408809)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12f8ae)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11462126a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc7d8830e)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x1da2b4558a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfedf63ea)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x101147) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf0dda256)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124818)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee19c2b847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d418)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe95cb252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d239454869)) (.fork (leaf 0x1a62cc49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x122814)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5582f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110619268)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1151df)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c678c7)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe65c5388)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x101dfc260)) (leaf 0x1181d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea39462865)) (.fork (leaf 0x19623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf4de2258)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10d613424)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11a804)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xed5d3254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x123816)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x152874))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc4581300)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf03de)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x144858))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b924c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13583a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x128820)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d239462865)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12c828)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd8daa248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043e841) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac1682b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfadee25c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b724c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2d459833) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11161b268)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c54869)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12d8aa)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10e615428)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea39471865)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb5d64234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd55a3246)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10960b414)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce31c53867)) (.fork (leaf 0x11018f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc658523e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x18620c21803)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f82e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c578a7)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x113e2043e)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x120810)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3a472865)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x114a27)) (.fork (leaf 0x117197) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd7da8248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce39471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x151872))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11e80c)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x79072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1422744d895) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629451883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc638a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1025fd3f8)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10de14426)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da39471865)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d452825) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd45a1246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11f80e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3945a8a5)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe5dc4250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c728c9)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x130830)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0x13623c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf3de0258)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x10ce12422)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x20220438841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x109145) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfb5ef3dc)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744d88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x10215d) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x111e1c268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a85d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x129822)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbfd782ee)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456891) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1348b8)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca38c62865)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149862))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12b8a6)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c416)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11518f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc758723e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x10f1ab) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfe5f525e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x114621440)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1586448888d1116223c11685050a0e25ca2adcd6d112635ba2acc7f50ff608b22abc3a113920e6a051c07b0146034a2a8c453045a1b8439f454f8a96259229ec7eb0fd208b229ccb95175514964b085690d39148e19683bf0731147e18d84a08a3b0cb428dc3c1073114662a286368a2f066c0cc84f689e707744b044db9102285444244d98a56148226bc39913a20e72269cd9d04d6367a23cc19708f1133e19083e4899b33cc1588cf4899735b46b78899113608b2264c22d0dda1ed2262ccc719b5096e699825b1a69128e6df84a2897b0cb41ef44a786420f82245c48b1b91128e2458dc689430fc41f2449f9106259224dc6470c8112662f68520892f24b424444939ada0e0c6b7448f8ece279c3b2448d8e72286439b448b9b8609bc6e244898a9618da243c9610366076a242c19b03d208b2241c5bd13fe16fa240c76b0eda25ca23fc70912c911f64ae859713fe165223dc809059d11e610c822c83bf077c4b0444b8896258a0edc1db12c10de61bc89c306f51166369865d0cb6114a22ac761142a1d92229c76f0ed208b2228c9610372052c0ed444f865a113620583de88931f7c224444b842a1ec4224c7e304590cf6196896506420cf448b8442888f036406d822a888b10341ef44438de2223c42d44418f061e1c111421592c61eb410a87b087e70fcc308436784ae0d9a21fcde51be90c3e1878c40887b0c3c61f443b861e30f221cc30f187510d61878c3885330a645ab443185322d52217c29916a510b614c8b5088470a645a742c385862d2220fc2c3168d106e1618b4488330b0c5a1440385862d02163c2c716550ffe1638b2887af0b1c59343cf858e2c921e5c2c716450f260638b1a87770cfc56643ab867e2b2a1d3c33f15910e3619f8ac686e70b24555431186222a6a1b8c31115310c4e1898a8c86830c4c54542c594fa0d041628a6e86d70d04535424192b209021b4c2ff05990d9e16e82ce869b171c4f385c48697172c297859c868b1bbc4478720862b314c3848c54861f30d411a8c368037033400d80d285eb2a8c25c8aa4858f2c7c1198b2085872cf459f854c85832cb44d08b2e82732d645ad8139056b25742b642999696092c5a640ab89c202ac4b04297961a2c2c4ce8ae6818f031c57d8b08818f0d14063833f159e0c5c560831515620c4455082c1056a0b0c16382f505320a5c6f98df114610a5e14b8a3e85330a6452642f585ea295a163c2c714c90b0e1618a74856b0ad454242c1861e2a4a063c33f062e0b24188831315c62b945688ad3159a2af455f8ab3155a2a6c54680c7058a0b045368a6f14d2297408f8a5a818f29f40638a76868b0cfc18b82c915ee2be4573834315be2b3455f8aab1546262c552434395ce2b444cb8ad286830d0452c822f14b50d061608a5c867f2b0c1238ac4862f0b2418a8aae85930c5c19f82c9058a0b0453f8a8114f229b45378a6914ba047452d433f86262a3a18bc31115390c5618a8313061e2a4218ac311153d0c4e543824515110c4654a8231152d0c3e15a82c915050ad616182b514e50b0e16382c314c50b1e17a82c714a90bd617a830f1be237bc517430f852e28f217ac29914950b2615a82c514e10ad616182b514c10b0e16382c314a50b1e16382c91bde37b451642c9852e28ea163c29914910b1615a82c114bd0ad616182b514a10b0e16182c51bda37ac51542c5852e28e2161c299148d0b0615a8a4f05820b0c6f48de7144d0b0e14b8a3485830a6452142b5856a0b046f58de914510b0614b8a36856b291414cc95914810a5e4aa8a32851b00244ef800a851300244ee800a84df00244ed800a84d700244ec800a84b700244e7800a84ab00244dd800a849f00144c18006849700144c08006848f00144bf8006848b00144be8006846b00044bd8002846700044bc8002846300044bb8002845f00044ba8002845b256c4ab896e845725644aa896c8447255c4ad896a843f25544ac8968843b2524005421b9032002a10cc71f000d085e38d8006842b1c5c003420f8e2a001a106c713000d082636e800283f31b6c00141f78db2000a0f8c6d5000507be2b1800683d3156c00341d38ab2001a0e4c557000d071e2a88006837f147400141bd89b6001a0cec4d9000d066e26b80068333134c0034197899e001a0cac4cd000d064e26580068323132400341838946000a0c0c4a1000505fe24f800282fb123c003417b891a001a0bcc48b000d059e244800682b3121c0034157890a001a0aac483000d054e2408006828b1154001412f88a2000a090c44d0005047e2258002823b1124001411b800e111c0024119800e11140024117800e110c002410d800e11040024109800e10fc0024107800e10f400240ff800610ec00040f5800610e400040f3800610d400040ed800610c400040eb883e0022065c4190011032618a800881730c4c00440b7861e0022059c24f000902c61258004811b091c002408b84360002044c2170011021e0908004810b047c002408381ea0002036c0f300010186076800080bb03ac000405b811a001202ac08b000901460448004809b021c002404781060012020c061000100fe02e800080430154002401d80a2001200dc04d0009005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1e8e68b843c8f4333c4683479f99de341a3cdccf11a091e566778d048f03331c66e477b994232da3b2cca3196d1d6e6518cb88eaf10bc646430f980a0c3a3a9cc07061d1d465ed8bee8e9b2f645f7474b97b62fc23a4cbb31789031e0638ba28e8f031c5d0443195fe0f2a162c431058a2b62218cad515d90eae6e683aa883f372c1d543a79b963742188c31117150dae1888b88818f0c440638b8c86270dac5b843118e8e0e9c218841f06260c4459c474786d62dd23a2c36b16e50eae6e783aa8917370424547439b5e15ca39acdab0ce118c66c386308c433614318460b9b02182a21ecd25087910ee691843a84b7348412d86211a59096e12d8d388ca3324c316c31518fd10be628842e885b313c216441b989a106a313cc4908310c5621a86270c5a311c18a8c568c5b18b463246278c4e31ca187cc17061d0f3e60a83ce871b304c1c6462f981e0dc221ac721086a18bc6068651183918be3178c2a8e432fdc38fcbe10e372f2c38bcbb70e2b2ea4389cb9308472dfc201c13916d50f2e588834082731c4409c842308062cc458783ca827304e45ae471195fa10fe56a8ae885eb29a417a43bb94ce0bd21d5c43f07560eec6ed43ab8756378a21fc43f0e220eec6ec471187563782318c6311b36187c6c8463189a63692305c60b1b32187c6c7460b89a6368a21ec43d0c4234c221ec25b1a7910ee21d86211a5d10ee12d8d3a887310e43108d2a8873096c69b442f885e10e418a8c5e887318b4636442f8c4e31ea216c42d085e0c5462e442f8c5a31aa216c62718f1106e20d842d062a316a216c62d18d1106e3138c768833106420d831518b1106e3168c668833189c63a430f861e10643288c24883318bc61943cf887a0f3c3288c22879f18bc618438d88760e343288c20871b18bc617437188720dc43288c1e86e318bc616436b86d610bc1898b3508350dae09c8b6086830d042168419079e2cca1a0c13916bd0bd61c6860b05ea0dc41a0836b0c610cce199882712c911666c984e71b29095612a86a108b11c261198141022203da331c2e10cc50c1618282d08bbb08d42ee44cf92ce0fc426744a192ce128226cc23309b11586118807d00c5142e445888d0a1615821a5c34b12b91be62228966868b093c1a2444f889e259a36fc2a113860a8a36ec2a5131e0a7a30cc61913da185a1efc3df12cd0f961f2896686eb0dd44b246d384aa1b4a2cfc59f12b90a2e14589628db708d436f46d990fe259236bc88712c91b5644089648d9f093c39046cd90fa2592212c88512c90a2614484248d331a644b046c7846a0882261c08112b6130a35fc7b112c51ade11980f68acb092c2b246b58462018a015c22f00550df61be896486f70dec4b243d184d60f420afc15f12b9015e122805682c305844ae416382c62572290c2330a4116562ca895c8d47165c4ae469f8512251234dc69b12c10f861f0896683c307844b041e383c62582349c231094918ce34e896088db1a4c4b04427851a109a1ebc8ab1232216201ac03508da2572189c3d70c662c5414b8b1715f62bfc57583130d0b2b440558ad28a7b33cc29e8cf484cb258434a8a030d3105760ae895c84bf097c132821e8d07029c050821e8cf31a9c25b84fc8b9f2e3c2e78b908cef0c9410f46318c6229ea2b9c5731b7119c62b98db685eb0bd4553460b8c162ada336c4b50ccf192430a466392c60ba437987b48c9b2f743268bde8cbf191c29786188cb733cc3f28cf48caf11ac39f46538bb206ac116824f0455194660d82051831193e5f58bdd13722f7a31acca50ee2329a2edc2cd132a0b52273c8bf07862592226c3c106850ffe22985db04590f2605481e486e70b444e282cc86870e844e38398867f1f843ee8972862f11344b342058d8e08144b042c992c207ac27942c7837606e410f42c38a9616f2160c22f08ad0a6630c89f70c2904f6296861081af03444c780d6818f0b041ff829905860c4459d82c706e604f406382c9062e0cfc58d8b1d06860f245698b0d09ce2a921e4caab157e0f245688b0b018a2aca1e4cacd15762b2c5708af315f62c1209ec13d15b60f2414b8aee86e70f2414b837315e62c1c0638b1c87ff04e45b242c196f22ddc1ff8b6705822da21ffc311166e107c21883a782722d8a188c3ff0c6a0e9c583831106e62bd231acb190c670e9c57d8b02874f0c445788aef06860c4e1628ad686230b1409e8adc858b0e9c319863506220c4c31882c48c6b0bd455446338c162ae2318ca7708ee29e2317cc2704aa30a2316cc61049e318a313cc6f0e4e31c2310cd290616349a30fcd8b115a36222b9cdb5123236ca1ddcdd50512375a1d5cddd051a377a1b9c13d15c20eec3058317157904f61d5813d05ea0dca09ec60b157504e65ac813d16b204e44b0857316b504f64ae813d16b50c5662a831512ca08fc629461d8a6a1842306c54b0d8618fa305cab301022ad2301cb0b161a143c284822c8bc3327c6598cb50bbf32946538c991396324201bc46b12aa00da2eec23904be08822edc6ed0e8116ee40087fd12e516d648c83e48b37192432384528b1f1eac4b141ad835a25c22c6ccf319ea13343fc89628b170f8c4b34589853602c415045878b3225722c2c1c703a616fa1bfc37f070208aa2bfc33b0672087a2bec77b0f0208b22b1c7ad12c5142e285850d12e5) (ReplayFast.packedGroup 6 0x28fe125822c89c302a4055863283b30764270863292d311646b387bb14aa25a24b7c459147e290465a8cc5195e25ba4cac4591329299e22c89688f4728fc3d14439948228fc21c425b947e096a3a2c3bb0e89189e4c586268837262c20d442d931610b23abc98b0ead0dae1dd836a86270eec189431187760c4218ac3bb13160bd418a442387760bd421144e587760bd42724a6585ea0eec4c58371197d10d617a83bb0869100e1dd82f508050f2e1dd82f507950a5e1dd82f5052d1d2606387488c431164310474388b21d0a305c4590c151e9e52087a68f4b29043d2443b947e10ea21eca3f1a3210f2531ca411a8910465208d468607137426f8222841710441de83030416109a530c23b0535297e4b2854b117a1f2252ec5e314b7192414c4a5992ca08b43fe86fd093d295e4ae81eb026e057223fc23f08fd167e4ae859f13ea161a4e3c963199613344e34a559aea35dc2ad8d5d1ac1294e35986a294a335b44508d6e949f0bd41dd83cb0a72173a526c3b3026e292e1cd89d5073929262458735094628f2523c639140a18da522c7230e4a088a1c5c8930716259251dc25705c60b3a3a3c30b0599031e1dd8747148a2dec5218a3b018d29161b580c69487063c5b34a419a7e0ccc6a043bb965a14dc59742f585ea11ac1dd4a3f9a3a202468d4a3d9ba60eaa51dc313062128e62e78b68946f259411e83bf06e928d64b184b50ff6163a519c9670812147a450c8a3114208b205bc0b9016e0a82518c23705561b72107c20f084924c649883e4805b00b40154a2f945227a44134a2d8212045c299883903de185a515c73f0e8211ac456815c904f191c4134a298c8e14cc30b447d92ba22ac29a847c944f258435d86b303be04a44ae4a158c2207a430a4a11805e00aa039c37f06f101960398064841f083c3664a0787f628061f483e693ff25840f5813703bd27ce09b89ed875e0e6a4f5c26105f6176a4bac45312ea08b24f2c5cb0a7e0d324c4c453131125be6618cd919d625ba4efc453045a1bbc3a049dd8a9a0d321a5c95d0b9614bc1a589e50b3d276e2e5822c93b308cc11149cf8c9212d416249c799a60d066738cfc858b184c4f98614852f0b1414b8340807f00fc14549c5990a32624e1cd6d114635ba0c7cb8f031e2e424deccf3057e33d24ddcd4f1ac126b603f80cc8b8b0b0c2a585c493532e3c2ec8b90934f0bfc223c0d50b12111a4d2c9a50c811566679855919e926960cb81910d7d268e37386da84c7098c12e821e93431bcc456817a933b1d845098762932f2e3c2ea8b90932b25946ae84930f5235946ba89689317310c37a8c448b8b055c2e2496f8f421f1c3d18d130f4a10ec4b7497f8c8a25fa4c4c22d07fe1bb44c1c9e50e7d22063238880930307fc066497f8c9625ca4becceb1a01019603286b49137098444d497b92c207fc0a181da92f30efc1d1448783fa121a37dc453045a1bec3b3497785c20b3a4bac6ef0e7925be3d48d4712d225b66a9896b9aca35d24b4c6210c16122c39a83a70946107a4afc6490459255e2a683748ad7159c2b5822292a72ef45e8494f8e76283439e494b895e1a4a4a4c649097e18f24a2c4ab0d2524fe04e893d85c20b42486c96103b626a40f048db8a7e191c31f48d983de072431f44c98de605ee39c817b0e81112e4b1844b089212d426448d7875e155a45fc9630de6245c2b148b588d222ac39c48b3900611a4458c4b70d6613e244dc143078e0e6244cc6f30a6a0f5a446c6110332185a443c7fd1071026e35285248133026404d821e868f0d1c1aa83e4910b06dc0da87dc9103150c31f451b825a146a43dc6f110ad21e645e82c290ef117c16048758aee15d411148738af20e6a434c133043d0b5e17f809505ad219e26d896490cb15c42b782228fcb1a0c3f24853922e1bcc42d44d98ade136224dc5430935213e11684530dfa1d9a41cc86110be1bbc299822c905b166c22988278a66184a40cc823104a088a40bc6e90db520560a1812d12ba1a942b6863290270eb43fc480f8c92200632089fd0c791ff6447889104591fe61cd89af074519de19186768fe708ec363451f8a3e259a030c06100ba0f7a3f7c967081a0f7c3f5c1b7036a087a3f4c2270d8d044608886b6830f061c0c5822a8fcf02a43f2c2ff05ad1f860fd81eb025207923eec26704d2087a3e5c7010db51f2610481f70d991f1e6808d03099a1ef66738cc919a510e66a18d1f08711c8667c8d0a8e3f333c674471b999e338a38bccab197d1c566408c948c5f320464d46278c5e189a389cbe317f11c465f18bfe8847108c5e646cb97722f32329cbb917a5100e2018baa8c5b2db45c3443582722e0220ccb6d17010dc618a865119590c5618a862d192d0c5618a8371083210d46254315862a320a1b8c54706e21c8460845478a8e1c7c5fd454789ca1c6c5f244e588461c5c5e7442388461c545dd442388061c4c5d644038796108c5cb43cb8272100c5c14139879604e45b744c78616203a24cc5d50346194a21fc575104a08cc2a3852d093110c636584c6879b20544094211902a1392037c21100dd00e61e6803885df107417742c5858a10c21a0c2c515fe0d043888b1287970b141e5843f16011d0e31887428c4318843a147bb9ad635ea3d8cd691af51eae6b58d788f5335a46bc47a79a9235623d2cd491aad))) (q (ReplayFast.packedGroup 6 0x2e764b08b0115ed2e5e379858e972b17e45be4b93922e2e3629a860e890f02a42434b8b85062d325bac9fd16e926e625b850109f2059c4dc4b8982ce13f25c1c4b7122e04f25c0c96708121fcc5bfc2c707bd2df62608ac296f31bac3e548bf896e22fa5bbc9bd04560aee67982bb19e92dd6086811916e129ae6798cf5137a29ac2ac45d58baa17641164b738e061d8a5b8c9650ffa1b5c43386fd0a8608b25b7c94f08ca0ffa500c3fd14012db629b816295c7114c5714b6b841a127a5b2c77304592d8e2668cc8963b05e42df4ae98e6a2d6256acb2b1639265659c8ae892d32ce42178969132a2b52201cb2b0d0a100a5b0cb3912d125be65d8b3912dd293e5958685149d2d7e59c8a668e2f32ec38b478199761e025aeccbb0989108e3428b2b084513963428b2b09c910d6342843487971a141e542978d0a0a5a29ccb2b0a711d265958748818f2cac0638bb3178d2d6e59c848a96b32ce42514b579976330a5aacb2b17612d4e5958bae96a332ec6624b4f900611ac27c48bf900622fa1f4c96707d20fec1f24b4d92ce0f944db83e0969713e45a4c0ab05992d1e10a8b2e93370b3c4cd82d4968b0c045a1c0a90599285e4b285411122285a5a0c64712bd299607d86b6805f00bc5724a498d060b3218acb2b19761a1418a8717167629923a1cb390e86292259fcb0101352cf636587118e220e3259dc9cb19212ce659c89651b7624bc6de4b399b76105c6de464f97ae193a59bcb2f0a0313f44f18500966b02ac599c30105992cc6303867909f2059c2424b2f8c22121430a411181f60442596c9630dda2c22595cba50bd62e9a594c3b30ff12c9e4b383f107c12c964b3840d13a7259c4e983de95fb200c57e4b2394f63592434c13b10d12c86389862693eb223c4fa4b1f8dfa1d8a4c8c2a313220a9208ec11d0ec52c7634285cf12ba037c4f88402963725840fe80a912192c660fe813703d6024c0f24b1790120b4242dc53710b52c56456839c96270c8440940c58d0a031457d8b0b07952c4604080cc95ff2bfc34243e3881a0f8a587cab919392c264b18803096e163a583c3f10642129c4db83e4960b0b84581c09505a1274e4e9858a960317b42f7822295ff2bec14b4afd88be1cfa334c6bb0cd2078a50bc49f142e1092577c07715dd28fe15d87f5147d2be615780770dbd2bde4b08af58d4e0992579c5370c1d2bc61c68be717f92bbe15f86de9333199c4cc438d8f4e0e32313c7a70c4d2bb63d383ce8ea71e9c3a94aeb8f4e0c3a18ac7a7062929963d38a64947f28fc1154ae99ab625942178d650f76299c2ad8d7495cb029c021802a809b0a94026829a95c71154570c473109d2b7e13083c709ad2b7668087c715b7196c66f4ad98c9a2faa56bc3b3026e0e6a3bacca50eea329a56acd4b1a9d2b4e2b48ad310e529be1c58a6e8db325943668a210db125e64bc89ab0a4529be1c48a6e810b02141be4ad3876625722becca50afa329a568c52f0c8e172c2b24acf80fe0bfc14d47a798161aec60443118f4e0c444d98b8486230c445ce49b3971e2e444d98b7a959b137c43b4acb8a6a1bcc564c8571442216243dc9170c92191c3fe887b04592b1e36180a912c12b16273839892f30cb44bc418d90b6283c42f4189831a06244b84ac3895a1a4a560c9730c96243c30a4abf85fe006a55ecb690c5a25745cc8b9b031e2dec20c42638602098c1664487890e25824dcc66d13332854116459f99fa33fc32d8cdf0e35118e4ae846302ae167a3d2c6e911691d4604e8a3a83c72584279899903c51d2e3a8874b17ba2f7c5ea89b917911e8e2bf83de88231e8c208443d887a104220dc43d0f490e361c6841a86d70dac5ce47a786222e7a208c4110f4d10be2088d54885b10b44c5842f191d2aee2168c8a957310b46444aa19a2a10ea54fc0ad15412a160848a9e84bf097c10f867715092abe4018aae944f1a9c513409b81362582409c257102500b6021802c956f17b4294856f0a412ad648c858a80d712e44aa806a8c5b1d143164ab381520b42558c9670afe0f82557c4b715552ab6232873e95571bcc48b87b6955314a43084aa7865a2592552cd1308752a8e2a285e515392a86057821e953f1ff4299885a953b14b4290460f8c1e184254dc6f31169261e069898701a92a663d187a4805b0244095802c952f156c4b244038796100c29c818f16f52a5667e8a9394c6343c12d49db8b9a276a548c5f90bee088a4f8cb0d01c62c2a4e5cca51396329a390c721087111b64b0846d13e21a6a547c63d151b27e431d4a0583fa034a307ca050c1d2a2e5e4864d15132f445f34a5392ba11a4529496d8c1610444b64a879aea182a2bdc95d12c204dc2bd4a038a8222f42df8a030b85197e359865e8c9f2fb43278bc917a12a1611c87e895070cbc3f94a8192ba07ac0af4a7f834a06a44b84a7d80f61ad253dc4111aa529e635488a90d3d0dee4b283c106f50e261c4889312c929de352861093f711fc36e46d592ca1b5c4fd86d494eb01fc1504a738d4e29c625b84f894df2284122822a93eb216c4fa886094db1fec3fe8a6b848a0aec1154a698e0a1b6a010c021003a0582520c53702c1085e03f80ce83571d040bd82170459068e40482d481bf2e3c5c881a3035608aa043c15d010e057a06ec0dd01be25c2253c96707e2129a1ebc6e907ad) (q (ReplayFast.packedGroup 6 0x2d2c055846516c6112410682a10ec602044a58a4498ff0bfc53a4b47968e31ee24b8c7785c22c0a636c94918b52d1e5b4831316f62e142738aff08322d4c48b8497096e31dc4e68b6906262dec5c28aff08322d4c5e4831117862f5456c80c70e9635f45da8bbd15162bb4216840918da2e0c63882ff122e12dc2f183bf0d4e19b441686150c1e324424b8aaf1006342437983e505060b541688257015631f439f867916c6119457d87df15aa2d1a636c49712c231b263bc9650a9631dc63cc6a70bc62e0c30786150c520bfc561880305aa0b746344ac39006139c12b8c688c53178c55788030e4629141818ac316c618a410686d898ef2f245b4831306222f0c5ea8ad9018e1d2c5da8bbd15162bb421689651ab625845fa8c73176a2ef42ad864d1afa2f246848da91742095c4e4826704d231f464882c70c6a2c9c6a5838c98eb20b45564c7389ce3122638c5e30e4629141818b951586020417f86de98db102461a8c6d18df06ec0dc87dc98db0f945c08283015e0b3a635c26717ca1f72634c5e3122e1bcc25b86a7145e183c52e8b6f08a620d439f8a5908ca2662633ccfd1541306e0498c1a98cb229444588609653095c5944c6395763272630c4730ec5317e25b86a71429311629f86471889317653e857e922b15fc48a4ae3840a25942a588db0db218fc57184530dfa1d5439f8b1d1681316e22986fb08e626724f7c9ef0c812dae4b28333064217dc5b54c5989661f8c3db429d9ada35bc1b0829d14dd2dae5b5822c98af2d745aa8c2894eb103453a4c558bc62d0430c4c53896e1a9c3074bd98ca62f62579c0c3096e1a9c579815c973321d45cc822298a306d42274c4f836e113a5ccc4750d860b0a5b2c5e31682186a5a3cbb508121a9c25b89171b52337c5e48a8b0bc619345768ab9193a1d6c517899914ba2d1c3658b650de22944519871119661edc6a58c850f020ac464c82a5173225ba626c257015a02bc2bf8ad698972d4420f4c4992ca152c6184b759482184252cc96516ea2962623c9610bc61b0c31946ff8dfe1b62622c64113de236a621ca8b1771174e2e885d312e529ce401845f14e531061b6836507bd275e4eb83e0970717b43538b82983707ac0948c1a987f0a5c20c4c3d993a30ee6598b5498730b744cd4bf7990a327465987810f2a2fda61bc2c7079130d620483de97ef32645aa8b5719d62fda619cbb50c9a2f32618c965125a1c1c36c4c2f99da3402616c07f130d069e5c781a717212e5626e8b94893312645c74bc5978a1c52601cd6d14de35ba5f7c539174f2e3c2ea8b908ea70bec166442d8ea610b2575caeb08592e6e3a9875696f32bac3ab4b5196b60e9a3c0cb510f012dde5a88cd896ab2d4466b436b86d62d52188c31116a92bb66018aec96a72e6c5a94b6d882e24bc4b24b638c0a2cc258cc2c516d91e8e3d18966950b2fbc4b048bf8f062de2334c1b316310f8e1f189668bf30ecc45686f3091917de08b8a8486570cac5d344d9904a2dda24bc8bf12c509662f58668831717dc412854909b1015e5b189c6806300c406d818b007a015a095c5f909821b0c24b402f84b204ac0174c2b97e62ee2610c92d0d863082614c79519d62a646808aa5184f356c4b28d4b0ab625aa612c449155d308e611896097c32a945f04c2383662c6a610c54b148d0d061a08aa0983f2a4c53d8b619a9e2d824c2c163130a058255ecabd16a530766428bfe97b319345f34b9986de35721f6c0df17320fb24e6c8bf139a2aba5d4c15f14822ea21f6cb5317b107ce1da83ed03e5306e0ff81e483e70b9c0f9828898331bb43b4873e982f2c2c5d9c0e71765305649789d2982718d41c64c1181020a82607c17d02aa16fa389c7130c4d2e9e0938ba6981b0bfc53a4c0b92ce06cc4e94a598236043408c8a5896070bfc5814c09885e3592603c0ab05fe0dca5e2c627178a1c4e5ed871297531aec3074b778bca2ea256acae716d22ddc29c824f15a92d966528ca70eea2d925c4cb8909f130164b0809d05912ffe64c8b56857b0bfc5f442b799e633d415b82bd12e12eee648863517752ff6090822297f705d45bd4bf98d060da25fbcd0119a62a94673843d152a25a25f8cc0115d92fbe2f186a70d310afe15f8a3e94c31024530821e97db2e645a94b7795ce2da44ae85390806265c301429d80ee0afc14e449989322e425abccaf16ad1ef63de8cfc94ff33cc67a8b77057a0adc53f4be980f60a6a5b7c80316dd159617f868306e5150e2a188910a66191c2b24be58d0629f25f1c539177d090623f824097c310f4549899497b714e43654bd9977a0e325e9ccf319ea26f451f4bcf85fe02a41b94a3f8ff628fa5e6c6cb16412f2e6578b5719a52f1e3fe849e978b2e3c5c880df048e17521c6ccdf17aa2b646008aed15722f445f38765193a2ff4659838d16a232143c08bbb993225ba5dbca7b1b522eda5dccbfd07192ede6b28d750e87182c3a14bb381d225c25d8c0a100f603324b5c7a914f625ac5af4b6f88a62dba5d7c4650e75284e22486fb045a114c50986ed0d9d2eb636189e49757025451d4b6399aa339c2cf8b6319f92ea62a48a9c96db185430986bb16d92e9e0da8110922b177410f490f922a243c4b949a58c9226925d2c7150e2d2c1e58389669747245c30e42d785c60b5a5d0c0a906d12e7e4b080a912f5) (ReplayFast.packedGroup 6 0x20643c9892f12ca152c4608c310c6a259c3ea843f17e6088c5d08235072609a45bf426d85f2259c1368ad306720cec2b2426d85f232dc057866f17e615dc2ba84410af219ac0bf89650d86152c31b892f0c8231f44b38da91afa34245b4831316f62e145e48311018e25745da864d093619245e0874d0afa2de43ea82fb15fe10641368d4b0faf0c8446b47d598fa2f245b483130622031c326874d16f22ed45e089650ab634245bd8b8512ba32443cb87bd95fe10623cbc64d17922f545f58bf115721d9464e8cb30f02337c6d48d7d1ab62d4c5de8a8b071a2ee46a58c85099e32646648b5716aa334c6758ce70f421f1c5e28be08cd719ac4e4875301561e5a335c91712ca152c4608577103221d40fb849f112207e43cb866b0cda31843fe47978d4e1e5a337c9650d1a19bc3ce879792ca152c4608875041207dc24f86c3122e224433687968f3b1b0c2a5823102fe18dc4978ba112ce0e4c3ee81b907bd1e5e2bb8965118221d440c81f903ee0bfc24f87fd181e31844e489eb05aa201433c479392ca152c2e284c38c6e0b5c31f4431898610c43c9462f98fa2fd45e48b6906260c44063864d0e9a2de431a8c910ef62ed45e08bd517d62fc455c8c9d19661e046848961170a0a5c20c8b53177a2a2c5dc8c8519322d5c5bb8ceb0f421f1c552843d132a2a4c02b84a1186614e456a8997135224fc2ac87bc85f3259c4ae82f9040a14641028961158e114466e451992c206ec04f890c8943324431a8ba485f3258417c825717410be64b380af12c202a417c826116650be64b288c10a9630c44b080a91a1225944608ba105fe1c9c1688d7d100a2bec17c40cb81960a82136c9650ab619345e48bd517d62fc455c8bb51182152c6ad8b53177a2a2c5dc8c850bc2327c3ad87810a322db466f89cb04da25bc14d804d0c5e02046198641094214e228cc64d17922f545f58bf115722ed45de8a8b177232142f08c9f0eb61e044b2855b19be152c6ad86370c7e220436c81950afa25bc31786fd17de30ca250c64909310be63268bc916d20c4c1888bb517822f545f580c70e9a2fd45f8842d0c6a32443bd8c7d15723274659878119be36a44b089650a962dec5c2895d052e10645a98bbd15162ee46428c9916ae2ddc67587a10f8e2a9421e8995184e2a4c19080570e2e1c54619853915aa265c4d480930ab227fc67e8ce719a61bcc66484a1125e18dc31f819515c50b5e0ca88d8815f2754057895d07661e7412b839a853b095c16b40af877e259c4ea80af0bd630d2057ccb7015e1b0c462829d0f0e146214eccb712ce0a746368bf3015e1b0c4ae82ff0f3a35f417c872715060b3217cc2ff1a12275420483e5123231f43268bc916d20c4c1888bb517822f545f58bf1157218d464880c70e9a2de43bd8da90d862dec5c2879705f1146654687d70faa14645224a838d4e13823cec133072a0fb65418bf8853b31b45f98cb712ce02bc4ea85750aee110420483e512320bfc6848d7d0af231f43268bc916d20c4c1888bb517822f545f58bf1157218d464880c70e9a2de43bd8da90d862dec5c2895d0de61e5c17c872719260b541d782830d4e2c2457f8d4b199219b414e841917010be64ea840907ca24646d482f913f609ec1f642f99a121bcc48c840918fa2f245b483130622031c326874d16f22ed45e083bd076e18d464888c516f62e144ae88030d4e12dc336861108a62dbc29b8851108a1cfc32b8763115a05845158d4b1ade054c57d808913320a5c17c8b2d083233245c043ed8de60fb4584479799be2ed44cb853f104e191c5f687970f3a19045de8cf519920204545829b17720dbc5fb4c6d92ce10246368ce3837606e466ec7dd1741336e401845f091931b64ea83de951b1f443eb87d30faa2a343b34bc5978a33f408d810d0ab12a362cd8a8d18d9307e1028ac712192e0666f877b16ba19345e48bd517d62fc455c8c9d19662d54675879f15322d4c5de8a8b071a2ee46ae8c8506de326436e8b570fea334c3e38ce7154a2f1460f40af92ce25844ea8c35037606e43ee8b81015e0da266cc55919f90fb651786f3096e200c51a87f518ea08b217cc40917920fac13d83ef146225c436e82f906de0d8457c8d5d1ada0fb2667cbbd1515331e17f893c98db31146364cc386062bda46cc425041e2364116431595f60c5265fc26706460e6a619cbc918652f1667e859f05762f1438b4cb7968e259a569c25715a532c603b80d4962305d45888c20995f02044c34cad858e306a641c267190532ae2f583de994717642df4c6188a6318264dc465181e13da64bc91916992dce5b9887495e703045794c958d86178c6224c938e4e0e6a5a3cb47182d323e3b78c8d933a054c39f4c8b8fba02642b04b47968e188c644895d168e31a61e0812d0e4e099c1348ac31905188e4ae8b290782139c31183c10e4e099c1348ac312c218a61638b9e8c47322c25b8803122e178c5c186a718d2183c30a8723148a18a431183030d25322e5d08960990725841638c04968f2d1c60bc39306760ce45fc4b8b982e2c325a3cb4712ba2e2c5a38c8319130bfc2ed4b8b9846320c2738497122e2e0c2f189cd096e2abc35386110c2a285464382fb05aa2e2a643c40d1695320e13382690fdd320623a8acc96972d2c239844918fd2d2e17f81bd08a61a9c25b8803059a)))) (q (q (ReplayFast.packedGroup 6 0x5841d0818700a205aa3d1c4dd09be08cc19d870906560c0c29b86e91032325c178c88d0bee184422984eb09da1cfa01cc4b114b900de4b386870ce602ac33f8691026e1e8c4b18c6f006e02ac0378966806f137c26e8c071a5220240ff83690e4e099c1348a5f058e2e9425b81ed103224444b184b705fe0c841f48c1513a60f844408405123219b43088b6f0a6e164456080c900420bb40c482f1175200e401b4ac18146034c53280811a8524463798911122e0a6461e8b0918ca19145a087ed158222ec52c4d438a9a291a637c7a312c61a1c3398c6e9a8309843a94c6f922e28a43368c6f1a7f1c9c5d04c6f876622b45b74a5f865a099c13482c718691e8e694896701561a3426f84dd06d21c9c1338269058e206426c83030e06205c1798b6d0812297a179c58b0f460a0453e406f86d231bc60d406b85da01ac03782f29a7b1dc41e84a65843e19dc532407392ca0c640394d3b84c225e269cca451345341e6698ced0f422a643d48d0716bd34de5498d35899a33f24ebc96713ae162a699cb6d08121b62698c95d10ca1a8a697c6c30a492446401891111521abc34f4d2d86620e62695c4ab0a01345e68b87409a5302ac693c2ff05a12a261fd8a88949f293c201895c936311a4356850286d70dac5c7831106262da45b389b117210bb64b1880505d92dae1968b6a962305dc5884c61821231824b7c11b12dd330e66189609a4b1c9c1664bef90462fba1bfc82306fd32062bb8c80989f313c4b34c5198a2259a61acc3512cd27be4f7863e860b20241824d2384ae30e2690c07d0d6a09e41504d1f80fe2afa4d5c39913560e8a2dacb6d0b6934763938cf09a3704b44ae4d1992ba14a45294d1793c61cf268ac4b10ccd343e4bf85e31001341e6ba8d6514f62a942668d009a0b103414d4cf1915a0e6a677c1370af22582042c08506e90dfe3748a6886f72594115837f06f532c606c8cb0808f015402382a099d32ef45eb8ad89893259445e8c48996f04b41d78cbe990725742b4834a98e711a445585a098b3200c62c4c6d87820cb41d04c4d825a0ee41d4839c917f291445f42cf99222aec1674c3d8ede2ab261bc193100126164c2895c82d7139c3b3830b02d305ac0b44c1386322ff61e083a097ef31f42504bef8e06205a5f0c0df12ba173a45cc76d11721d8a5ecc26116692f16401846909ed2eee404899a974b07fc61b4b818de227d2599cb5d0f2917264ed85c895df09844f58b3511652a6e4018a9a9597245c5654ab78a922ada571c4b717452b2e4558aca9587200c234848c8bdb17b45544a8d9afa182a1bdc10f06f52a262028970946f25942048a3695072a245dc4a498602292250dc18317061102508cbb5177a2f624fecbe715d9127e36b89fd093d272e238876293732ae461e42cf993a0b3a4b7c1090a662d9246ccaef030d1e760ff8bb0859f337c2bd418389be29ca057c967168e02bc1e383c11ab62594273818312ba063c5e48b6906260c440638bb50c9a2f043a68bd517d636a416783af115a0ecc1c78d4b18fa35f42ad86f317362e0c66d8aff1a1211043168bed177a06fc5d08bf2859f139c0c185e3015e0f044b389af122e236448b89af0f3a0e4c19c833b01322bcc167479d878226bc3ce48d98d4e200c3ce8333072629644dc87d581560da23cec39b19262b0a0b4c16901a119be23284fa89c72ef40df4183815e0f044ae80af031e2da44b38aff0c5a2fb45da8bbd0c9a2f24189831117862f5456c80c70e962fd45f8842d1ab625940c189611afa0f1c5a38da90cde352c2ad84d91a1212dc3ce891712ca156c1e38d7d12ba063c5b48aff0c5a2fb46ad8961189a138a3cec1bf0de61e1c2208a4515fa166c05481ff173e289c2f582988f2f286c584466f92ba02bc4b3862992c204a419083af13e632fc13486288cd709a4641462f99661e022f2cafb0795108e21185818c9a2c822bdcc7d0c6a321465987811775138e1b386f31612286c1084183815e060c136c5eb173d060e4b080af078216b41e38c3102de35f44ae8bf5031e2f245b483130622031c4b38bb50c9a2f043a68bd517d62fc42168d0915fe18b45f68bbd04da12dc48b8a2f02520ebc1908b13197e2c643fc86490e4e09a45b782c7106e060a136cd4b04da0be60bb817512c204a46268b2904ae24345088339058d09b64b2855b1ab606fc6d4421197922da4189831117862f5456c80c70e962fd45f8842d176a2ef43268d0912c22f3c0dfcc91179231f4609418392ca274c423892f084902be13685e3196e09b4057818312ca23044ae85eb183e0b0c2f281bf08ea11020dfcda912c235f40df82ff19be25845bd8bcf15f618ba0c1c961030606fe4e48ba0830732dc13681bf03060be405581450af6160410884e285f3258465b80af04da31cc4b2855b16f62da457f841906262e145e78bf516a62f245b4831306222f0c5ea8ad917e22ed464880c70e9610b44ae8961026e34240df818312ca31f440186350f2e24bc17c8a5f17f90be64b085eb03c609640f58a7084db09b417c86c305fe259c4ae866b06e602ac626866e8cd732dc057896505f21b0c136866b03021e74337c6a70c6519ae65b80af12ca230417c826d0cd6272436189650b8a152c4f58753015625945c18a73122e1a9c11188190cda07dc5e3466b92ca230436182c308ea) (q (ReplayFast.packedGroup 6 0x1ab42348d7b107a123218bc9670666099c134831710e2210c4b0886d0bc6380223ec6b308f9286e52f8966854f0ccc61a836f06da21c443685eb1c0625847008e0512ce22140da81b7066601fc1f282ff054e30ac4cd82731435381643688710bd6380c4b08e0106de0db45674e0392ce338a700c6c30c6d0d966788365162937fe5e889fc917f22fc1114a8397c62a0a6fec85110aa12326f0cde117da2d4c4d98c3e9bf7368c5c28b531b362da461f479792c61bcc48b8797092d341668d8bf08e931d246824aeb9bd237ac3a58d1b15d535a63248d68996b32d45aa4df9996a2dda6fbccb50f0137d66598b76993f2aec64f40e79572039a6f9cab9193d0dae1b58bc09be30dac5e14def86d6031a6f6c311178137ae1888bc29bd30c440634de7949e1b2a5dfca4f177d379657f862c9bc72bfc3a24de1852e18b26efc8ad09ce0e8a151c9910545367e18b89669b2703b46c94d3981fe34e259fcb3f12c12e5e5cb896294f303d46cf4913922629e22a7c40d0a9d37760838c609bb71c8c5f74c818e4a32022d0c56913b61682682c74b1a092bae5f88aea9a0b34145754da3852e1d1268dcbc90c9a368a53fcaef1a350ade4288d4a834329fc0cf81a1056d376627383c10b79139627285809baf04cc6154dd5878a109a2cfc71f0b3d2e6645e8b98972f245c5cb4dd399be271a2e4c10d020e1b0c2a585c89a930ebc09683a096ff2dfc4b34d35891e1b0c6a44c599996258c38f8d34972712d45c94441888231626e7c2310fb9372e2bc83a09b93005c007801312ce15fc3f74dc7900630f26e2c8ab12e9370e393826115c1370637a873e8d9f1bbc36787f50562258a570c45308aa22f45704dbf825a31b25b0cd4b16c136f612b83a4954f19dc46b4a378a9a152c5538a369b7714b44294d3192ba03cc07688ab08c234c26dac25714991fc617f80d28dbb33cc3f88cf485470a8c36e808116da18da6cdcb7b0b9e3562682cce917e1216e043815d14da216a59dcd9b12c90c5e3f58316942324641f0476596da2ad237fcd050fd5039e3ad876516763272065cbb519d103164b2892d0dfe190a046c47f1a65003657d8297157a28445b4800d16f6106456a80951b660da2006cafb052e2af46d9800d15ce3222006c95d001a04b457d8297157a36cc1cd83b11b6a0ee41e28b691422063c29c808d08062c345858b8b01ce03a462482ff06d22a2406280cb07c936e65b6860c9a0b0c1c03f82391a09023657f808c96131a9c25b891712dd02365b48abd142236ec5bd841915f62b540468db301220da2046cabd016600545088b691b762dec20c853915f62b546dc800d0fba26a44cb8095011a25dc4b189170de61124584408d881208ec3f982ff009a02345f04dbb957a00344ae83c11b6936e60078017016536de2da8a289ad3191c2cd8d689b6b26ac6d9c26704d202ca6d7ca291b57114c6b4cbaf13bd333e377888f10b9004661e876f08ca35a2006c083199e004400687dd17f1333e57f8abd067202ca615c7dd0bb502ce1638ccf1855023604680b30549333e3f58cce9ab32e145f64b3d97e22bb46ac8bf294232ed45088bb9167a06cc5f94da589ce0f042b485c0890f121c4b04da397aa2faa568c53f15a12ffe648863517fd367e07686a7160212ac29986108b9315a42e44c5798fa2ae462b4503896e140a6cec2611b01315e6a58c910c6a32743bd8c569b371ff424f4d99897a259a6cac96707be152c6994d938d5a2c0429a84ab0c21364669983de9437258c50d84969b131a9c6c44d7b9af625726c7c3bf1b1d148e13085229b1f09841cc49f78d4e00e2321c22d168212fc321485d90c227dc42e45a18a6a16826c5c8ad110d315e6598c569b1312c42804d8792ba21946c2c8ab0a6a294a6c1c4ab09f1360617d81a29a3325742b78d189af711a43514d7989ce26aa6b5c223148a320215ac9ab056a0e626b4ca0f0e7512f620484bc9ac718fc0ca863688fb2574234847c893f127c4b24d598366333e5da8cce9aaf081436181de948f22b427383a08a9f2db4204854f148d35561338b488f2725242294557915a155a179c0370d0e02ac33f868d1aaa25946ab87d504d222f417f82d109be13744b382c705e620645b6840d0f25355e13387d49aab1e8c3ea4b3d9792193459e4d53888230926a4c59b0c7d00b6134802c94bf297c1b44d4592320f92560c7270a3928064568c6c806f00dc449c96510872e843d1ca5f12cd0ff61d78c12806f02ac01b8967036604dc5d086730d0e1c9c12b87a30fba01e417b81fb03ca079c0f683fd080f0ebc1908a011a890ff66a38ba115820e441c98967065a19cc09b8037015606cc3f086870e4e095c3d187dd00f21ad425c829909ba137c40c8bef0dd2244461e87a500aa06cc09b81fb03ca079c0f68919122e27dc2c5896316da101c1fe8c6f0e061ba44b881891126210c36a4055942a184469e846b1a92019c02a8963143631fa6a4ca41030e093c5a04d47860610fa6a2c3a11a870ee41e289709a7b145c2a842f785ee0b440648a0498df0bdc16c82d09127217468b88931a792b063398967026e00dc05581b317421a1c393825704c21e8c3ee80790d6a12e414c84dd09be206464b816b942a184429b85350a5a0c0c0b58911901234a20b5c7030dd230f43248453110e08b432b88ad049e) (ReplayFast.packedGroup 6 0x31b439388ad14660f943d189190d3201b451680391b56370c40387ff043a24ec26383cd128103864b1802f0b721a9c07085e3125a386c4a4811d0156348c097847b060a370a097ce1f158228046d5411d81c216e42f1892d1292386c4b1802f006e0f0419688150742363c28e88ad0e4e370c133870708a60c2c3ac8d17160a1bbc6d5811d0dd208b418281550d0637dc4ec40e1805e1a9c6288c4f1c3e21ba01bc815089900be4b3802f15f6368c68489651b52137426f80ab025e200c6ad85b908ee03846a58acb0ab625745b48de11bd600dc5f98d7d1a820bfc4d68c071a4a2bac2f18011054e206445f892d05e625243fe40e1805e259457d8da31bd234246d480ab025e200c2dc847702a62f2432685e30e9a35f4589832118fa0384648863506d20bfc6948727176a37b468d8b9b0ef605640178b1301560da43938a9b025d05664ae8b69031e00dc6a48de117e602bc5de8bf10dea09fc6218b0f02b2332464281570c5e32645ab8cd319da1e8456e8aa5087a2654549859f17ee2c845ed8c3f17f62c440668cdf0102339c24d8cd88a0712dc1168b41100202040c980d501762f120a9c02f015611dc4d640e98e4e1c8c52287f910ca14a445683af14a5038653f8ade805f259c2d882ff0bc616e435384e10c6634944b2812f01c22b2c4ae866f16120bfc401850308ee07fc0548981005e054a070c2ff0cde178c09788030a0612dc4b285b9162603a44d880e10326203a070c5e3100612dc45989b1012a03846928987156e2622074c3210b72178c40a812f100612dc353847712ba352470e8cb70b520c8444d8cad174a0b1c33c81e703da281c0748d42956f020424d489b83fe02a406b4825801a3212337c5b90d4e11dc4d685e309c216c2179c8251b7504be097896682a70204337412f88ee04bc05589ad17922bec6d18de90c9a1d344b182ff1a4a34244b28da909ba137c2668ccb0b721a9c60387d5162e31f470f8819175e2f641348d7d02a625942678b6d13ee22f45b8415385e6054c5da857f1bda1e7468d8bf317362fc462b8cdf18910bce6a5896309be259417f8d7d17b2324426e88190ab602ac6038c7d198e2c5c5e48afb1b4637a4326874d0bc634946848da90c6a332c6ad8b6d1102213c4ae8b6905e637845f98deb16f2346c3bd8bf116ba2c3c61d8c1d1a0d213e2f186a708d22adc11185511a7a320c6578800825f1a9c2f185b9025e16a631985b0825f25944b1812f0b5211dc17f80a90fce34944c080810cde2c5c008466f8b72178c4b288010b3619245a086ef0dfa0d1468b85b7117a2294454863714b224ac1998d0f1136086c42745a98a8616a2222c5e30c9230dc6c441538bc625941f2891913ee28bc443822d148e2962097c6a71c4210344b189650b7211dc4d6820718ee0bfc05080a7042e37542bf8e0f0bc6325c270812f1a46111440c8dfb1b920f946fb81530fba0fac1f78c4d176511164b186a712ca388470f8477135a0284053857f0bc6325c222888519e219bc4cd444588ee26b405080a70afe1112710c40d12c6133a4d6c2ff13590f5e6c3882307ad387e677812d10e12ebe5d78a0f02b1054e4b286a712ba11a4455853502a608b46e28ccf0666360a70ec269005a2b94053846b08f613e2271cb8509c50f5e4ae8d870a6a0f5a337c80905c219bc70c4e1b925a220270ccccf166e12c4443415982b22ab25d7c159175d26b610389ac950730fc5414e179746003270ac649097620026a9cb8318be354a709c4b11b12066c14c4dbd84c236f26c1c95d08d21a9c39387f9133622b440482e11a32360a0abcc851c25054e0ab81530b29384e64f8a209b07360c5224e1181560c0c58b87a49a0f258c6658d0690e321c44ae4c1d8d4e2ed401c8bbd0afa310c60e47e784ae0b743f3444d865a1132438c53510e127b619089ec8a070554281402f85fe00bc5d8857f1651140e0a985029c1f14246c44e0d8a6a31ca705c46b005519be0aa866e9c13259c204832d07c901d603a8c7f00b61fc2703c0eb05a9381621f8cc293672dec5218435136537ee53c8818978f0cb45e34aa78cb6337c673400f8026003c0998aa69bef1a9c6954dbd878e26aa281c6a70a052d361f88b4c9907142425884f698b331644ae4bad8ad22eb262cc6a51905167e2cf8c5890db0c844364d9b9bce2f6c4f884989af724644eb4cef8ada25746774cb5876636f2605ccdf00ad29de31785df1bed29864358d9b16d1290e5bd8dfa944330ec65a85de9397259c2068c0a93672f8c51c8bbe90e325744558d7a90df1f7428e486d8fba27ca435cde517da2d4c4d987bc907b258405481ff03b5138e5f68a431bc10c5e25584dd09f1085e1038216854f2ed432684e280db01b415387a312c10a9e03682690666099c18b87ef186a17ac1308727054e0204437887110da21ac5108ddd1a6a18341858b410b361b3c36f411d88a6047422989cb12e90c5e036826704d2209441183331b3e04ac6b542b587ca246429a8a7680db259c1538081066601b44218961104a208c07682b5173101b640c8231098210241b482ff186a029c530829b00da0dbc69642b590862584199851b12ba14d43528d30854f0a9c199884312c20c5c4d582b507462574456883d06660a9c18b89ab12ba210c4b08c350bd6297e3528ae2907b258c691899b1012))) (q (q (ReplayFast.packedGroup 6 0x2bae2178d6695bb29ec3d54ab794f6359a559cced1a0529fe675879e94bf33ac6814a539bd21d32514cdef0e9928466f4874a940f36a431049cf9b522ba24dcc333178d168635285a0936317ac70b49819a5e25824b5c6b31c19250607a8d92927703d469c48d9939e2622074cc7d01d122be017887b98ee1e5a412c72713351e4e4968e1b0f251fe66d489671aba25946838c35104a2ffa167cbc90c9a37fa070cb4d12cd00be167802f065a259a017c02f179e259c4b286a7005e0b3c1f4833b06722a7c2f180e10bcb1b4c66e8ba100f620240dd86b50e4e27dc00884b90532191c3ac88bc859f1fe429a86a508d222ac43d802f0bca0b3c4b2487b8d4615a2437c8ad07411fe61678965005e25742f2c7a30a35155e133836887d302a46a042cf805e259c5e78ba10da61c9c134826710120b1c50885e3005e050c07089f7145e00446d58557056b291c3ac42a788fe0a8a0b4c6fd0ed20d1205bcc7d192218d44dc402f816e258c63b802e816f178c05b8a5e81d332145ff40b792ba259c05b83c101d2259c05b895d025a05a46e48c4f10dd0a764b38885164905a6017816903e7258c63b416982d218d45f98c7d16d20c4c6f48bc90c9a1d345bc8c910ef62bec6f08deb1a362fc4587862f12ce02dc4ae812d03e628046a58ac1065a36a40178cdf0de6200c26487410ee200c45e987951a122c0c61a8a9905c200346648c8517fe22fc6698aa519ce29ec67e8a931afa2d820f9c0b7037f25740c5c12d07f905a64f5802e82b30ccc2fb40b7805e0bfc0b4802f016e35f45f98b69062637a457d8de11bd61d2c14e8c7d16f20bfc04a8da9100634244f58b030bb624f43938cc902b105a6582896282b300bc06ecbf319be2c2400880bb0ab230b46828c56816f0bfc04a896712ba04b419083af03e627b46a483e907720f1406e898702d201ec4c280fb0fb901d63b486f70ec500be017807512ce0cb42048cab1a4605644b1895d096e0ad203ac967005e0cb42048cab0d4e382448c8d1505fe01d40558b171a4a387c5008dae80eb2fcc6f18de9005e2ed46f6874b18fa2de431a8967065a102465586a71c12246468a8d9905fe342466f80751c1224644b3832d081232ac3538a3312c612dc4598b4f1006314c5c48b3712ba14dc1278b2d025a0ebc46c816080eb352c70f8a0114522b046d58b6f1b3a068c4b18ccb19222214266877b1a362d745f88795161e2a6461d8ceb1a022a946978bf316d221ac60e8d7d08c500be2f18967005e301c12b86a71a46258c25b82ff06e6029c050857f133620245c4896500ea02dc4b38b13005d02de29a89170c361fe4457887a80eb2ca44ae402f805e259417f807516921c9c0c54075805e011e3538d2e805f2fcc63e8de31bd22da44358deb0e962de44a0802f1ab6259417f89671b523424353864d008e1a2c0558d2909be137458b8b491aaa2bec6a0872704d235f42ad84d910320044181893b0e06352c03a8ae710d625945df8b0d1616142445e8b3a80eb06fc03f82071b9210344428075016e087c635858b1a4203ac035404797e631f46f18de916d221ac6f5874b16f225740968d5b12ca259c6d48d091afa0a9c6be82ff12ce2fcc393826104d2099c0238261192231f46f18de916d221ac6f5874b16f218d43bd8727005e3424353896b1a362ed45f88bbd161e310c3178c85113632645ab88bf154a10f423184b710062e2449d8b09007220dc5b740479a96179403f8dc9081a2214341821f18d6162c1688d21008e03ac05b806a854f0da44f680a70142352c2bf855b1b7a324431a877b054e0b3c37c42a792ca156c5f98c7d1bc637a45b4886b1bd61d2c5bc8d5b1b52342415345e592ca156c3268bf318fa2b9c6f18de916d221ac6f5874b16f225740c7802f1ab636a468486a7037e2f8c45e86c3188e168c22285430eb2203c2f2418b831638424a0c02f12ca0bfc57a80ab09be137458b8b491a821c9c40c89130d8611b445e8e050a96168c3818ddb0f92127c3b1891f1256142c4a0496b85fe259c592896b110a2d224b5c967081a0bfc1038dd500fe2574096832107d20ebc5838b2507ca258c44289191c0e12dc5a7899b16ea02dc0c4494184aa120249dc96512ce0c8445e80390eb236dc5b848bf99be1f1c2ef8cea9137337c3cf879519d6133466481568bbf37d42ef8df8901f2c342878b0a82a7200c0a98b88859f003422682ce8eb3114c58f822c8da70bfc559465f9922318c2d4c6351875167e1cc8b1509ae0ccc667450398162a4a231cda912c6374c549842f132a28cc5b0444d9bd6032c59e43d7954a36a44b543cd86aa02ba0acc3c101d30cb4074412f8d421af432286d281d304b465a40e1805e1a9c07084b70bc603a40368917025e03840748917005e01b419684b70d4e11345948cef12ba118c29a8b8116c904be4018e1f158228045d78ccf133103a623b802f01c204bc2f1832d0782137405584b70b721a9c5898d4912ba200c23480e9183210244d682ff07ca34a432f89190a0617b40a9cdc70dce0c0a097c0e1096e00bc2dc86a7065a00dc40184091956047640a8c6d158222b46b48298806f178c01b40e1805e1a9c4b18409065a038426e8c070faa34a451983e50e4e202448c83d7002200e40368d8b1b7d038601780e112c6178c19684090b721a9c40a80370a3a) (ReplayFast.packedGroup 6 0x1c9c153415392ca156c6ad8635192231f45e48de30c9a294c1e6802f14c237ac68d8b9b0ef611f45bd8d4b02a61a3c2b48bf316d22fc43de8b0f0c5e25b457d8d0318851f063e0883d989236623e0c08d0c6a32445e48ae71bc619345298c7d02a60f343488bf316f21dec57d8d0909be13746be8d4b005e29846f58d1b17e22c3c3178d9912ca356c2ad8819117a25b452c8c430c0626ca0acc08d0c6a32446be8bc91bc6193452983cd0d4e31f44b18cdb0f2e12dc40189170de625745b4802f0b1e21ac6cc8b7b1bd62594361854b117a1ef468d8b9b0ef61f044b181530f2e36644b283cd005e22f43618d5b0d221a2c5f98afb0b8a2fc468181588f832e24222822d0ffa2dac37e8d90811b0f342f186a704c2148c4b2808d0e9324b4180812b0d86152c38282cc811b0f343a48bd90d4e28dc36182fb04c2178c1f48d4105aa311c05080a719de2ac42bf8273158a02341ef470592ca098427080a1014e33bc43a857f0e0a2b1436c408d811a0a8a291cd3b0a4633bc657474984c20f34353896319b612dc40189170de625742c78d3b07d22cd44b28c47146e19e45c48cef033a08b43fe859f041a139c5b58d90854f1a9c1538c46879b0f3423e44bd98e633b21e6c961026e12f41d784a706420f341d044bd9bc62ed46f68bf512c204dc41e8a610e9231f46748bf101ce121c2208c43190a327c53b87c1189212f23e0cd4b0152342463e88431a8225946ad8c910ab618d43dfcd7d12d9172e4ed896a897f2024369437f897e192454742599232317a0a9c15304b2172c1bf8c488f7322f43838ddd087e3204570822d0f7e05a441188190f821ee4580830312891efe45e87071bba2b843fe822d0daa1efc0b4437f887e11f4353832d089e178c6bd8c41192a30840958d15135629146b58dc30f9e0dfa2e5cd9912c90f8e1418cca857f352c2e5415382a609644e98b2516da10244b285e30a961b0c4408d630642129c1f0891907c625942a585e30d86358c44080a9057e275e17f8d2487c72bdc23684dd0aea291415fc96318a621445b7415384b232040a987270e461f545d08b9c82a7096465a802f14c2378c6f581530196332c6cc89651afa156c6ad8d4b1422337c31a8c9118fa0afc0a98963054e096215fcbf316f21dec5ae8bf1161e342459d42a785fe02a46cc8965117a32045d086d304d2202400889d704e60a0462e85e31b2a152c36182a682a709646cc8965087e32040a987270e462c045d08cc282a709640178b7b196a2b0c5b487bd096e36644b28d7d0ab610fc6ad847d1a96378c5308deb14221a9c31a8c9118fa054c1f186a7096e00bc6cc8965087e054c5bd8ac316d21ef46ad847d1a96378c5308deb1422320431a8c9118fa2c242ac8afb01520bfc681864f17361dec15f89d705060b4215fc803096e156c66f8cc9172e34245ae83d7016e0b3c60582bf18fd0f8e5f98b790ef62bec681864f17e22c3c0ac862f1a0a31fc13d83e282b3245c379855b1a96337c6648b5d1a1202dc5c983d7188615640ac86f893af36641f18a9084b309641908b2713ae257466dcac312c5275e12c8961075e0c8409b83a1164e0f364b18ac30df20f341f0425988fa308c12c8963176a11046f18ded1afa332c6a58bf5196a18d46488c7d179219345298b790ef62d746cc8d1b17e202dc6398c4301d2334c651841b16c231241a0ccdf099a0d02220cbbd173e298212ccc23196a341c624879712c204dc56186f3122e200c25b89d7065a30b414380af135621bc393874119b635a43b484410c1e096430944418de6245c2968533088208b2683cd7d1b3225942ad8d5b0c6a32445fa8c7d1bc62b0c5b4886b1bd628445bc877b1a362fc4587862f1a962ed45de8d05988634244b64d0395ce29844d98be313e32c3458589f10a121262676ca9919a62d846518aa499b309cc3f24cb585f609846a08b4516922b1c542447d88fa2572657cd8512b932b654b8d4a99571c7c69b4ca3899a30ba639c4cd0f3531465dd8daa8b9725f46338c508a63172c298856918e5322e39389aa963f334c6738aa50f3610f43d48b1e98a3106c5b04a219be62882627c27f13353136673863517952cee4b18ccb099a2cea61bcded14212ffe5bd895d16d21ef45ff4a879a9e2bac5e38b81140e3574625855b150d2d864b28d5b16c130d66a58b93816e31f46488b0f19be18d40748c8512da22fc6698d6d1ade270c5528ce7071629ac5c94bff97b628e45ff4c2d826e36d460ec80308ca00442fc87271495120e45e854b0905302e0fe80a91a3d2b0e37988ab15852a464b2854b117a1b0c4b3858b16da34cc3818a9109860ccc1f04bff95ce2f6c4cb8de71b3604643014bfb9aa22baa5e3cadd0f62156c6ae4a9789262a5a5e2c4810ec52ede2398ca294c3378c5304baf999202da5c9cb2317031e6c54a8a991a9e1ec46b08d7716212d86591855b165125ee5c988ab0992277a4b6cc63190a226c64c8a9916ae1ea445f896c915f22bc4b0809303fe11444bd81bb19b92c7e5038a95163d2ca63d48b28963f302458f4b11940e2c425a6c9cf18952cee3ca8c3b153225f43d48aa5176d0f5e3ca897d15320f5a594ca07163f35d4588cb1118952c4e1338885191525b65038aa512da312a543ca87139d2c4630589ce92db25b44e74ab79a9e2ada3d5c42f0f55)) (q (ReplayFast.packedGroup 6 0x226c4e189b70bd625946ae851f1a96106c3d489c31afa0cb45888c971aea317c5918ccb19a60d02143c13b011a259c37c80eb005e2eb400680e918fa378c530844d0c6a37ac50880cb1736039c6488b0f0c5e226c64285df0bd61b0c46d8b6d19be2c244b18ccb19a6339c2678b0912c6133466f82871afa0afa143c5eb0d86236c19685b5145d03ae15b8963027618d46488de30df200bc5308deb142231f40468967050e06cc5f98b790ef62ed46748b3d161e18bc4db8749122e22140758d5b065a0d564d5836f159d0ade09d86351922378c37c802f14c237ac5088c7d011a259c14381b317e62de43bd8bb519d22cf4587862f0e922c1c6a588850ab6337c266879518fa324458781b30d4e18d42f587531a121f5454c8c47130235f42bc800d190a03a44b688bf1ab62a94036832d06ca118c64b8c1d110d0a1e66f813b0df200bc530808d12ce378c6f58d1b167a0a1c66480b712c61d2445e86c30a96200c25b83550ab225f415b8d5b0c6a324463e8a1117361dec587862f0ab62b0c684800d01d235f458f43558df21a9c64d42b7827618d46488c7d1bc61be40178a611bd6284468d8b9b0ef602344b38b3d161e18bc66f8287199202dc53f8963100619345e4874916f61a9c2f5855b1586245c1968e091a122da40068d1518a62ed43de8c8501d222fc6698d7d154a339c21e82b7122e01b40ea87a3185a1efc1b28886856f2fcc38987ab162235d45758d4f1a960adc1aa8dab015e322a389ca950a0626f45fb84990e251efe0dd81b910d90a1e1438d5b19be04ec31a8c9118fa378c37c802f14c237ac5088d1b17361dec0468967167a2c3c31784cd0f2a1d242a586a70bd6156c3df86f9011a259c0eb81bb03721f741b447bf97e634245da8bbd1886321407488bf154a10f46be896d08c6352c25b8917099e18445b6884d1082219a143ccdf027618d46488c7d1bc61be40178a611bd6284468d8b9b0ef602344b38b3d161e18bc26687950e921a9c2f584090a3e352c036832d07ca24645da8753177a0a1c0eb8a1a850f2fcc6218c8501d222fc20d8d09154a35f42318803096e2b2c14182871a5202bc6238b891b16372a3a4c08d12ce1d240da896508121d964428acf04762fe2075c963096e17ac3538611136203aa3a4c967011a04ec37c87651bc600bc5308deb142218d46488c7d1a362e6c59e877b0e9233245ae8d5d0f7d1d265f98cc9027618d46488c7d1bc61be40178a611bd6284468d8b9b0ef62d744b184b71aba25943538e09176a24645de860f188603ae66f8cc901d2334c6738c7d19222c3c64288bf016e29fc4b188031a1235f45c98aa51a9610f407587488f7f06e40dd8cc912c62b0c684800d1afa21b461a476592ca259c046876508122b3c606823b036a221466c8e088ecb1d946f186f9005e29846f58d1b011a2cf44b28a331a96357417f8af917e604ec31a8c9118fa378c37c802f14c237ac5088d1b17361dec587862f0d4e02342f58bb50ea62ef46018c431a121efa3b2c08d0bd6259437c86a70ea607540eb84bf05fe34946d588ad0f46292a38fcca3154a31cc20d871f19562a1a3a9c4b114b51d266048a9716511be604689611c050bbe4de8a94854f1bbc153413b82760bbc2e5c95d116609840558752827704ec17784a703061a9c25b8803011a167e2f58bd917120f5e48b8d52827702344b386f907ae1f5c09d86fe87af31f4046896705de129c1308b351166003464285cb17e6378c0178a611bd61be45da8ce917e2327c5088b7901ce29dc0da84b710061a9c5c485eb12f2356c4b28d4100820bec16a8d7d1a12337c6a589170ab6317c59b855907ae2884664816904fe1e645a389150276167a37ccc7d011a259c17784a704c22cd4459800d190a12dc40186a7171225e46ad896505f60b546be8d091bc600bc5308deb1422172c5f98b7919be346c3618c4717e2111467780e7193e132c3eb8a771a962c242ac822d07ae167c51080af04fe33222e5c4a7011a12f60eb8d40894f25841f442a78dd20a9a177c47d07d2259c4b082ef011a34ec25381b5036e25945ec82610d4e17ac361892d0a960c041318a4903461c1419c84ab1af2325c062cb89104e0312253c96504c21a9c04683cd8bd61d22177cd7d07d225843538bf312ce332c4b1808d0bd631f46f18cdf005e13345308deb14222de46848d411a7602ac02080a712ca356c05c86ff1a96346c2ad898117e20034073815716ba0f5a176ccdf099a25f2153c5350d6615ac44685ca84bf258c66584bc84b3328c5528d5d0e3e32ac60484cd1466352c5c040eb9bfa2a5423285588173003c12f40b19352265c4ba408d92ce02c404683cd01d6178c59380b912c503ae19080b0817309641f040b1879a0234058808d0a660ccc1968965112215040c6876510cd02c62f18d990df20f7c4b28b6d0c8e1832046c08d079a0c8435384a712c612dc40189170de6163c59285e307c22e8c3088299069e0d5442881bd015e06ac39383a2811b02c4046844f189102c63e082a7011a103437c8dc90b160ce45678c7f05fe1a0c058824104860bbc05c827304f231ac3f240b985a203ac05c82ec8f83023422742a7811a098437c8dc902b30ce4524408d811a20f20a9cc4708e616cc4ce408d811a0f346cc87c10d8634240ac8d7d0bc61a9c0a986331742) (ReplayFast.packedGroup 6 0x3408688d887c30f5c664863519220afc249828687af00bc63b4259865a356c12c80b086f70f5c01743659b922c4c017410d820e0432058cb4d01610d4e223802e8117022c0174341976a0a9c5bd836a867b0cf44b2406d8c6a324463e8cdf161e01b404684cd175d0cf62b4822d13b611cc19e834c854f0a9c017431592ca0c64039837b13b9043608688ab06290a1e6a58c910cbe25f455289c51796339c54a8ab7178e02c41a08c4a82770a1c6738aa516461ec40588c4b139e038409d80ea857f055c4e2897d17962a946738a95057d0cf66d28956856f0bb415b42bf887a30243d580b101c22d3215bc9c506c909f66b182ee811727ac23e813711260afc323808b12ce272c4f687bf0cd6305415b408b857e191c449847d026e09f4448853312ce19a463b896310a6245c37983331592022c67882690cd62dfc2f18db8857f224c23e8137013a07ac6ab833d075e1d444b389ed06421efc33586690e4e0e8459385e312c60f8460a8803057e0d4c30680af006a166c6e043ed92c6178c45e854b125a1c1c61089ef0f260dfc6ee86450c96123c3218a13101620343e78895121e16ec225433d854e224c45e854b08fa04dc04e81eb1aae210c624896705fe1d443348d2518ee258c56589170de6200c5d0826704d219ac16385e307da114c57082ef0cae22b452b8a810a6e2edc3ac822d0eaa0cf46ca43ed8c92358c51a880116da30421f1c963096a1f8c2c743d788ee269a1a9c0af06a6295a1b2ccdf1992313452f4341939e0384075855b1aba26ea18bccf319ea15643fa81d318a90afe15382bf090616d423988d8862b119c2d0408b90de33c404580ae85df114c1ff894f08e62c7215fc2a70a96024c6ab84831102358c2398988856f178c30642a7915e259a143cc2f154e2aca13ec89115a100be017896684b32c8c07041ad825637c2017c02f04ae06b460386a704b2097e1b480a7014215fc5698c4684b32f3c01741ad805e069e5e7896082a726ec075413b98060bbc4dd412b9486368c27140eb9aee2a32070cd75151902c66be8a06811b18bc53f406d8c5e1e5201fcb8f1722069c0d6402f805e03ac383803f011a259c058811702121be42f588bd0a8226e403680e112c6325c62f406d917a1c1c08b81090a8226e46408533112201b464b8a171bf502c6017879708fa04ec31a8c91011a00fc4b381b317e631f46f18bb5186e2de43bd8ded0df200bc4db80eb19021a9c2f584cf1a9610fc0a98723104a29146848d7d06062024255812b171211a41eb80b116d20034665886b01d22d746748b3d016e097a0a9c6f901d604ec0178967011a00fc21f81b7117a1c1c35385eb1bba02c43dc84b10532066c6c480ab060608d444287eb10d2054c23d84771c16145a058c13b0c6a3244046803f12ce06cc5f98c7d15ce378c5da8c3716f21dec2f586f9005e26dc2678c8107ae332c5ae853d1a9637b457d832d07ca325c1f783eb1afa02c46848b69001a2214105886b01d226ac4cd851b19d2334c1db82d916f62cf44b88b8b016e069c2728bf70e3d054e09d802f0df21a9c04685eb133a0bfc2298b491c2504ae37c86a7062d03ae017879701d6023401f888512cd03ae046803f12ce25944db832d07ca06d44cd827d07d902c635385eb08d215a429a896b016222342e68809104a3712058c46911562504153848c807f00bc3cb847d0df200bc36186a7011a17ac01f87270e4602c4095887509c20da2058c03f0e461c9c37c802f12ce1b0c64a86a7011a17ac4b2832d135602c41f883af0f7e24c4439837f188e0c0c2a28dd908e608b43918303104a202450c86a70a5a2a8c377883b106e1cdc065c4eb0c1d02c601f87270df2023436186a70bd602c467781d906d102c64b3813b0df200bc64a803f12ca02345738de30c9a1c9c196851b14c2113431a8c7d1792294c6f58d1b1736039c6488b0f0c5e352c4fb884317e62dec4d58825101235f46848a191a3a02c4086880f08ca26a460e85a115f6332c5b4800d016e108c0748bf719a60962058cd0918fa294411686ef0e6e11a40068c8501d2177c3fc8c4f015d00fe37c813b005e1b0c04685eb007e308438387930fb2123a01fc03f12ca28ca01fc96712ca0cb437c813b005e1b0c64a864d1bc62f2452986a70c6a324404685eb18fa352c4fb80b113ee114c353812d140236ac6288b6f13c609a4133803f12ea0b1c0a940b196f629846f58d1b089a2e6c0738b0f0c5e032c13482671b662ed41638c8501d22fcc2ef8d7d01d633bc6238d0915f602c44558bff16422fdc66a82591c120f8c69440eb811a04ec37c802f12ce17ac4b2832d13ee35f45da8c9508a6320463e8d09016222ac523899d08e629441eb87f88163023437c802f12ce1b0c4b289f71afa2fcc64a8453190219345e48c7d15ce36ac5b78d1713c6332c01f86ef0dd202c46698b3f0c0609645b48314819731444568cf11bbe21cc0ec874718b500fe35385eb08a636ac6288d17101213b437a86e9060608cc29687dd07e600fa017c47d011a17ac37c80eb057e258c046813b0df200bc4b380eb050e31f46488de314c2113458786a70a62003464280e9117e18d46f58a1101962e6c073862f113614cc4db82b71122133c6a5841b1a122a940368d7d16c10afe48b8c5e80db01b41968c9703190ade5878c85117e))))) (q (q (q (ReplayFast.packedGroup 6 0xda4393800d19e60f5c4b18cf50ff600fc22988030ab2268453586351922022c5f98c7d05761fd432682a716f6196c14e8bc914522de43bd89610d8626f417f8d0912ca10246cc83411a362fc403680af12ca10241968cf3005e2c0c17382ff01162584153807b052a375c615833d010a01841de81a1130902be14d847f1bba139c0578db315f604aa057c965065a0f5c4b189a1011625846e58cc9016e10246ae824519be31f431a8c91138a0adc5e58aa508221bcc09d873f1a9605e418a403f811600bc4b383d712c6003432d829d12c2178c361858d012a092c46d86470a7e2db4320808106f600fc08486dd01162584153892b1406174c3548316807f259419685b518bd00364b3802f012a0da413487270aae0f5c4b1880301162584006803f117a1c1c6ee80af022e32542a089b90fdd00fe006802f12ce2eac04a836904d21c9c2ab83d712c6200c581808b12c225941968e091b3e246464a803e815f1c9c45e87071bba0f5c4b18449015e0d9425c8b96815f0f5c04589610d860fb201fc3d712c6022c4b0802f0de60f8c22987410e7e2294454803f118602bc225866302f2059c097833e815f1f4c3e8848e807f0f5c1f18c8f18b61f44225400d805e259c5d58c7d012a0da413485571a120f5c664808b17e618d41538b7b1922337c14e8bc90c9a28a45bc877b16662bec52181ad1a362fc405b897d154a10440598d0907ae332466f86351922022c5f9802f12ce2eac63e829d0c9a0a9c5bd8bc914522de43bd8b33001a2bec0d68d1b17e202dc4be8aa5082211dc4b085e30d860bfc04a854b016200fc12588db09362db40408352807f259c1eb8963100600bc5d58b0305b60b9c04a83690e4e337c14e800d08e62bec0578d0907ae33240458bf3054e2dec0d68a431a362fc405b897d154a18d46488c7d0c9a2f245148b790ef62ccc4b085e30d86258c5b6840507f610246b1803f1ab626240a98b69150502be1ef83e5123202ba059c9651aba366405983e081630c8412c400d8162022c4b083d712ce0a742f182a70d8600bc04a836904d21c9c5d58963100600345b6840911b6259445e82c30906152c30685bf1ac609f42cd8759115a1d8c0bc87030e7e21d437a8231168e15fc6e5400d8162022c4b083d712ce0a742f182a70d8600bc04a83690e4e0bfc4b18803001a22f4161854b0aea16fc08682a70a96022c4b085e30d86258c4d28e151ac62e642da8703066624ea086c10d0212046c46d849b0b0a174448f892b0102315414d86a908fe2f12086c2a7117a022c4b083d70d86152c2df82c319de120c017809506d21c9c17f8bab12c6200c22982ef0eb21d8c45685d908fe261415e8061185500361eb8cc919be18d4648808b17e600bc4b38bab18fa0a7432682a716f62f245148b790ef62ccc04a83690e4e258c4018d0912ca35747048d990682246468d8bf1016e25f45528411021a022c4b082a7175a00341f040b187ae332466f86351922022c5f9802f12ce2eac63e829d0c9a0a9c5bd8bc914522de43bd8b3312c2178c3618d0912c602c45d6899711b62da45b68313176a0d046ac89531a3627f457880b712fa2a94143832d1a8a317a058c3d71992337c31a8c9101162fcc0178967175631f414e864d054e2dec5e48a2916f21dec599809506d21c9c17f89631006342410489e715f606b468d8bf1016e25f45528411068e02c448b82a707ae259c14e854b01162fcc5bd8afb035a290c68d8bf108e6332466f8635192200bc5d58c7d0c9a2f245148b790ef62ccc4b085e30d8602541b482690aae342405980af16da10246b18d5b09960afa058c54b1b3202c44e9825907bd0d1e6848cdf07e508263938d09088e08241f988c3011625842f1854b12561834700859b02fe2dca104c2690e4e34241eb896301162584153802f0d86178c2238cef0ad2082468483d712c622f44b28d99122e0432104c34703ee22e410481f1011625842f186c307ae258c03a8ddd0ec62d04116876b096a10c41eb8963096a022c4b085e30d860cb42048d991a8a1854086858f0d52065c687443192ca127c4008479172d0d1e43a823102fe30ac2bf854f00c20f7c6a2810d0a9638542df8759134217644c242879ab6054a12ccd4b0ab62b7412c40b1811625842f186c316da153c6b187c902fe10c43c840af9a12337c1eb8cc90c6a32440178967175631f41538afb148602541b482690aae02cc4e28bcb19ce2a5414e8727011625842f1896308e6200c46c8bb517e619345bd8bc914522de43bd8b33035a346c5f880b712fa2a94208828702a60c846ad83af054e2bec5bd8b69187e34241eb8cc919be18d4648808b17e600bc4b38bab18fa0a743268bc914522de43bd8b33035a346c5f880b712fa2a9420882ff012a11dc658896309261eac05880e117f61c841a3871b015e2fdc1d08b211bae2f6c5f4823717c1054e4e28bcb19ce2a542088c09057e1ec4656815301610a76017809506d209a42ab82ff12c6200c581829d081a3724442836514ea1fbc3ee844f0b162ad403284b9017e02f4199839707221bcc5cb89651132216a223c08b12c20a9c36187271a1221e41f9c965065a10246cc8d45021b0f5c66486351922022c5f98c7d0c9a0a9c5bd8bc914522de43bd8b330682346c5f880b712fa2a942088d5d12ca25842f1896307c2) (q (ReplayFast.packedGroup 6 0x27fa3d7c07f05350016002822a8823249c20847ad8912205a37ac7ff100e25ca22cc6f5148a1b6a18fc459063d04e617a83bb0271151e1dd82f50a8d157e22c855e8f47201c34f4791822a1ada01fc15d007e058a3c7c31912c91df62b6813712b919964b182230ebe1b9c2b1414d8296053410f46618cca198411646bf8e06268a2a7c54f141a1afa3afc7890f16088a3aec9270d2f241c34b4755812a034a147c963067e0a3a3a4c3c7028e0e6239bc5fb125223ca38fc9270a9618fa38ec7fd1042219a31cc8210ffa217a049c961012607fc31c4719813a25da162c6490e320b12333c6490cce1c660c8863c82571d8c09584528e2714cc387c6e910b11c3611e82fb05491c2e4f484fa8df312e425b828e8dcb0f041d246dd8e0e2222240c6b10d7212022e9c6b30ba51a764b0869d1216258c368c2ff127d1a8e02f87dc8d3b258404e8d2705c2258c25b84e28d2f208447b4695924e2592338c927110119a64c187408cb3102c1f346559ac235c229fcbdd0caa2f7a144c3f70511096612c8972874f0e9c20f444f97ba19645ef4199837a066435f4125889e04942b1451f8a7e147a32dc1af0362087a328c1f503bd190629482228c7325840f5812903bd18de040829a8c6318f44bf461f8a42088a30ec13b0c2d176635181790a7916ee1e085ba8ba714bc30842c188b60b022e8c13711ad17261d784d08b77050c1cc45b592c6245c27145a189ce0e722cec85f0ffa059c0be85948b3314cc4518856847f08fc3ed829a8b2f25740af899f02c90a4e4b1822905560a4a2c7c4e7077e1d722c6c6e50dee1b6a2c5c4610581082642f820910b115564b184b50c2a06f435f44d3813a1f8219ac337066a087a24fc3f107cd0bae175880512c51226414882b0445112e41487ca886f25842b486a50d350dc66a68d5e827304e45c342a7812e15546864097812e134c67d4097812e127c6724097812e1224668409786e210dc660406984620a9a031c231012e01a40d88062883b0004077844a861b231c386404b861a012a082c41d0209157e318855e8b0b328465c45739b9a37422afcdb10ae515766d68670863f35fc18f455599ee134e670849f999a122665e84379952194218fc31f1b2e187c6c6431f89a63682164c82b0a5a17cc29041ad88a608b439f81ad0ec503ee4b08137059103de119831f01f603da021c04308ee1222193c231093d04fe119813f022603da146c28d086d009e26e802681ab0c6419340d181a203521f6c3ed12c109ae13588ce84df09bc49a45538d2a25822a7c7af12c51256122849485270a4c4b1416582ca257229ec59d12b9147e32383d68a2f07f40f24515924e17ec1d844e5840e010c0664457845e1c9423a845689c7258c37988050f59136e1d784e706320e8226ac905120225ca268c3c7025a0e92078c16701e21cda1bbc37712c904f6484813c899f0ab4154897086a7242430e42538a961b0c1a94225921217a447d4221846a094c1128220899712c430d44a592c612d43fd849a893f1e2c25684a4893b242c30943859ada0e146b7449b92c6163c50e87b2825716f409585c0876323cc50e88fa87530ea41d8897089230fc419083e6891322f42de44798a22144c4b94027895a13e2012c895112e25ca011c4530e75007600e80250046009c17f80d4889725942a4844a88c712dc4b1444f8f6a258a226c707117a0f0a0fcc1f103f21ce21f1c91d07c5112e4b28927067a136a223c3b912e110de49c895083bb26d40ee40d1931a0342219c8f7141623f2013c025004e263c16644318dfa08b2147c28f12c510ae490891b12e510a64ae859903a6165a148c9650dfa082443f8a2511050a3e14789bf052110862a5887c88230cf447943f3924e12221efc78f07bd0fb634b8a0b0d390f963b688a70e750f8e491897287c317fc2fe822287bf1e3411143d78c82282431c43c38ebe28643ae437b8de6241c42c436583f2088a1a9c5fb124e18da193c32705d10d1e1e083c30b790d064948636867f0abc155822a867b20bc41882228637119c3b7873c862f0c6c1f3431592b61c2a081c955020501264ac804885d32594492870710f90b6e03f82bf860e033215dc6450c8e1924325822d0efa1dfc4b942b785d20b42153c06900c5002e4a6800a853b251c00542959286002a143c933001509f6466800a84b3232c00542519192002a126c81f0015092640e800a8427206c00540078e3a001a104c719000d06b6387800683431b4400541538abe001a09dc55d000d04be2aa80068257154c00340038a2a000a092c4d5000d048e2688006821b127400140f18922001a000c003086e0002077c00308660002004c0090856002a059c0090852002a058c421001100161288004815f0934002408b84920012042c213001101b6092800480c3048c002405f81e2000202cc0ef0001014e02f8000809f0164000403f80a60012017c04f000900a60148000804f009c0004025804a0002011c0230001007e002801f000d00660028019000d003601789eb005e0254006895d011625843528c5907ae258c401836917561c9c4bd400d805e02541eb896301162584153880306d22eac393800d19e633d43fd86c3007e1564535845308e6268403088bd0a960b0c2e48763176e33bc2ba8703130a2e6407c8dce80c300bc4b38bab012a) (ReplayFast.packedGroup 6 0x12062f48137100629341cd88ad0e822dbc3b5876d0b3619b40cb87f70d721ac424083e30d9218f23d6c961026e1eb230fc8750c3d231e5868479161503c623280f109fd230e106822c90470b1c0f581e48fc709dc15046dd8a96083a01dc965124a00ea22bc4ad0ac5107e5ca830308ae088a1b8cd511ac235dc305855f16a20dc420f45738ffa1b721d5cd511ac235dc305855f0ae60eac1b8c6c7063e35c46b984931a960dc23a1c8751079139634184e48abb35c42ae469985c2138a245c42f091635942498d750f761d0a302c9630c0a1a62034c013002a01a22b3c0ff0bfa159a2b9cb5b0ae5174e10a85d28ecf1f8c3b344bb8976258a2fac5f512c51e1e3c38b7c8947208c251445981ea03fc22c45e781e6179a1bcc37912c9040e29b8102915f1de43bb897e88df11bc16048a7840a11b2451cbe70e210f260d981fd0791210e4218972914314e432943a78c160c7c1d347b58c16157231dcb410c75036e06c80db147d16d62da8b028aab1b0c236402b842a00ac50a8554862b11fc18a42e585ca0b7408a42d385ba0b4a072cb0d01ca2c2a2aec55f063e2d6c2ae857316b20eaa093c07f0f4e11dc09344bb896a1fec25d412785361ed423f824b08a61d8a088c127022122763e586bb0c2922665a08897908625fa449c965111e1bf436b489195f6100a43fc1e703c9059e27c816709f9133e26786de90c70d841af838100090e266b683891add0b6e10382da806b106429c4033806a00cc39c4589833a1eda120c58905360902363c55d16b117d648385f4800b0a9402680048c4f01fc272423984721b1a2a3c5470c4d207623f829a848f35b41238d6e8fdf01dc4c347a780fe1fba378c6f110c51ade485881c810b076c04284f28ba71acc2e985558aaa08b2342c1fd0152076a290c5450a411946040894a886b2dec21a40c3896e04f2060c0c30182057221ac4350ca10e9e2af855d074d194629c8a39080518e6084811716e117d637985628be7042408b85330c711736378887e89471bac38186da833308540cc822c8873200c33243bb894613fc235815c805717cc2fa8664803b0074015425992c2079c328424d849a09621d3cb5b16b20e9a17ac9651ab635842e6404988ee0122153ccbb0d0a2cac153409799761a1459587a70872262c17a83bb012e342a187ccbb16720c3a245cb39091504e634281388a8f1a14595854688af117c22b4135860604d201dc7070dad00ae01d802a8d33085459843518bd606cc132434f815602a434c428b8cb6134a123c389048e22820b2c909103901b61a7835105150186036806102c9042e08580f90d6d220e3b4876f08a61a7e2588b368c8323ec34f842a8c3b07bc30e445d88ba1902436c6fd10d921fe447886080c701f4031487d8e361c82436c4750ec5083610682190da91fa613982a4873b0ecc1ce472b8e521cac27c47af882a1eba3abc9610be209922f0ccb30bc232946538775190a1dcc0488af0898b271c54943cf867e28c41508077045504564b184b710d903de08a80f6854f1e9c153430f8f4e1d2c5eb830f17d61d5c600877b079e131455c8795193a2a6465987a9198a1fa4533486d92c6242c2b1476785420a7c185847f0ecd164e25b859290bf01fc502485b8a8a0b2220bc409082e23ea42bc46912b9214e485878511ed1f2e0ef81dd0f95119e2fd8939124623e21c5c45307fe119c4a7438987120e2c11545c388e6170a2e6c55b1ae1170623985cd0b81159e07780010ace14ac2a2883c8cab353c32a45498a921482421c50d08ca13da41ec4890c3d023e2f8890b096e14dc353861080d3023c034459392161acc2f98aa88b2316442c986108fd3335c6ba8ceb1aca34045528a7a8f5b258404e81eb03bb25840ee81de8f1f24bc20486cc8f1b249c2f4888112be18fa38ec90910b11afe484888c824713ec09184f884b7096c67c8d10854f10e44c582f507760a9a12dc25b14c5179e07a87ac8bbb1c744b2405982e201621d1c8c5117a1e3c1d1444b8e461afa11fc417047d0e1e3c6844a863b0c7411d87e8870b35b46b78385070d153e19182270bb912ee2a789628953179c25484bb0d25088618e823b044108061e28201084d20ee49488f8903f0cbc198821e903b17c447a416782ce08b240dc45315591a5e3c289250d2d201625b86b306a520061d6839a8ff3151454e45c38b9a170a0aac17d02aa171a3f2c1b30cb102962f487e4813f027c052821e8e6b22746b744a389fa278427f448b9a96353c6b387bb0c42122c51e84a30e6a130652a860a826b179c2608944826304c409a821e8bff02b43ee414f898217fc1a0405980b200a40a747f5881a124229fc96510420d763fe842486b70d6c1ae829a889f14fc227822c870f0e1c4b84661813e29f2048cbdd0cc22f7a047c08f0122087a21dcd011aea344c6b2843b14f51fbe0668993019d1fae2fd87e5925223fa3f1c2a113820a7a076c0f301da1f8c4b0423d88fe08f436a47e38d4a21942a947db8be2242c47f47d78bf6249c47f47d1921618421cfc08100fe094a0d4c56d073d06960d281a9099d0ba645e82e88e1f088c244870e8f931f244b047cb840a18fa3e4c6c3086d03f607e87c192121842355c6a50d56057a3dfc10107020d623dac7b50036162411547b9924e23ca3dac0d900ee034a3d9c961013a))) (q (q (ReplayFast.packedGroup 6 0x83c5d0826704d20b1c486820511de0942107c1271b4e258402682ff1afa02a4166837304c2083a090c961179e049c09089610efa0922128c965124e152c1f9871f0b8a0b5a107cbf50c9a2f245b4831306222ed45e08bd517d62fc463e8ab90f0a031c3a6842d19be342450e896116f62e1464886350ef6327457d8cb301520a5c3c0836908321c9c5a98bbd15162ee46428c9916ae2ddc67587a10f8e2a9421e8995184e2a4c02b87170e2a30cc13d8ad4824325845e7896107d22584093878b09ce35f43be878519be01344b289271b4e25740908635192231f44b0812709ce35f43be878519be01344b28927143a369c2a5895d11ce109410782bd040a1b043648ac70f66077c1b486bb0e4e200c25b82990cda28545b789990c960a54128884282430ec419e814502420c9c1028ac70f66077c35d880314e10c9e3928635192231f44b2871f057a166c43642bd8c9a2f245b4831306222ed45e08bd517d6031c3a68bf517e210b43bd8ab9193a32cc3c08d0912ca152c5bd8b850f1a26a45f68bbd15162ee46428c9916ae2ddc67587a10f8e2a9421e89951526015c38b8715186614e43de404d93aa049c02682bd0f161e2443a85fb064e11d415243278d861e2c3c48875068e1514566875e857b1e2c3938a450fe608cc5fc42a58f161d7c24487f8809b17a4093804d12ba25844ea80d1026e092625b86f312c202a41b4872704ce09a416381e30d76030c14c875f0b362bf2026c9d50492352c0938da712c22dec4ae8d7d01a20efc31a8c7d192225744b081370de6200c3c28d090f121e2c50e8bf516d20c4c5c28bc90622031c05482ff06d20b443938bb50c9a12dc5e0874d16f2013457f841916a62ef41c68d5d0a960dbc1b68927113a0af42cd87dd15fa2762026cd6d1ade0d7c1b0804d054a29bc13b84a484932754093896112ba35f42e889f3026e03443938c911a121e243c58a1d0f0a369c4b080a9096e1bcc31a8c7d17ea2da41898b7b170a2ed413d8aff08322d4c5de8a8b17723214124854b124e0c9c44e82050b36077c57e86bb0186088a193c2ff0341092664c8b5719be19345e48b6906260c445da8bc117aa2fac5f88ab9193a32cc5bb8ceb0f8e031c3a68b790ef61e043cf8aa5087a25a454980570e2e1c541248c3284f712dc379880304f61da43b7859b1332127427a88510919049e0938327001617a434b8964864f0efc093800b13aa23144ae86f3120e24a44018327120e24a41728b95105620a443a841e864f17a447b83270bf2119422f84890f0e12b427787b70fbe2662193c96101a204dc40186f31926323c5178c2485cb17ec47b40db8ac6036a143c8030de6241c19384ad010217d406dc0db0f6d049e093800b037b25942f4875c824f2574093896113aa03440de427b8e821cfc42884f50f8106f624b81bd1afa2dec5b48aff08321334124800b0bd21d743268cdf077e18d4648812717ea31f45b483130622031c5bd8b8515fe10645a98bc30e962de43bd8bc917aa2b645f88ab9193a32cc3c087951b4e2ed45de8a8b1772321464c8b5716ee33ac68086cb16421c5438b8057154210f44b48d091525092657d8ad4837b049c34e41a186de0fcc1b68636824f31ec00589d512ba1b0c35381a115a6049a0d0c6a70bf612dc14c86450f82241c3368b8308ce200c3798aaf139a20b46388741106a22a445288f707c61fb444c4127980e03441f6412580f61b7a06dc2b10dbd034612b8ad6816324dc354869a8017002c60b407d92ca24b431c8b7108a6323201dc9651042249c31c881b16e1002e005862319122574634800b982e0b944ae807d001601f41728c8909ce00ec0588c7680770bfc58289651042103448b812508ee11cc3d387fd131a2c0c04a803b0542198c06d80d0824b25743d6840d13d61c9c2518917160602542da8663095e21d404483c302561f0c10281268017308c00584e7092e200c4b2840d122e2e0c2f189cd096e2abc35386110c2a285464382fb166a0b542408b630506086441083e70daa237c1a8400b9392308c40189170de6002c25987b7037a178c092400b92ca208439384a3081a22141f38257122e1bcc17f8497093e09ec5c185f718ca178c25b8aaf0d4e0c0c2298b6f0902184430a85011152211424782870342092436a800b12e5049635382988163245c379812505d62c0a044c47f0e0e2b3a03ec2e500fa245c58184b70d3101f64ae8c23092e2abc25b89cd077e103448b84e70d4e2e0c2f186110c2a28540de8b4b077e114c29b8803077a0edc37984e70e4e095c1ca838f110a0bfc3a086570e7e28ac32c8791108a2904232808901621f74509807d099d120623f87c505490eee25c84e285cb0b9463d419f833e08aa172c4e7122e125c25b8aaf07762abc25b89cd122e200c37984e712ba0efc204863d0d4e178c5c1866d0c1e209c4168c7105fe0b9412b81ab15fa1cfc41a884508ca284c11687670b1a0204111830312950b962f186a70cda1b0c4018481059a0b5405582e50c6606ac45688728c7b102424b8aaf096e245c37989611a7e17a4413848104ce09a416383e705061b4a1ddc9650a9631e44b2854b096e245c40186f309ce25744b081371a7e17a44938ba104ae0e3c1338269058e0eec29f8c74877717a425b88030c9219b40ce849d0d7614dc27980ab0775) (ReplayFast.packedGroup 6 0xcec02687dd0b0d01961208397072202f405f8243010e05740828102809b1e141ee833b0672026403283210ebe0dec379832d12ca0f641b4839707220bfc168893d05d6013463584b9017a013c05f849b010e29b4150458786760ce404c83688b0b11dc0fe80cc850f1aec35384f282f71e2c143413b82f604ea245c6090c090f863348a2a81df03bc1f042d781de0b5a20fc147083d0eae2458960871f0e3c4ae435f86be2582171c0f505c502c6058896085eb0eac17a4337866e06d43c8457b91f6287c47a42a58f120a922aac2071a3d154e2098401031114ee294853a8a9322f426d89648a43122430e818c87c30f842904547904224244434517916e09aa21ac1470a3900d621a803489fb099c134865a89f70c842e444ed8e66114c3988122894317c448488fa89232424517440389da1cea1c6c65b0a2d0d062fe820503fa0d042a2433584c22d12188c6a709f613f423284b10ff90b9629a890904110a5e1c68a230e6d06f62f8890911ed06162f885350d4a1afa06fc92705c9031e10281ff12c217ec236403d81520bfc1688809179e2344472803d08d222ac39d876f094a28bc2588974807b2bec14b87450622031c55e8bc30e96257409b8b691742099c13482c716da15244b184911a9602a417f82d105c22b9c25784cd1996098431a8c91179e31f46848cdf124e25946ae832d14620f9c06f828104e62ed453e8c6b18fe19345de8ce9066a2f245458bd11736039457681bd08062ae45ae86cb193a1e543888cb3153232145aa8c9919d62d5c68089c7154a2a4c53d8d650f7600f45bd854709421c6c3908d7d06e100f609b83c1030e07fc089803d0309152634a80a905fe0b445d0826704d20b1c4718b6d065a0f9c1418496806b2dec4ae8b670b9e00d229ec965117a1b6221bc9610be210da29dc6a50fa114e667f8a928a5714d438e45279212122447f44f58be21a941a944ef88fe1c0414d406980f601a2271c5f104461224296861e85eb356c6a88d6105ea35dc3da43c3911a1874116433588120cd408583ce85770f0c3bb82ba896718544578998895f007c00c8077067e0a82252c6b31719111e1008446825303bc09444a386620cbc04c449d84761eba245c8750aa911c62f7869288cf030c3af413b90b2218409d83fe88b7146c4b2444f85fe1f74165807b130d112e693899b04ce1a0a221c4b30b1213f206cc0d90fdd10b629b888c883f087c3ee8ae4804f200c01343b58bf61ee2144c3b505110af626a82bc883335742458964874b21a41d983a4878725fc3bc82ba824322ac09042d7867a152200bc013002e0b5a1cec44304590b5e19d82d6872b25fc30d438f8a5e14f40a9861884db17c4485826c86bf1ab41af437b915614ac415837a871b17ec41d437382860e921afc3030aa50d262d38586857b09bc4b94147828e0af21a3c6bd0d350c9e39a8d6c85f304b41ce42e3867a29a216bc3c70e920e6415ec141043d0a96417844a84db23e451288f48423208428a41bd99221dec2c28ca5194e1dd464e87731572113c4fe41959ade29444198649099504a629d85271079049e040863a809b10743af403b89ce00ec093800b009a0f044b2895d11de28743c48195075e22b41c785cd025232220cac12700161e2450e88ef009a0f04273803b14b204a450e89af15e62c0a094c5e317061a9c25b8803060618545b1860e824f19345e48b6906260c445da8bc117aa2fac063874d024e31f45cd84e70076369c4ae804d031e0f041e389651ab6324431a8d7d0ef63424094878519be06f4094804d0782139c01d878b12ca249c48585fb1042145434786750d221364336875f148a06545b841bd97e62fc455c8c9d037a1e243c585fb12ca249c361854b10ea1c7c324859b10420a9429f84250e4a116c423894e837b352c2ad857b17722a2c5de8bed1bc9065623882c082530134273803b0bf60f044b2875c824f242c273803b0bf601341e08965124e208447b878b0f1221d426c875f024e0b8c5814127980e29ca01dc04d078200ea02bc96103d6301404e85eb0f9500ee5fa895d009a063c5b4803b15fe18b45f68bc906260c445e18bd515b22fc45da8bbd15162ee455d80c70e9610b41e38c91193a1d6c0058d7d17a2356c4b289270f0a23bc6848cdf00ae2574026862880af352c2ad8a590c72015c026895d05f1015e63e86350bc232143c08c9916ae2ddc67587a10f8e2a6455287a914f635946ba860b0abe312c363831f1ae235846a78a9300ae128461981750f662b9c3018890807706f43c28da7009a08442f481bd0f1628744b2812712ba01344b08129075e136425b8bcf0de6200c522816f032a00ea108cd4b12ca156c4ae818f16d22bfc3168bed1ab635f41e38210832b192458c4127809a09b44b0804d078205d42d683c70b5e05bc4ae812705f234fc4b286f310060fcc38f8195007509ee35d84b70c21049e61889650ab6356c6d3892707e61c7c41084250c7206544ae818f16d22bfc3168bed1afa258409484b70422352c1d7884d04f632fc3e08727144e049c1cd427b896e25741d78847109a2dbc3e088130d760d240b14127864a2a7a090c6f30e7101362f48127009a259446081210d8609764b2882104a1049e0908127049315dc11cc5750ebd083e12e8238824325744b0804d12ca230409080a9024e)) (q (ReplayFast.packedGroup 6 0x152c07f84e28777143c2848988874b137426f82a51706088a1cbc86914c90b6e02282da86fb02ac694836904ea09cc134888518ba0f9a1bdc95d00160e92171c0ff07be0b8a1b2c0a901560fb2086c10d06c90dce48488210a8e08b450785f6824711a4091435d86ba25920a8cb6d081223da025c04b02a101962c98064865710c4444431d8a9614f218bc32d07cd0c262f58af685f324940de42f7908e212c39e4015802a004c5f242f584ce0c7207bc65b01ee087a178c70b09fd0b4e2e089f90b850b264b1800a85870ccc410845a83bb04dc0ee41f583ea21fa156c3b7077a25c201ac0350d950aae1998b6d07b210ca14fc00506f90a6620483ce852f142c188428590d21522140c2ff10bd069601a8bcc833f0aac0d2819e84871abc49b87a284831ff4444422796da103447d42258d4225ca003c0071a2d083e4b28821112508064ae84690b2907962f8861683a70fc408241c787e210341f34181844e083a0b2caa5152610f420c412f838e04ba0a9c1d302a6186a080c101045504be097861682571b744b2410b8f760bd2082c409062d040e09b854881f303e44b082ff179e02a41668727153503e62f8880481af1dfc2eb851680fb0b1c1f3407185fe0b4a035c90b096e1852017c23705560a7a00ec1fd0f4d006e26f801d00361a1c34882970302059200ec4df003a2594196806b005e006c343868d0d221f9448c87f907be1faa035c4dd005e006c343868d17b2348c3fc86870ce619fc1818a450e021ba440b8039192a114c68b848f114a22a4406880b0f9e1f34318402f89be1374244401d803610fc038401b807a006c26e84df0d1a19fc4b282ff117a1a1c055833d073e09442c282c280371f5400d869105fe137c26e8489003a22b406b824b09ba137c12b87270ce600e4484845300f9007617f80ab09be137424482d11012095c393801b0d0e19cc3468691026e007419683310fba01ec36f833f04ea24241258a7d11f6073403580390606114c37487a5005d007626f84dd0912006c34881370742139c1de83b701f20bfc05584df09ba1224168880905be098412b8727007a1a1c339867f0d1a1a4400e87dd00f6133c01c81f51212216c5d88417060611dc277812a81f30bfc06bc3cf16da1024112402f8cae021a00ec24b0ce604dc11980f902160c0c37481cd07c200e4229401b826e02ac00d82690039006e00d867301561f541b387270fba34a4404803904660c0c37487a5048a1a1c33980ab026e124448484530aa2277c32b84eb115a03f45d48021007e00bc0e580d680e3137426f8070803700f40f2801b020a137426f8691020501c6522830307be01c20f2c965117a1a1c055867f0d1a21e417f807b0b0a09720b5c07b157d059624489090af5040e4948102803702ac69482ff00f6006c36f81cf04ea29f2082c015058e0cb40558d29081229f414083e680e31c042f3406780ce01c435a403d820a00f424b415f84ae0dca082c03d12c61e245c1830280fb345c37486ef044608b429684650806183a02ac8ab0a5500f602a803c80d72424296807d0591015605582ff05a220243ea872706ce09a4133810500aa25943438673026e057c0e6803909222424229806b09be0c0c1ef86e90f4a12bc5188d170cae1cfc0c388ad09d62ea20afc4df0302122402a89650d0e19cc3468691026e2e9401c8491044a114c50f84af1462061c42d83030dd21e9468b8657115a057a035c23300d604f2082c18100aa25943488b6d0812137c081c48904490326184842680f3283c39f403d89ba137c05580790d0e1a4424489090a4e02941b48727007901f6312861680f31a4426f84dd00df12240b2406b897231aa02ac0ab00d6040c0d98137174219cc343872704ae01bc3ee807905ee07ec0f281e703da101c6a38ba100fa0e440818673026e01ac05581b30fc21a1c393825700de1f7403c86b509720a645f786e9122230f43d2890900a901f63398103026e01ac05581b317421a1c393825704c201bc3ee80790d6a12e414c84dd09be2064484816a80df137426f823306761c2419583030a6e1ba440c890905e101ae26e84df00d624b4343867f0156040c09b888112921a3440c84d9044601bc26f84dd09b2088c393825708a61ba468b88ad18da3122037c06f076622b4374872308a6345a037c23500de292419d84d080df04dc2d0806f1a46258c3c184b7122e1bac23d856280df1c8c374847b0a3a01f2035c103015604dc03589631a520b7c16c836905fe099c1348ba503ce01bc1e983eb07aa080422380c880df040c03580ab06d2099c09b8269174a079c16382ff12c634a416c82df00de09a416c82df055a09d462e83e7080a2a241d483b9074101be03783fb15120f641dc840505b204dc064c3a9074101be1f382a100f615fa035c105124e040c0558691026e01ac08180ab00dd01ae26f8c071a520da41338269058e2e943ed81ed0ebe08cc2278c6b01920144142806a820b20c441783028117022c1e8410390421a444938224817f15c42c540bd9a2e12c4229409984ae0be2034c47f0e0e2642032c75f0d6d00d657f8034809f1c9443b404d86760ce404c836906761f7402683390132241c1ee8b0314fa01a41dd404d86760ce404c8321065a25941ee83d90f0a27ac026822f0afe29f40278acb08960bfc0328bf8809b) (ReplayFast.packedGroup 6 0x4e1308016800b03cc093896508120cb411a81050bd6048c0a6826900fa0bfc00988df11c6238446889290f92257400283af12ca0cb41c087bf08b211fc5f486a306ed0016002805f08fe27ec5f484bb0fba21a41e7805d007e1aec68a405f8e46179a002c965081208d4196826900fa238c4b086c30e46179c49482ff12ca1024196847f0dee08fc5f480810fba147c02f822d000a0dda009c2ff0246049c4b28409046a0cb40a6826900fa258436181050e460dd4009843711d6179a009c235024e048c0a689650812041417f832d04d201f44b086c30bd625741d780b1002619244a48a8f01020a6c1b08dcb08da23540c84013824e2594058838108120414091814d05fe0dd42f58235065a09a403e89610d86236c00984530195001612280048197258436185eb0e460e1c37489090bce23ac061896305321a9c68b8309048a0d3c4288b1701961542058c95d075e08d409380130e46048c0a689650812041417f8375016217ac196826900fa258436188db01fe24240c88453044a139c4f3828506f2372c02980410a9a0c14700863f0b8e1f6415086e9032e1cfc0bc8b40844b004c0938965020a17ac0a68123081208d4196826900fa258436188db0e460bfc1ba89090322114c0588ddd045a08943b185ab1c0202043ec81970541089639189610d8617ac414858d11d611b20cbc6e10e46064e36788471a2d064635386668163259408285eb08120cb4134807d12c21b0c46d82ff091e34d43b6876b0b36114c2a68a8f032e06444a4808103260a6c12a85eb058a25741d78a8f032e2584361832d07060d846e580b108da235449c866704de089212ac37909ce163c14685ab0b4a02c412a82bd09aa213430942c592c21b0c21b88d505890dd62f58965065a11fc38086f717d20a6c3ee808100be2a3c1ba837716820914431414d974205321b2c4f703262a3a0b8c06b12c505360938965065a258417f814d12ba0ebc43989610d4e2d24623414d92c215a44b086c30d4a0d941b44123824e2594082832d07aa06d411a8bf881ff049c00980f312ca08d407f896507820cb46a4895d046a102409189610ad21b0c08285eb0e460b1c3528c5911aa237c333836508a61ba433482ff162d048e19685bb04d201f207fc32d07aa19640db843481e703cc07a80ff12320fc42318130822b22b460940138026348c4b140139a46030c1d68257024e25941968235100233bc0b8812304ae049c4b2832d100233bc0618235029a030c00982350d06095c23d86eb022905360a6837b0d5a1b0c60383ec82472584091814b026e2a7c4ae83a308f6045421089190209108637182d30bd212dc359899882e3095c061823502e2010423d86e7022905c6061817106f5048e0a186e48047048c01144198d8a2a12209cd630bb9072e68a8b70824f049c4b085fb12c20df457b88eb1bb5049e3748127039634fa093c4130a9620bc45e8703124e2224054832d046a2e8417f84090e4e09a416882a51bba1b6c03e896311e209cc36f8c7f111e049a209c8bd105e1c0c203410b885e35940854407924e1082202c9610be2026a0eec965124e0772201c3f100f9032620980c8870f1ba41c343fb900617d201fc95d075e00fa1f0cd6d113e35ba1e8c8a31389021e2358086871f258c25b890b08ca117c015438b92c61e2c22b435f8a1e12521a6c57510b50c763ce88a717610ba65ed88a285c7193457842d78d562dd2163c5e30f910afe1c7888d045a1ff437842b98dde27d2159cbe117b50a4e26a842b11f50a3e48380c30fad06260c382b305720622124c045057d05c625b8917094904e6522881680a30a3c1498051045504c621c896280b3368c09c404b949e194a024c607091500a60b8802900b2012c02440f7826203da0cfc40d011102ce059819e825317f409440ed81da25820fec3ad07a107a6300853a83bb0c744b240c9840603220e8c2e912c9072e07982e281db137c07641639042037a090c75f01bd03be0f581dc8003178c000856f0a520b5a061c0c308061e2c3c480ef0242258428c80a908a21f72090cb831ad503be47888eb0f161e245d083aa8187030c10288f111d611b406189610491030e2018ba10e4e04dc4788bcf01de09a420286bb03fa081447188db143a19b422986f301862bf43af40ef8f1607fc3c481cb03a20bfc05482d1101207f45e78ba10e4e081409088e311de23c443a8d6b0a8a03bc6b1863f069a14dc0f48b6f08a622b41f081630dda175213dc27b09e5051625b87d08243164c20188f1143a1e2c3c4875f06be04841af875f08061a94203412188321c9c0a2875108c2200c09041458e4e08bc12b8267058e200c05483fb028a0c0c4868b9f0cda08144f284b707150fee40183fa88332e841af438b8b220e2a203c6bb045e04dc202cba103c6099c163435f8f1223c4475878b06bd100e201859312b9100e4ae88f111d61e2c3c4835f12ba1e2c5228bcf15350d7e4b0886506bd0fee35984b71162117430843d9917a170a1eac8850cb10f4e2b4857911ae257203cc45300f236aa1e8c8ad075e215c24643a588a619a21bec0ab06d21c9c5ec84dd09be0cf42fd89270d86152c45e83d106061c0c44483d50a96137426f833d074a258c45e80ab06d20f4418187030f1e1c9c1be83d318fd0f566b18c610ff90f4e1ef8bee87a3)))) (q (q (ReplayFast.packedGroup 6 0xbfc2f88af9019a0bfc1e0814900a2031c03d831d02d609240148072819b34a440483190782352426e8c13115a346418180cc822b258c25b890b100617b433241098be22bd2032c013008e0194345831907823524353887080cb011c26f84dd067a0df405580cf0212095c038806512c50426067804708d2137c26e833d06fa004c2f889270002104447d8303148a07c4694890510121cfc1f281fd0ed6304c0a4846d068e1b141494047819e011c00986a708d2042408a856906921012084c6a71c3d033e00981be808f062c009c01304ae033c009804712ca208412b89371272249c603899b101219e407fc50b10ce152a023c01304ae011c067cc3912c5011e0c1896503020532022c4690d4e12dc0c182a5004e07a4111402185fe0ebc096816f02da135c1d08bb104d219da009c19112ca17c435380130042046c4108909127224dc022800108d2015429a88ab05721ba40c685f3051a0c0c2858df705e2219411187290581011600980211b4e0e1c5f98ae71bc62da44358deb1afa25942ad8d4b12c61334665864d18fa356c6848de919be2bec31a8047061e32445ec82ff15f631f45738de31bd22da44358deb0e962de44ae8d7d0d4e387c484896510420f1c1308d9d008a2c5417185f30c062efc3278bf101ce2d741ba81571886085c70781dd0e9e0a62023c86b12ca249c5df8b0d1616203c284826a80432594010800105fe011c05584dd06062c5c066ca450f49011e01085f1008d00865f98c7d15ce378c6f48b6910d637ac3a58b7912ba04b40c780131b4e0e1c4b184cd1996259449381910be2337c57d82ff1afa008426f84dd1a520cf44048adf1692324439386350ef62d743ca80cd07962c3458580e5101e13a428486c30a9615240d684070986092c19f8068819b258c2668ccb1a122f8c3278bf1161e30ec6758d01154a10f44ca810880430e1c4ae812d196e0bfc4b286a70a920e7c62385a300420ccc19284070d061c0c1668dcf10e900864ae812d15be152465b82ff075e06444b286a707420e6c64983b9078a05bc0ba817702e609a45d880cf019a0e5c10f8e0f059601740108161049611ac229835f0eb1004e0c8896506fa0e8c0098821121203fc000846900aa14d445586e9031a0a142858df705e2219438787290b1503fe5f98c7d15ce378c6f48b6910d637ac3a58b7912ba063c4b280130ab6352c1be8387124e356c66f8afb1afa03fc6488635032e0f2c585880f1c1e09ae2a585dc832f258c2668ccb1a122f8c3278bf101ce2d743ca8a990f522c3c61d8ceb1a022a9453d8d651aea182c2af8c4b0d8e0c7c6b88d611a9e042654989c716ae32646428bb5058903fe1308108802725941be83a3070e065c234896500020df44b181910d4e004c234896500020c841be81910be21a9c096828f024e27b46a4872709ce02fc11184ab1bee13e440387ff1212084429a88ab0a1605f43b7826b0c35004e009872704c202fc07f8223095637dc1088535115605f41004197870e258c2668cdf12ba0a3c31a8ccb18fa32445f98ae71bc62da44358deb025a065c68d8bf1161e30ec6758d011bd21d2c5bc877b16ba1e546848aa5087a2f246be8965117a249c3268d5b15f620842ad820f0c721ea43018bbf1886321464c8b57138e2a4c2178d651aea182c2af8c4b0d8e0c7c6b88d611aa21c8438d8bf716422ed46f3401385fe11a419086a70346004c27c80ff0956360c05f822284d709ac4bf43a3927210621c3c9651216060c0c08163087e1d7a0c0c803121612dc4b289270d4e0df40618b8910421bcc5848aaf0886230a0b3c6a7096e200c5848166802706040098a48864f066c2ce4247864e0f844b9416597e2059202fcd4b048e017a1c1c07f05fe13921c0c58117ed008e3698cc7101211a4011405f97a6017a0b2cc91161e332c66f85a9190a33ac64c8d0102ca271c31a8b5683931d8c36b86cd039213b2185c4550ec60c2c40e43478d420d1a1bdc2ff079d0be641082f880db01b460943778766095c51d84a30dc9046e493811a86eb352c66f84cd18510c465ed831086c3258c66584cd10f90c465908bf68413063410483c2823b28bc6d5403786fa0c4425b81910b721a9c01b88030be20472188c37d12c606442dc85e3102a31b445686a706220cb42f188150a3a099c13483c108123524201895d08090c4641089090072221c23941918cde16e44b289270bc62084188414d83220532179c7fd05e50ca648587850f6d0c464b285b7117a11cc2614309901201e2171c96514b2333c170c8ad0b410b1645082e282b312ac6c341099b7a004c0ac40f3821203ca15ec8451092345a14ccb15013236aa146cb4105190a3e13084fa851b132c11642858d4e24dc48287a284df1ffc3b5873a84db2024170802284ab12ac52242458dae07243664235966a2eec27c418186520602112c88b0dea0c420cbc321032e27b2031c71909a6018c0d787dc828f1d7c136405185ea051a010c96300420cfc02886f907ea0fdc5d9850084432f6c1e842118a6a2424455896f12ea04645b24197910a071a02fc7a900bd06463c5826c82f30eb46098221028d053619e8514824714cc0c6411b9042128208bc109022e03ce08d837281971c8c1c340b190420a3c108407d8762030c47f405f88762d7a01fc39f0199005e4b283c100e5) (q (ReplayFast.packedGroup 6 0x5c00986a7015211ec01989f3002500ce4ae88ab08d2204c27c848d09561ba46c34017802e004c48485f10d4e02a4019895d08d20bfc16888090072056427c403384ae099c134865b0e4e04443ee8561097228543e0888310a2215468b401780261a9c00b8031807a1a344384017802600cc4b285bb002600cc4b283c10062050c393806d006625940098727078200c448486a70286005c009896502860ff200bc95d10e22a6c45580171b262192036c963153601961fe895c8067004c05483690e4e095c0328727002602a401986d310121c9c12b8011124e20840a188bd13ee0ff45b8403392ba22ac019406592c62c2445984b710061bcc33c895d172e22f40ce81ab02ce062c41b8a5880c31f8427e89f280bf0f140644051881e109a019c36708d21a9400980230be219c433d842880630eb40af402980ee038c0694013802600a404a807f040e1fc405d8b028053019407c80130052257401682ff012a00c440f807b160602ec4c34031802631dc6648bf30c9a2f245b483131bd21d34014895d00a231f45bc8afb1bc237ac68d8bf101ce2d744b180311b4e18d409683fd1a9635f4684805f1aba0f0466f83a10a3636f4456872719222c3c61d8ceb0f3e2a64401803280a304b41bb40338de613243a0877100a100c617f8013012a03644ae8029025a1bcc02f83c1009a10245008ac1100613243a080330ee200c4036824b021e0ffc1bc84b500c21aec52e406d845608dc14f405f92ba04b4014801306ee017c032c96318ee004a02fc0b10d861bcc49b89390be2004c032878b0f122c0c43a82eb09b229143af86a707da1c7c08f82bb0e7d00a60098bab12ca004c02f8029159607ca014c01303e62bec6d18b691bc237ac4b2805f17e619345e48de90e9a31f45bc80130162342463b8d7d05fe025466489eb1606176c15b872700ca23ac6d3802880cb004c63d405f92ca017c000801318ee258c15282ff0bb61c9c032878b0ebe2194036406592ca004c63b896300be0bfc2ed87271606000415280950be20c0c032406d83222b32032c191017602fc4c386510445017e0098c7712c6257409683af1606023c06040518062017a014c01301b9005e23486a70dd200e4036831b09720842009c5f10d4e004c00b8ae312c5005e00b80130a6a242417f85f10d4e00a469188ab00a202ac26f84dd0d1634a458b87d509121c3c01c872705ca04a4008828c80a31a9c00985f11a5d011e29a89090d4e22ac6988d190e1d00e640482dd0e461e92014c2c70027016c0098047002e2fcc028895d05fe34a41e0809901562c5c3ea8727002209a45ec8c9109be13742448d55099a18d463e8d7d126e24e46f18b6910d637ac09689091a9617c46848de90d4e337c32680291b4e0d346b586e900723574051821f00f61b7c13b8ccb00ca22b41d0835b1ada0c3c037cbb51779019637480111a2e1c4c3b480bd1331014617f801315f213341e0804712ba026431a8c7d1afa2b9c6f18b6910d637ac09680171212352c57d8d091bd21a9c5f98cdf0c9a014466580650666208447488e7105620a416183a11b7a35746d38727115a32446b584ab095225bc6018dab061e278c5df880f12e9019600983c1008e257404c8937127204b400b890905fe1a9c032823101ea12ac6fb896f00e6029c40f83a11b7a0e644568727188e16c42d685b300de1b0c2f88927199e142c444847f0f5e1e3430680d70a1a25fa037c06f0be21a9c441406f9a2e1d8c3b086ef062a084c1868811098d019600983c112ba02640968017121217c435380650142029c40f83a1073222b439387dd046635ac37487131106345a032c6a70be2004c00b890912ba011c0328da7078202640288ccb0c9a18d463e8d7d16d2352c17f8afb1a122b9c5f982cd1a820b443938c911012004403880130782257404c82ff059a1c9c168880900221a9c62388bd073e16c42d189870a8601ba038cd5d069a311c2bb86c3044616c42d685b300ea2d0403884150aaa0bfc57c84cd1bc621ac6f58de919be0dec1c4824b061e180c5df40a380222574096890907820cc408983a106f222b42cc80bd0966345a01cc9270a9622f4381888900721ff2039c6a7121212ac4b782310782257404c812d05fe0b34168872704d2202440f83a1115a00e46d540718c7e0f5c46e8081047e04e2037ce0f0eb1019617f83c1013204b428e8a011582099c68a8491110636ac68b88090dd20b4434182331ad5014648482ff0be2060c0bd834d0912088c3af8d3902a227344fd404780b6004c00b81090156137426f84891a52202416e895d05fe35f45f98ae71bc637a45b4886b1bd61d2c63e8b79122618d448485f1082e2be4266812d1a962bec68486a719be19340148da700de23ec08d891d124635740238ccb1a821f5464887270ef62d743ca805107120eac361830f03ee11b45df85b11172231a02dc963092e060c5c1875e80a3378c4358deb15f603942aa8bbf1a36310c0b2404785fe1d7c3f18369046601ec3ee402985fe34945008a2d1a2a36aa00bc01306320f0400b8d490d4e011c3458870802f0194067801306320bfc1e085f1021202ac0288257075a01c40d48963018e2bbc6a48179182601ec18e80a302d61b7c014805b002d014608484dd019e17c407686a7022a004c18c83c11a9204240558065019e) (ReplayFast.packedGroup 6 0x1b0c356856706061492051c3a9055a0e8204fc4890b1901b6036896481331c0c6ee824080db3574036409592ca1c0c4b2833d0053259445e8028811f24a445e87070a960cf4444408b8e0e22f42398ddd089a1c9c3a34061899a0182043caf101d1020e552843d00fb1eac604805880eb208403a40779252214a03ac90b0bd2249c03e4073992231f458780e900e3321444d88bf00bd01b63d8837080d32c8c6ba860b0f362a5454c8d4f0f5635842ae402380462bc2033c6351be9019631a862e80c718ac30a40618f3630bc02fca99154a016e3d48b2300b3013c6ba8c4b0c160132028ccfd04b5013e6d38620809b369c574404b85ba09b2023c99d0615011607a8138807b278c1c74037877a0142019c3a312c100c61fd8962805b1a144b04029880e2592004c0090165008e025886b177d008602c8bec802f1dbc011401390f6000600b80010632008429a86a50662004c197809f0be2242419982ff0052008407c402992c6348c16686d30e4e2024455801104110086009895d002e0004198832f013e07fc1e082ff00a2008401680d9103e01ec36f87f105fe25740a185db0da60e4417380b503122a02010c2ff0026257401e801700020cc4197809f03fe050c01089630fce0b34369872707221f74404844f02d601ec70786df067e09d4125866100f2073404340218d4e0bfc009803d002e00041978331096e016c5a7841f0da601ec13b86de8003004c01489650062258c0008acb12ba00f400b804d013a242c2f883330aae00b460d828b0106322410f89270a2a037c39382310d1e1a0433a87890cce152c45e812b09c611bc1b9400185fe008400b80290062258c009804d12ca0ccc0008515045e1c943488677017e11dc3ce40218026005c014895d064a27440a181ff05fe322460d87dd00a61b4c3aa80b500422a02014c03112c612dc27a8965005200c4009895d007a258c25b86a70306200c28083fb172e2e243af819d05e500064858001024100a6018896312ca011417f801303fe005c4e880a90062258c25b86a7121617c40a1895d007a200c5a7850117120b5c0148187049e2cba018c965002e0ccc0098031006614d448486a50be22f3c36980a905fe202416688ab031a11a439385f3111609b41378dab0d220df4320865d099500ce63b8031002602a41b3846900660fa40c88017064a0c8c35285f112ca0ccc14083830da601fc17f865b10120b344938c6b19061c9c25c827507ca13e427b82a100d21a44288850f0a26089c26a88bb048a06b2019c031002602a41b3846907d2064400b832506421a942f8896506661b4c17f8809059a1c9c22787dd190608c4019868f0d021a44027867105e2143c427403392ca000449385f1076a23ec4828901006619fc181867103e20e92019c46907ca1a944b280bf05e2088c23c870303f222ec0e440318066004c4ae803100c607ec01e8965002e0ccc5e786d300fe02a417f88090fe20b34707872701e6249c008822d0ffa1bf436a40338026257401886a7007a005c0548325064627444ae8063028615541c186d300be01fc17f865b0cee0b6416f8809059a00540fa8067072612e413a84f913220a8423584010aa625c40b08033020100c65e48b69062637a4326874d12ca249c0098d090062369c26680170666337c57d8bcf0da60cd405482ff1bc231f440482cd1bd61c9c68d8d7d17362ed45de8bd113fa00dc0098bcf066a257405482ff059a005c3938c7703221a9c3698809007a17c44b28325089e383c0238681127224dc338845308aa24246d58011114a214411681e502d2086c4bf404792ca00c408d403798ae27dc0de801119960dcc3cc81688063004c00b833b06722a7c1b3803112c900ce057808a80631a9c009801707d20cec19c8a9f0bc600dc2f240238ffa048c2294017806217c400b880512c5005e00b801301520d9a00bc02318ee005a011c0310065005e01888ab121217c429a86a5002e004c2348061008e01841e080310026050c28d83a102b6008c2ff81d7027d008e0188061002600f445989630a361c9c48485f10d4a22ac5178022808f011c10085bb09ba12ac6fb817d0e4e054c30d819b12e9018601888ab121217c429a86a5002e25944108ac90dd2019400980a900622594009803d002e2b2c4b188ab121217cc352806080cb34640238303095637dc193861a80c30bfc0118d248063004c0a1803112ca0f041a18013028600c44b283c110de17c448480a905fe0b3439386d3101227dc08e403192ba004c06880130152155c17f895d007a018414082db135a189c23b828b1a4a004c00b81431c1e03cc36988090061018617f8013015207fc41089090be2257401e80170286249c19a86d3059a2024393826904ce01940098143007a005c01b882300220182032c11b02c61a3c340867509b219c4333845300ca31dc4b1875f0de604ec2378a4710da0dca032c0170026050c0088dab00c222b45fe819080c31a9c41089090be227dc24882b51c3100c600882b51b55005e00b8031006703e44b140178026005c4b2814300c9005e0188963122e005c00980a900661a3c344867500da2084030895d0a6a22ac038406d802600c44b18017028601b407c40718bb20afa036c95d075e35240b7803b06ae2612019c03112c602c2018cc77002f1a9c009803100b6))) (q (q (ReplayFast.packedGroup 6 0xc841308b3507a60fa41f64003800a320406c83210bc61a9c0e9802712c6257425b8803028a01ac01e802b075e0b2402484f71b96000c18140d992ca03641be860d0a9622f423284730c9619144338c0f0b7e09f437a82f081a303741908031038e00dc02a80dd126e237c505893900d200c4190800103a6259430686c30576034467780f281bb015406e806881c7041c08c869e81bb037402a86a7006e038c0728965087e24e447488df126e0df40938d6b09561404285819f0da9039602a803701ba23ac018832d0cb217c423e840d0d4e2b3c63f82ff08fe09cc13c82d5104a31ac2f3823302660cdc6b584ab01f9038e02a847d01ba103401b82611b3a2cd469d8965127223a446f8937052e08f456740dd81da038c02a85e3006e1b0c06e89650a9622f449c88e911be24dc38f80c7084a192c322822481bb015436180e3006203746be85e30d4e00dc1968409176a27dc1f380e501ea357445e871f024e0e7c17f88750dbe0a6c25582b104e611fc3e0850102d220946ee848481eb34246a584cd19be18d46488c7d1792378c3268a53000229846f58d1b17361dec5de82cf161e18bc3ca8a990d1e15a45f98c43190a03a445f8aa516462f1c57d82ff15f22ffc6018b211aea2fdc1d385030ca90396018832d006e10241f383ef00aa1a9c07185e313ee1b0c23e8633026e2e8427084bf0e4e07d407240e381c603b602a806881c700dc02a868b0cfa00c42f180011a520bfc06887d50e4e1a2c196840911d6216c1f387e9060611fc2f340dd806e148c4b2805517b209842f186a71b3a1b0c51b844511aa24e447488df126e1c7c1f48c4719de03742328b8905e2181c285818c81bf14cc0c681ef0c3a27a4309405580aa037c6578cef090d037e58d805581da258469f84a701ea257423486b300aa0c8401b88df11da23ac46a8961174200145cf80a905fe2c5c06f83e508a61cec14a80ff053a291c45e814b12ca31ac0e980e30972225c2e940ff852a1acc46f88e911da23ac46a80ff045a276c1698473092a160c2b587610a1a12ac10e839481eb00dc07a40ff8256074c4b184b7042901564b08d3f006e258425f88e911da235400880f512ba1acc02a85350dde0a3207ac961097e23b446a813703c61aec0f681e71a2a039609b88df002236ac072832d10de0ef407f40e584d62592071c1d302e1036e66584b70892038a003c839045a1bbc00340cb85be07b41444023858a173c3268b69004501464b28821121217a449381ca806f00dc23e402788d21a9c08281d31232258c25b8803004e164c3324037806e01a402840a38be21b0c338408594f21482034c0cb19020d341ef81351ad500de0288cb501b60144018803708120c5c1f780f5065a1a9c1058c7f159e09cc1548279047634a400a88690eae028c05481f4806f32d40288409062e2464640803704a6152c0938821010a138a01bcd5d196a18d46488c7d1bc601440008a611bd628442048031176a33a45cd877b177a0b3c587862f0be21b0c07289f7065a127c6a5831707de35f435382ff069e2be46018037003634a46848bf30506310c66580e900ce01a201bc75703ea00dc07f40db92ca049c4b28909087e20846b580db081a02240ee40db84a602160bf87d680a311f4611805080d3334c0344075917a2b843ac8305002101462f4808512ca01443388205158e307c0ed81e119de0402028c085189202144b28927196a18d46488bf518fa2f246f1864d14a62de43bd8b9f14c237ac68d8bf1161e18bc5bd85e912c2337c0288075064202144b289270a9617a44b08137183e036c22980f280a325745b386b308d2173c3de8be3188602a417f8c8501d2226c69285df0212258c66584cd00a212fc06f405192ca35f44b080a915f6173c2a588bd1ab62dec5fa8635192231f4573845315c20c1433482910c06108c5fb8050821311a435989270a9617a44018c1901be08b45b783d90b06051203ac08512ca249c2a58cb5117a356c31a8c9117ea31f45e48de30c9a294c5bc877b173e29846f58d1b17e22c3c3178b7b0bd2352c23e80311042156c03a820f183e036c1ae8ccb174e11cc05b848316d235f43de8be3188603a46698d0900d1040635d834a810b258423e81370152078c486808503da080c07fc0a9006204dc1968409062e0fac63780a281eb0fac1fc8316815b25846a48cb713e605d40b98269121a02b41cb40f392ca249c2a585e908fa208420983af10ce119464982f680d3328c5528cdf099a01a2076c5e9092101465da80508063258c25b803081cb04dc072403590062b9c01a8bff161a2c2c29783ba8007000c0aa40e599de11b2071c6ed0651037e258864906c903764b285470a7e0b8206dc6491ac6183460f40d3968a2d2457b403192c6030c018405199a6339c5598c67087a1c6c02880d281af21d406b40d992ca1b0c2a588bd098501a6673806881af17ec361825081a70a9c085400b92ba26ac00540d192ca22f412e4037840600da067c2ff01b503364838c8110061bcc6b5875f095a036a064c1a517ed019e6488c630cbe019c6648d2301d101b6604806c818f259407f40c185fa00da05fc5570ac902ee6a78aeb178e013c62584c1009902d66ae805e8167352c02f40599aa22bac036855b0f560162058c6ad05fe138416682d10e4e00e4181804a815f) (ReplayFast.packedGroup 6 0x258c5ec802712ca001c01389651042000c2f5890900922f6403a826105f224942bd89390602068c14b87d30da9001e66f82fb07d2068c3ab8939052e008c00780068047258c2668ccb18fa378c61b8ded14c233a45cd83e917e62fc40738b5d0f2a35f44b288210ab6356c5de847d16f634244848d4b031a017c29a897d16d2055c3de8afb0045009e032847c802f012400086a71c3e01d41e3890904c2000c2f58bd9162a2b7c1cc80e3066615ec49c8017078e01243538e1f04c20e641978026802f259417c854708ca0c0411a801703461cec14b8725083a043203bc41503860a6a038ccdf06c1019e4b184b71216200c45e85f1014618343c681990dfa2cb447382191111016e23285c5181e1a2c178404b92c612dc48585f115ee11b426e8575026101164f9887307d9001e130854f1491000e00380030037258c48388030de60e2c25b8183002b0d3409840038006001c03a801512ca208449386a7023624e41a6854b03ba3204063870309c60c0c6954015899a000c00385fb00e2337c6f1804b16d221ac6f58a1112ba342463e82ff15f201dc64886350d4e2424000864d16f632041a687bd1afa01e43278b9b0ef6005440186f3096e2c243af81631556033c6ae82b1010201fc5e482cf161e18bc3ca801b100612dc55586f30d4e300c0838443032a0c0c0a884810089006e02d875f0de6200c48486a7003602a4616894508863494116809f0445016e5f98c43190a03a445f8bb50cda020c24c807a802b01dc648863518fa378c0258b6910d637ac508800705fe01c457c800100f2193c5cd877b000635f45bd87bd069a32043268909099a17ec66f895d1a12332c5da89f709221264601806711422d7405b879512fa025c6848aa5087a0bfc57c8c03093235f466f84150f5e127460682b100a2357404184c501d20b145f986d31686016c13a82691a96005407b409797922f6c45180e9098a020c6ae839f117a058c12986df02fe0ac41118a4502d21c0c6ee822c80f70c44281405188fe22f41b7816900a208b43938ddc80f32da45bd87bd12ba2bec6814077809601944ae4075920622a41214071800e01a2033c9fd176a2282025c0070d5a14c40338ac312c60bfc00385690d5a14c4455804b01521b0c1f6406785fe22ac0558b171a4a06146d54065860209841df8050809711a41688d250095014616689ab0142029c40f402784c20f0452481411a59008e5738022800f11f44b080270666001c09b83af192602a458d85e9121a0a1c1028051188a210441f8837017a1f02028c961000e009c19985d116362fd45da8441188603a463e8c850c6a32446f180ad14c237ac5088b790ef6346c5f88b0f0c5e02a400185e91afa342466f889b117e20844b0813712ca357424980831212210413d84c48047008c4f882c4806b2ed466f84c50a0605145fb80351641009e003800300a2009c23e83af12c204dc48485e91252307c622837f11ee01240818c490152114c18c890d1926316c4ce87cf08ea0d041ef405192c212fc013805080ab258c3af849680a311f40038961020618d466f8003121234245fa8c7d15ce378c5e4864d0bd2294c5bc81371afa2bec5cf80a905fe2dec5308d41050e0b346f58c91176a345451787271a361dec2208dab00f200445f88c431156214422f8051045a2c3c64280e900ce2da43078145006e093c31788bf18e613c466584c515f22f845528b0d012e10f402c403792c6119c24b4007804e001a016c24700e5001e00185e9000e24a41bf847d17ea31f43268de31792294c5bc802d12c2307c622857d006e20844b28d5d026e363c64880a90ef62e7c0f181f5121a29840f68203176a37ac2208ce9059e310c58780e900ca37d40154037800e258401b4049866a2582015cd7d0f2e34246a584bf05fe31bc6928385007a018411680db19a5001e23e8bf518fa19346f18bc914a62de400185e9005a34244848d4b12c235f409b8007104225946ae8d8f192218d43bd80a905fe2e7c166828714c21c9c5da8deb007a11046748195059e310c587806500e5001e23e8961183e04dc6be8bf518fa19346f18bc914a62de400185e9005a34244848d4b094e324431a877b01520bfc5cf82cd050e29843938bb5092234546f5844119d20b3c6218b0f01d20194015803d14a2001c038886f1aba068201ec4bf002100b648485e9145e009c1998961005a00de25380a9006d00b65fa8c7d1792378c3268a5316f2000c2f48d7d1a1224244b084a7192218d43bd8b9f01520bfc530847d1bd604dc68d8287176a34545f88441161e310c317802b06620b3425f8d0900560bfc05487dd005a08c453e807b08ea1b4c25c86df027a09d40984037800617a403b8ccb17ea31f45e48de30c9a294c5bc863519221dec5ae89290f2e35f46848d4b12c22e7c6378a6108fa31241bf8deb026e24340fa8d1b09e62ed41018bf103da11041c280b7188603a466980611aba022c45e854b0ae500b60748c7d19222c3c6848d4b0e4e004452880751aba01c2015cd4b12ca356c2ad8072804f2c6c016895d0ada32ba001c02701a2015401b802b0006325446a8a0b11d200f42058c5f093e258a01ec9650a820742001c0010bc6235449c88eb11d2237c00187f518be258a015c321004f015406880371212178c47480de8007178c35386c30006)) (q (ReplayFast.packedGroup 6 0xbe11686ef032500b600386351922378c00b800114c237ac5088c7d17e62de43bd80030bd61b0c04d80790c9e2fc4587862f16f62da43de8965082a070c0178be11afa357468486a7176a1d4c1628c0300e500ae00b82ff003600b400b80010012001c1688cdf0c6a32446f18a611bd6284463e8bf316f21dec68d8bf1161e18bc26687951afa35744b28d091902000c2f5834d121200cc26e8303091200e403c8c43190a03a445f802b098a1d7c13b85e702a227ea019c02d002e0004004800705a2337c31a8c911bc629846f58a1118fa2fcc5bc877b1a362fc4587862f099a1e546be86c31aba259468486a7000617ac04d8c47007a0ebc18c8dcb00f2310c64280e9117e00ac262827f007500b600b82ff0036337c00386351922378c00b800114c237ac5088c7d00122fcc5bc877b1a362fc4587862f099a1e545bd80030bd61b0c055809b16d21ef43538c47008235f43268bc91aba2594684802d04d2207c01e83af1b962be403c8c43190a03a445f802b098a140c01d8bf704522c845da82b2805b005c00086a70012311c2bc80030bd6099449b80330d86026c00386351922378c5308deb142231f45f98b790ef6346c5f88b0f0c5e35f46ae89651a12292c0d188ad075e36ac6a58d8900f2141c2828c43005900f6484801700021a9c00185eb04ca24dc01986c30136001c31a8c911bc629846f58a1118fa2fcc5bc877b1a362fc4587862f1afa35744b28d091a962be403c8c4300e635bc1f08c031b1219242658505049a0af2004c0170002002400181cf03ae0084347811a8043152c36188bd05fe16f423b803e8013259400b800303aa075c4eb8009035e06c40244009800e18d46488c7d1bc6005c0008a611bd6284468d8b9b0ef62f240018009046601745da8bbd059e2c3c3178bb5002e1b0c00181d5039a075c35385eb00361d4c6848021002e000c2f58469115615a4058402196d200f46a583af05fe0574168846b061100260038635192231f46f18017000229846f58a111a362e6c3bd8bc912ca000c0ea81d7176a2ef41678b0f0c5e00843ee823100a62ed40018017039e259406081d5039a075c35385eb00360d343a98d6b08a61ba468b88ab16d2342401e8d4b0632032c17f886f05a21b7c1db8809055e133c32b80090b2d01263ee8020807b005c0008b7b0f7a006c5308bbd17a219346ae89651afa001c17f803d15f2294424c82e900e5008600b86a7000617ac52588ad0ea611ec6d54017800625846718017000617ac010869708fa25940018021002e258409b8785004e2abc60e8448804311f44b0800300420124493854b117a258409b8017121612dc40180030bd620844138ba101521c9c44e80110c921ff4195404998fa001c6488bf51bc62ed46f68d1b17e22c3c00b8ac316d221ac5de8c43190a03a445f86350c9a2f245298b790ef618bc66f896512c204dc60e84b71216000c2f588270ab21e543798d5d1afa200c05482ff1a120b34015872704d22a546738cd319921b4c13b827f024a1b7c01d881f010221bc6b4874100d62a3c3b5876d0d621ae41f1402b954a10f405d8cad0105005e23e89610006005c010c1b1035e337200bcccb000e2fd4001802114c2009c00b8cd301d2310c0374017800e332c5fa8de3004229846f58d1b17e202dc4b18ca30c6a324463e8bc90c9a294c5bc877b16ba31cc00b89610152000c2f5892906fe01246ae8afb189204dc6be8453176a34240158d4b152e0ebc18c81030106324c655899d17ee11cc590822d097e2ffc37788b48057001c6658ae71bc629846f58d1b17e202dc4b18ca3154a18d46488c7d179219345298b790ef62d74639841b00c202ec5288cab101e0322013c5eb09210086003801712c202a400185eb12520dfc0248d5d15f6312409b8259199618d46488bf518fa2f246f1864d14a62de43bd8b5d03fe063c513818b03be2ed4248802b000617ac2488bb515ce2ef4013802116d2203c23483530ace09546e2402b83da37b432782cf188602dc074802a809324a438388bd1042152c0458240805702a4060802a802f258400182ff002e06bc0d887dd168500a64b281c5011200a200bc963099a337c0038ccb17ea005c5b4886b1bc637ac68d8bf1016e25f43268bc91afa18d46488c7d14222de43bd8b5d0f2a25746848aa5176a10f45de8c4301d2131402c80bb00e2352c5fb8a97164201f46ad818b15f62ffa007caa5087a352c00780bb023213140488086804f21ac03740178d66258400185eb0a6a22ac48480a905fe12fc6928d690c2d001e00b80070b95005e00b8007094e060c35384b71006000c2cf40178006009c00384a704c22cd400b84b710061a9c5c485eb04ca25e448b8b370186237c474820d155d009e00b84a7000e242c0c186a71a820d3400d80ab0ebe311c0b18aaf19de25941588d8f05561c32011c90b0d4e12dc5c48c47033208e200bc4a7000612f2007cd4b14a2151c05a400788fa0fa40038961001e000c69d8017036a06dc4b28bd904c21a9c2f586c3125a152c18082631492068c3828339095635e448480c4802f259413086a700060f32007c3e912c21a9c0038963000617ac00083071a82098469d8d810156010405380d312ca15fc05c86ff1af21b0c51b8c47088a016c6778cf10a8d001e02486a700ea005c23e8bb504c2) (ReplayFast.packedGroup 6 0x300044b180050f16000c00089631216258464084b70029001624b8001800231da001c003000300143cb8000800727ac17f847d026e00241d78cbf000e191c001854b013a07ac6ab85e9124e19c402b83c918ee00741c68963001e010a004c0070006045a003c09d0006152c00387510bd2002400c872708fa04dc0f58d57075e32fc134838d0e3e166c4938d6315c20bfc00581f3124e1bcc41083050e82211c433400f8d1e15d42bb8146801717a41f98081075e0c641d0836f06da0a6a004c003124e17a423e8137000e0ebc65f88bd0a9602740f58d570e0e03541cd8c9304d237741c686430e3e0fcc6b1814f0f2621b432286fb011e0cf4405880d0f9e225426a8025014a23dc49b866a800f00240038c49000622f42a5847d026e02740f58d570bd2249c484882103ba11fc17f82a30ea2349463b896315961bcc58b8a3506ba114c5db89a10cae2a02003c47d1b6a000c4108009117a152c09b809d03d6355c2f4892712120bfc6928c7712c6006456586f30aae09a458b838d0c7e358c2cd82ef0cae22b452b8a810a6e2edc1ce40038da2000c1a68006800711f404e80fb19c61b44664847d12ca36d45fa809d01de00245bd8017176a0dac68d8bf112c62da43268bc91aba004c66f8d0915f618d405b8c7d19222c3c5bd8a2916f21dec0468a43187e254c0088af1154a271421e800f00062f2c6798cf5137a339c3fd849917b6002a00cc09d06d1005e368896308fa25946da8ac280271e1434e40038c6a2ccc05b897d0005002e0058adb1529002e29c83810e3500263688963002603e4049895c80072a945e58002800f320402a400399ce2a5421e800e8003001c00485e90016000c3ae878b0f122f3c4b0800117062e62007cc090f62003c625804d01c203ac65689ba8013000c12b8017180e1a9c004825e802f000c0d3401192fa297c6798cf5137a339c3fd849904422f2a007cd7d009d002e4b28007001225842fd86c30006095c353800b01f22572005c3b3149615e409981d9017d00260018bce800f258c002cd230007005c034847d000617ac00380170012002c2998c810d4e2424042812f14f200143a1400b8012001c0058017024e0df400183db0d4e00641a888df11aa23ac00780090006005c353800b06fa0d4446a81b300620044015801e80330024005801706fa000c00088bd19021a9c2f586c30a96249c00c800b002e00241be86c3088a094c040800700060f6c01882ff0dbe0a6c15880508033006c2558501181e104a007c0030bd6001c00b86a71106038c45e843f041e35ac11684ab08e211cc5c48081008e2024412400b801200c400489650812000c00581b50ec9002e0018009099a001c00b89651aba378c0008a611bd6284466f8635192231f45e48d1b17362cf43bd8b0f0c5e1e540078bf31a122bec17f8af9176a2ef46218c8501d222fc552800b087a000c2f58007002e1a9c0008009000a0ebc5da8d7d1a122fcc361864d07ba35744b2834d015e330c1818d6b17fe23ac02284ab08e22c84393808117ee00d4066807100d9002e6be8d090c9a000c1ee8007002e000466f86a70bd6352c54c875318061ea45918d75074e35c46b08d4f098a00d40618ac30e4e002a007c009000606e40dd801703aa075c4eb80488013002400180268013005c000800f003200240148963054a000c01180ab09ba21d4010402380120064011402183820082014c963100622f400b8c810d86152c493804b00b6019a00cc00f003200b400880171902000c01784dd067a00a2017c009001e00640168011002e320400185eb0d4e099401488d3067a239c255806308e1004618c841500221c9c1aa4011802e0bfc20a8319075e1a9c00185eb1212007c0558d29162e00443d78c0d06c60ac4139827102d20d64216822c805b0064004800f000600ac17f802d0032005c003800f00060bfc41088bd0a96249c03b847f1bba22244fb87fc805b070c0e2881d03b900ae00b843f104201d435380030bd61c9c3918a450faa330c25589390e561404285885d0e5e1cb427c401f882a005c00388bd0d4e000c2f58089181a220c0718ddd05620d141164019800e005c640800f04a61b0c00185eb0a96249c6b18018803722f419e809501ad0066493854b117a2424410843f02c605fc2718a450131003e00b80090056006c393896500061f540078019075e0bd4525886900820da200ccd4b12ca10540168019003e0dea007c0170e4e00043ea84cd000e35f43918d5d12ca18d46488de314c237ac5088c7d17e62de43bd8d091902337c35380030bd62f2468d8981188e2fc42ba857910ea2c3c52584ab0c5e22b41d782ff0e561e546a581a301e2242457c807918862f4464280e900e622fc601800f0ebe110a015c02f05fe00aa017c003005e005a011c9631006005c64086a7000617ac011806a805f320435385eb006d00ae00b8001000e35f400484cd005635744b286351922378c5308deb142231f45f98b790ef6342466f86a7000617ac0e180770dbe11fc019801700122594001802b03861b7c1578077047611fc00389090d4e17ac055804110d200b46a584db1bba1d4c441802e80670b4440482770022332c5da875314a22d746748453045a36ac3ca8bf10d9e02dc42382ed0165))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x404200400a00000a080006000000004000800088400000010000080000000, 0x804200400a00000a080006000000004000800088400000010000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x404200400a00000a080006000000004000800088400000010000080000000, 0x804200400a00000a080006000000004000800088400000010000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404200400a00000a080006000000004000800088400000010000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x404200400a00000a080006000000004000800088400000010000080000000 (by simp)
  refine peel_all [31, 52, 82, 87, 91, 107, 122, 157, 158, 175, 181, 183, 205, 207, 218, 229, 234, 242] 0x404200400a00000a080006000000004000800088400000010000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j17.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804200400a00000a080006000000004000800088400000010000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804200400a00000a080006000000004000800088400000010000080000000 (by simp)
  refine peel_all [31, 52, 82, 87, 91, 107, 122, 157, 158, 175, 181, 183, 205, 207, 218, 229, 234, 243] 0x804200400a00000a080006000000004000800088400000010000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

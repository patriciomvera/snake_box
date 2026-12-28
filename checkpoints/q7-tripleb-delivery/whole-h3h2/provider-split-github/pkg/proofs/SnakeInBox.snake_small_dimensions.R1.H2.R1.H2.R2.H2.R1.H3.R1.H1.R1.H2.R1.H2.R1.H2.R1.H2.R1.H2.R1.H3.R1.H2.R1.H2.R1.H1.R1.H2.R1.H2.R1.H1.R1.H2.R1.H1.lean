import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a472865)) (.fork (leaf 0xee1d439833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd95ab248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba56d236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f821) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf25dd256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d21c434867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023846e8d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfadee25c)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xce595242)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe618c29833) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x112a23)) (.fork (leaf 0x1be2844f897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12d82a)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd5da4246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe24e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10b139) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3945686d)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5388)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63d479873)) (.fork (leaf 0x11518d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x123896)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4b857)) (.fork (leaf 0xd219c32829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xda19416825)) (.fork (leaf 0x10d1ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1181ef)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x122894)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xda1ac3284d) (leaf 0x134838))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdd5b3364)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc157b2f4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf85e925a)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124898)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c53867)) (.fork (leaf 0x108175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb8569236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf05d9256)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239464869)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1101a7) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39452865)) (.fork (leaf 0xea1cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12581a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b924c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e43a839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef3dc)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x13623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xcf597242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdcdb2362)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc05792f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf75e725a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd65a5348)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12b826)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x18620c21803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfe5f525e)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3345686d)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xcd593242)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc638a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x4e01c)) (.fork (leaf 0x1c62ac51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432849) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de39c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12789e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45582d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2444688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd159b244)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe9dcc252)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1da1b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdedb624c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43b869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x73066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf95eb25a)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c23646a859)) (.fork (leaf 0xde1b43584b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd85a9248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb956b236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da39471865)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1171a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xff5f73ec)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239452865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x109147) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e29c4b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a899)) (.fork (leaf 0xd618c2582b) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844f821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10a163) (leaf 0x12c828)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2b45582d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd259d338)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202384688a1)) (.fork (leaf 0xe21b43282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb824c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f2fc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfb5ef25c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x15623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xced96242)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5a034)) (.fork (leaf 0x16a2a4528a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12d8aa)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd5da4346)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639471863)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043c841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x121892)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd45a1246)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12781e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f43a85d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c69897)) (.fork (leaf 0x1d21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1161ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023c4778e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd0d9a244)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0xda1ac3282d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12689c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b875) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf8dea25a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10c169) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd7da8248)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb8d6a236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718a5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644a889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239454869)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3946686d)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12589a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21e434867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123816)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b9370)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea19422825) (leaf 0xfbdf025c)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xd219c32849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c1081f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x122814)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x129822)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf7de825a)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124818)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b8a6)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfedf625e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3646b857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xcdd94242)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111f7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf5de4258)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd55a3246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x110197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21a433829) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xea5cd252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdf5b724c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e43b859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12e8ac)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd8daa248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb9d6c236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f478881)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xffdf825e)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23a447581248617252c540895080fb01f44e743099a92357a17acdbd027a36fa16ece5f05b90bce39c89da85df0b441aa42e9875e1262173ca49093d0b9634889d4856b0ad473442dd856a399a16dc8d711aa27b216bc97b12e627b2166c9d108060fec0d342cb8d2e1a42163c79b0f2e1e2a161c99b12f61c2c4da42c18e7a276a15dc8c91532233215bc789151e1e1a15ace6302823992158c65f0cba0482147c7d5051d0a963748a810ddd0a4e52583568523275c0e88210851f1f4c090428d93aa1a4453f868881b702dc06d812485171eb43d789ec81e703cc09241fd98b207f462d42898f422a3c3cf42878e72256c4444285842a275a108c21113ad09fe4ea865713061a1a13ec12504ce1d0c3d3406580ca155c4ec427b93a204bc237818a84bb0a8412e406180be01844af89d884ef17c4090427386620cb40914271922606960d289d084db1abc133426b8f462a2c3d3426990ea21dc09042678f621eac09242658a461ec43c64263875e132c24c425f905e097a130c2dd05be046a12fc8330249097614d811a80c30184336425b877e276c4b6825284af2754266807703dd0956266849884a71cdc46c888a84a31f143e48120849f0b1c161811a849b017c06441c7853a071a125c2cd0596046a124ce851d2906660cc8cbe848f066465e4245833232ea120c199197105160a28bce847f05145e6423b828a2f2a11bc145179108ce0a28bc682d305a45e0422f82d22efa111c169177908760b48bba841305a45dc416b82d62e8a103c16b174107fe0b58b9e83f305ac5ce41f782d62e6a0f8c1ab168107ae0d58b3e83d306ac59e41e783562cea0f2c189163d063e0c78b0e83c7063c5864197832e2c020dcc19715fd05d657881b902ea2b8a0f0c1b915bd077e4e3852683bb272413f41c9938a099a08ec9c50239071e1b3835683830b4c08d41bf8b7616f44f641bb93b61cd446c888c835b1cd446c87688343334c3a98cd4833332cc0008cb4831b0dc41ad418b834227420bbc05f00b101f62b5807d13a905ae5cb8137173105a65da8bb70263274409889d50be5058e5d28a1b174d05165e1813b1789002e0058b7d16d5002e0dd816903562d0c0cd8b3503322c940c78b15031a058c0b58177031605140058e931d222a92005c00b156505160a28ac08317062c565417782ee2b620b5c16b15d1058e0b18af8831b063458341698356066c0c4818f032e2d5c5ac8b4716822cc45998b2916422c3c58081ad02ea05a45708ae315ba2b4403f8ace835b2bc457681ac83772d6c5b441b983722b340998ace837305a456841ad8b2a273a0d5cb3702722ce20cdc18903322c8a0c4c19b035606240ba816915e62bd45768ae115c62b74568807b159d06ae0cb8b028337063c58841998332065c0c68b048333063c589419795f6000c57e418f961204d4585418d82c6062457b416382d6058c573416b82ee05ac56b4177831605dc564418b831606347488e8f154506360058ab08317051455f418982c605d4572416382d6058c56a416b82ee05ac563417782ee06247478e8d154106260058aae82ef051455e417582c605a4569416382d6058c562416b82d605d47468e8b153d05d60058aac82d7051455d416982c62b0c0b4816b1d123a1c54d416b80162aa20b4c145156d058e0b181691d163a2454e416980162aaa0b1cab9028b272455a400b938a2a9a004c00914be002a0a1c00914ba002a0a0c00914b6002a09fc00914b2002a09ec009149e002a003c009146a002a002c00513fa001a09dc00513f6001a09cc00513f2001a001c00513ee001a000c00113ea000a09bc00113e6000a09ac00113e2000a099c00113de000a092c9cb138e27a2091c9c9138a279a090c9c71396279208dc9c51392278a08cc00b1382002208ac00b137a0022089c00b13760022086c00b13720022085c00b136e0022084c9b30015041e4ca800a820b2474005410390c2002a07bc85f001503d642e800a81e71d9c00340f18eca001a077c763000d03b63b0800681d71d7400340e98e46000a073c71d0005039638d800281c71c5c00540e18c1a001a06fc60b000d0376304800681b7181c00340d98c0a001a06bc603000d0356300800681a717fc00340d18b92000a060c5c7000502fe2e28002817b160c00340bb8b02001a05bc57f000d02c62be8006815f15ec00340ad8af2001a055c577000d02a62ba8006813715cc00340998ae2001a04bc54b000502562a480028127151400340918a86001a047c541000d023629f8006811714f400340898a76001a043c539000d021629b8006810714d400340818a26000a03fc511000501ee287800280f3001c286800480eb001c285800480e7001c284800480df001c283800480db001c282800480cf001c281800480af000c280800080ab000c27f800080a7000c27e800080a3000c27d8000809f000c27c8000809b0024279800a809713b4004404989d60022023c4e500110116271800880870e5c0044041850e001201fc285000900f612b8000807704ec0024037821a000201ac10b000100c60838000805302340024023810e0012010c0530001007e0288000803b013c000401b8096000200cc0430009005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xfbc67d423b847609040d08cdc84830fc4675423b87de33e211bc2370476068466d423b87e233a211bc3ef19ed088e11182370342336211bc3f119cd088e1f78cf48333066411184131945088e1f98cb0843b091c10e8413194108761f98cae83f309140fc8413193d07e61f98cac83cf09040f384131939079e1f98caa83c7078c11d8197175a088a0f1c15917b107860f08237043a07e45d541e182b22f5a0dcc1e707ba0f940f181b903c20fd2270c5e513a5137e43689da89bb38cc4898e3489b721c42ed864f08f9103642c89ce821f04dc0ae8129021d0ea66bb8d7907521032269c9d702aa084a20fc36b083d13461b589d912b6107a267c1350aa215321cac35b07290cd609b8334898b04d403b8058827b04f441d8864898704d402f82bf00b1056e09b815b0256043a161c85905dd002600482c2835b00140d6426384c627821c3c38713bd13064e9867514ca19ca18ec31d139d0a9615289d6893f127c4f0449989322782250c4a113c112fe34789d489771a2c4ea44b98ce2274a25bc66f13a512d634689d489671a244ea44b1800e1c6217bc2f713b112be0008726827f04fc49144ad9116276a254c141132d129600287688287050c27740cd819a273224ec6eb13ad126e37389d6827304e42c244978ffe276212cc00104b1123e40089d8891704f44324483826e043a17cc2f913b10bee17d89d885ff0bfc4ec42fd85fa2762240c13b0c1d11fe09a8058818f031c4e640c981922732065c0cb1399033e06789cc804b04cc01241a7834e27420d1c1a313a1113622689de888f111c4ef44498892277a23ec1370b9d07ce0f989d483eb07d44ea444f889e277a23dc88d13b511de44789da88e322444ed446b828626aa233c94b13c111964a789e088c71bb44eb445d8cda274a22dc88713b511664a689e088af25244f044538936278210bc21713ad086610c89d6842b08544eb444b8b5e273a222c1350a9910ee2d989ce887316a44e744378b62273a21ac5ab139d10ce37789d683ff16b44e741e98dca275a0cbc1ff03d22e345ad89cd16d62dc45af819708632d140538b4683d307a45b5442f93c2260c32b83a6850f0a1c4ed442d9076210c4f6442b889a277a1fac3f515dd07a60f48b7487d30fa472c442987d2395a1f2c3e516350f761ee8b2a884b276439c884d0ff9108e4e985550843274c34c8670883f27641b887391009107662c869d18b5106e6bb88351af110663c7802f1399105e00281228827326411c8c968823319c6348c5918b631345188c44881f34943d98d26881b20f44f6440b80fa01dc204c68713a9101e1aa8a0f06bd101613084a2880714cc4e743ff88de0e1a1ebc26707ae04920d4c1a913a10fe64ac895513d90fde15c835a870f113451f8444868f20c441689ec847308e438689ce8473275c11c89d50e22273a109c9d704420d1a0f5c9d70442084c0f2c1db03b2046a0d5c387139e066e2b485a88313176c4e9416b8266146a0b4c9d30cea29cc338416393a625740a2c5db0cd902e64ea85ef0d2e1a2a005c16307ee05140b4818f176605ac0f581e5001606240cd81ab17262e545ad83f9168a2e0458b80b913990fe658f8b3307f22d1c5c18b290b16273a1fccb41165e2cfc5aa8b6516d62de20f2c1e5169e2d6c5b141eb96b607ac5b28b7b00162e521fbc15917b9058e5f78bed07ee058c5ef43f7831e2ebc117823f040f05645ed418f840e0fdc0f48b7b031e07ac5b343f7972207a45ba8b6a83d3063c5ad8b62832f05d45a5418f82ea07945a8417583d20fdc1fc818f032e0fd40ba43f987ca2c721fbc3dd16590fd64e78aeb0a662bb21f9cca5000e329a1f8cce1000a338a1f7ccef0ede33c21f6c9cf1b5e21646d843eb93b638ac4838e2887d3276c72a839f1ca50f9e73a81431ced07c673e80091cfd07ae0f28b5503e20f740cd8b3083cb07ac1f383e503c90f9e1ee8b2e87cb2c5c4e98b1900ca27320accbd117a605644ef41ef83de27521f1c9d312ba0f862f1866c87bf049c0d781a887bb2c9c03e8b2887b7347c6998d351a4a349c68c8a431a210f664f0895d0c86253a1ebc7330f210f56425884913d90e961d2892509410f4e34c869704cd0f463d487a301d60f3e2978124879b19cc4e943cb826201f434181ee879327544e7855d0b5602dc34643c793a6257c33743c59c0e108470443bf93b20eb45488802876b0eac358828a875b1fec4ec43ab8d661adc13343a99aee35e4187884513b10e9e4f089471522253a0e0c2cf03810e961cf89da874712744f043a1863e0104191439f92de274a1cec9df08c20544223439b813a028408d4399877a0eec08d439788aa117c4f5439590b2273a1c8c7c10f86049204dc9cf0b5a026c2d4438f8426086c51986f0871b1ff44ec438b9112276a1c4ce0711ba38221c2c841108e0492102cc59040a316a1c1c2d711a10df672d84d91cb90dee4eb87070cae1baa138c9d104e211dc1baca1d034d0dce35489ec86d3302c61043638aba1a3219fc5f1067d0d7653185b286a720144ec434f93be0ebc1a5c46f06510d1e10989d6868b27544c185ef0d0e1a3c2b180e1067f260c134833b91962a2c46743378c220cd62ec85ce865311144ef431d813202b42d7431b9c7a04fc71f4311945a084a148c9d7046a0a42187cd77066635e2186ce071c12) (ReplayFast.packedGroup 6 0x275c052804b06fe183a025c9d713c2076c0ec804b00ce01b413389df0a8a101c334466b93ae029426989de8cd31034135852f139d189e287853b0a22365c28982450c4d190634a86408097275c052804b06fe0d5415389de8097012c4eb80a509a6277a331ca610f1d012e4e889e113ae076c0ec80a5009610341aa854513bd012e4eb89e113a607440ed81d9014a277c0b085450bd60ca4223840706ae244c239846900960de41b589eb139e276425e857f0942162c2a589db120e1ce4330c5e111b6116a2d9c9d50d2e16ca32fc553024103e65c18b8101f203f4091465b88fa0482328c0dd0799193e092825f0e8620aa320c69b13d918ee6b78d8480b7016c23f46399b0a365a2f4c9df054e17a231bc161042118ce01c8148853f022c0418434853302941b68357053e0a640f2463184ce04943a187a88c5f0dac1ab462d8e6a1e32315c5db0241189e28b8dd70c4218966f486239bfe384a310c4e307da0ad4272820705ba08fa30fc089012610d230cc6990249185611e89ea8c1f0d5415482a303c918361ad8a4106ad182e61b8c4c8aef15dc4ef46098f162a0c3c646078aa61112302c6990969180e34c856109691806052836b06b517fe1c580dd08e1085e4eb82111446085a2fec51f02d517ee07080d9097d17e639c808f8f12023c3c845f793b21ce44b6838c8bd317a44ef45f58aca11122f9c9df02c20ca22f5c9d7043e08b410a45e982c211d419445e78efa1e0c23840af88ba02bc1e645e593b615ec2c2457f8afe27522e9c9d912da10922e8c499099a27522e7c77f0ef211c22e6c09f0146046a2e5c9130891172648984750f3d07d60f98a1d03e9171e0eb81d50a8917162ba81a88b7b27544c1857f07a6099c2d9c5ef097d16c60e8857c8a8301f421c434b82960d2a080c2670d4a150207fc10101fe27aa2d7c1e914ee12722d6c57713a116ae0a8811a8b531cac39f84ae8b4f1c0c38582da8b4b026c0ff80930af5168e309861102411686290816a8b3b04ac241459b827609ca2ccc1310be207ca2c8c0a9016e112a2c7c9db12da1ce425643358c220cd2165c9d50bde0b2a2c5c12504ce1d143d4458593b611c423b87350bc20492076c47701da0e2a2c1c86910d604822c0c72f095d15fe2ae869905cb0b9453a84b48afb02942a6457b91b2236c09244cf8ab2133a2bcc9d10aea09ea1bac239046a12720d2c9d106ea06922bbc4471452113a2bac231048627aa2b9c07d0aca0c820a4c02701460524012457189361bc40e8870713a915be4f084cd093215b60eb81d5023515ae38186f30939159e0d781b304e5156e0ea85578252120a1dbc3b9076e046a0bec17d144205fa2a8c1af0366048a2a6c2350442051c10d454b873e276a2a4c86713b5151e2c3844486ef0ddc42689d88a8b0ab4157811a8a8721bc43881208a830a2c34f82668a7f21bc29ec749095d14ee6c28d87061e35ac6a68d568a73273407c8063019914de6f08dfc8a6b37846fb42419ba2369412045339afa3642294cd531ad9149e6a98d668a4b34ac6a0451d9a023452111cd011a35079e0f3822289d3317c63a441398be31ea1fac23318910fce6198c4887e330cc62741f783ee308204ec09d17f90fbe5f18bfc87d702745fb43e997c62fda1f3c393082631da1c9c24b07ea3182125c23307e6312a119c23307e230d2119c1f707de308a104c0010e961ea43bd872683ef05dc1198c0c82ef02741048bf882b304d4009824b02ed02760fb815917c9016609a809d00be073c02c433f80a6013c19f4337826e21c432e83368507216c294426f87260a0a0f0c39304dd047e274811e82eb05d45b881e107d62e220fbc17503ee0f9c5b9431b86360fa2273c31b09cd138e27184e68a37381470c45199c0a385a28bce031c2d14566ec8dee8a2737646f645119b36091a287cd751b1514366b98d8a8a1735d46c445099ae63622283cd491ac114166a58d5e8a07348469b45019a4634da27fcd211a7113f66918d3889f7068468641999902066227ccc83033113de62b8c6a89eb315463544f398ae31b2278cc29187d13be6158c408017002c60c44ed8016305a0bac4ed02ea2d32276cb4916c107c673681f0847f39ac0f8422f9cda39c2103ce6b1ce1063e0c78c0083c7063c5ff400b831e002c601419783c62f9a0c7c4ed040e08fc1178197031e2ec2276c1e317d513ae0f18be883e339bc0f842b59cc20ad21f4ce5107d1139e72783e88853393421444e59c9610a218dce270635138e712831a87cb388c1f243ed9c420f921eece1d07b9091e6d68246848b36ac12242f59b520bd41f68db685eb0bd46e241a199a2068211dcccf047508de66582368447331c1114199992a066210ecc93043907e664781f883cf322c0f3441398ba0fd662383f398620fc660f83ef981208ce5fa820982b22f820fbcb8703c105661f58159046608245d48b8503ed05660ac8bd487d72dbc1f3cb4916b906e656e81b884932b6c0dc41f1849207c41f38e7a83e307c4741424984920fac1f38e7887d707c4740431b863638ec1f58e3086370c6c72243e587ca38e41f58e2e87cb0c6c72143dd87ba38dc1f58e2c87bb0c6c7204247848e0fb46dd424785ea3722122c24507da36e2122c2f51b8d090612083ed1b69090617a8dc28343090412281a119bd09161f88cec8483))) (q (ReplayFast.packedGroup 6 0x15ac4eb453f8fa614fa213c6490aa6151a129c25313b505660068158878b381c70483c5084d086610c89d68b3b0ecc2ce448f891e2762169c1cf01660b4c262468b8d1627522d7c5af13ad1fce32485590a9e151a1f7c39307dd1fae11c8707042912ce25989d48fd3257c22c47e587620ecc08d47e38c96115a3f0c9e10732114a3efc39904b11f6639c896d100d1f2e4f087c713021aaa0afcd97048900e63e589da804b057c01c80248fa302d408d47cb8af6178425647c38bb611f23e0c239042d029e05389cc8f7b13ac289475582ee07dc1b4868717e1072616081c88e33360417ac7551b2a0bd20fac1f513a91bee4ed8ddb1bca380428d84e3056a1bec16e84e50e320fb231cc707139d14ce31c8244893f34945218d26848314cc120415393c2114c526849e829f053c0a9811a819b03344e647bb93aa310c20e8c4d18c51896059854487bf1d44312420587be27420fec20503fa27aa3dbc9db0bbe0e2a208cc690822310c626421984322834108469182360e6c012467b8d2219ec0924427884e27aa3dacc590d6a316a3d9c22103011e6e6c28e131b2e37fc12287638ea237a237cc6f50df205443b147998dee1e5e481846a8f271034193459d82ba167208bc11709591e2e38384088ed31da44ed477b93b6256c43387688e471c8c4e6476388c21d8a3b8c64b12be254a3b4c4ad14e211c23b3c6571306254a3b2c8470af6000e001833d02451d8e016817e8ec3257c22e475f8e9a12ba3aec95d12a51ba64ed81210a861ba21f1c3e313a5191637a86f903010f8e32583e289c313844ed42c9881e34ba0e9c36b05921832077c791011e03bc09240cb8c8a074c4ea40238192008c065475b93ae029436441cb93c2074412a41c5980a301c0e281cb024500ee0bf803b03011bfe4e781ff14ce10da37ec0770985189e0ba8b6a8c43093c31745a18b12184c29885a0824f274409381af034d13764ed84dd1c02146c38c86208c1f137430786ff1a6a351c6978626832f1bf45f989d117be1a1c0cb8bfb181d144626e862089d7183c28842418dfe183c12043dd89ba0f7217ac60f05e90e4e37e84ea83cf19ac0f342378cd608da0dcc6fd03720e4c63d423b8cd608ea27dc66b09f5078e37e81e28eb31bf40cb409d83721bf404e418f8dfa063a1fac6fd03720fd2125c6fd0372092a1f5c1b90dfa0faa1f3c6fd03720f9a3abc1b90dfa0e4c63a41f78dfa06e40fb41778dfa06e40bb41758dfa06e40ba42338dfa06e41198c4e89e3002c27844ef801613ba271c4dd09c50c6e26e831a89cf137427343e589ba0f921f6c4dd07d9145637f85148a271bfc28942458c1e0912123c60f1b3a091a3aac6ff1ba91d4637f8dd6825b04b4241474388221d066168c368d6b1ae435a81248e7f274c31e869902d11cee092857b0e8a2332067c9130651033606789ff0199125e3a58672891f125c541848e8e571f343e781208e4f260c355c95b0d551c964ef847502ca0ca2391c06513a50fde1b583f6860b0c1418381ee886310c44e6468d93b2353c187868c8e4315ec433833a8dcb275c32b89d706f61c1c53b86e48e3f219c2bd84768e3b275c0b0871b846a086238cce1307111c5e39b81248793381c1e48e088e2b06e437e8bf303ed1c4e2238a5508911c4609781a8896712cc53c84088e1f10341ca835f013e1512345c7070caa1a2a386c76b0eda0482322c64513a51c2634c855d09750d6614e836d05270a4c1ac44ed8dea274a005c6fd09da002c3438bf08017078c00546ff9b96137c6e646fd974a276c2708ba6837306e44e6460f8c1e273237dce7303e11bc6052862e8ddf27642aa88470759108604b809508710f2647d88f9024902664e989d50d32108404c84b484ef273c4ea855d0792102429882768ddb1ca43a084ae8b7b16f446746eb86d60d82374c72f0715180e30189d48123009c0124087810e024421a407f80fe01ec21c40858896021421c46e793b6274c2f084b701c212b2302c9d50aba181236dc37f081a099c334858a8da711bc22846cf93a61a5c2f083cc8d9b241c4ed405b80d6016a2dec0eb118d012e4ef89d7014a012c26945b78b6e16d44f6404b93be275c052804b145a1b22025c04b0b7a274c4ae89da8d93275c110815505091ade15386b386fe101a357c52f139d18b6133862d0249189e6a28d5d1ade189a2dec9d713be16f415682af03ca2754025898308ce219c4ed46ad84ce049439a87908d531aa44ea45bd809616f44eb46ab90ce119a2dec9d3014a0d5c1b6837706d627644e789df02aa111c4ed8739120e1e442de46a9930616ca331c6630f211a9e26584a28d4b01a402d463793ae08d431b46a3815202dc21a469f92be12e234ec13702411a5605680990869070e60281c3180d1a4662c86a718b51a3e4e986fd0d2a1302346cd571ad636021b1c9d504ce0f4c1b1468b8ac610220bacb5b02e9092601780c88373092401781b88d13341468c4687980a06dc60343439aee0d0c6bc4685840e08fa33fcc2f186d19ee62c86ab18b504f6145813c870b35dc1c28d7881af12d406b84088ceb0d4c058838c8ce71cb425742a385520a8c08d4671839a073c08d466f8a5e1e8a336c9d70442051c14242bb81ae038415d466b99820b04661460f9b3e0ddc6d0413f851604fa112c225043e27aa025c66b13c2) (q (ReplayFast.packedGroup 6 0x223a4a3c79b0a21223e62187bb189a223a499cc7903f124b60358324924f1f4410d492389c2061a1f3c3e703cd248611b8245123f145c3b186238c46144248ec73912b619d2412cd591ad61c5c4128d80923706d448cc2270301245e37986f70c8a27b40a081b4922b17c43e1416b90020484298816a921b14c404d43ab939e275438383ab04ed242e37984b88757161c267426d875609b2484c1210acb1594213475f8a3a1492396c72d0ebd012e168804a8fc720cc247457593c2257c3f143e193a625b41f0425585a209520f7c57503dd23e639c83ac8e6329d447c414592da051229ec7310a79241e115871c9203215c42882da90230c6c214881091f70d0c091833d9aee0cf46bc48f980de01d447440039aee35e41a18003070923de036807311d123d639c838c91e3276c03680730bc21c7a477c9db0e6e13a2475c7310e9612ba075c0eb11c523a62bd88d106761d142f781248897112c09248e79aee0ce46bc46af84ce1aba472c5b306c5238e3d28a630f5123863dc8124910308b41424825861e3532408c2b505ba1a12272c4e505b90f7e16886b686fb20441be83de8a370df428d453586fa204429a4755910220943aa419990220df40cc46fb86fa1bea26ec37d09b9183e408837d0c1d1c5644088250e2914461be85108a4b204429241b9904a22040dc45079022141a184c81106110276412809c87eb209444083f484972094440824a87d720941f543e7904a22041f34757904a22043ab41f7904a22040fb4177904a05da0bac82502e90da6440836884672204412823289e32204278400b9102002c6148c40856b0df415a42dd86fa0b7246fc8111a8923264408c26918b220461248c19022351a225c7450b16298c3d2435d86ba112a45ac8550a5e18c244cc8550a621e7a0b4c16913b50ed63a788d084db0ed4136828a912f27842508a2f08a5186634b8618912b19c42be4891800e27aa447cc65185e0fca446c95d13a5222e2ed85a69113220441283eb0d0e0da2295c52b0bf9221e1f98413882607e2442c9e112ba1f8a441c54b0e7211c224fc49f1a210df61be8e5b131639721bec37d13a913be4408c2709dd1946629841081c3038432840db88ba036c25c48819836032c60e487d93be11842bb474393aa3114628874290f702941b683568b571d8c6ff44e993b62364238415782ae16aa15fc4e903cd016603b82bf00b121e64ed88d90ed121ce1928a09064d21be27084ac90db1b3422446278c4e20965a280a7168d200e61c8c4d1049032e065880313ad21963fc8d1c90c70f543c848618236217e03b831e8c93191c324812090bb277c0aa83b788c211220adc3b702b5216e4668a8d119d2166017802d0f1d214e69983db1a4a349c3df8d050f721ed440ac1f918c631e23bdc68d05e908766f284291bf6383c1ee41f9902a07e20ccc81509e6314c0cc8c6709f631f4281821d06121fe42848d1d0f7a34cc28b8d470ef614420f3c81503cd213e40a821c89f3205427c4843902a066241dc323064210343a987a88a3737c411d8dff09ba146c6f285111bba0e24709483793ae08d41084835894e12ac0da48318956050a417c80501da038409244d78992135c23246af84d61abc2c5450593c2257c3e3846687bf341468f83db09fa351c2828d5b0a1235bc3de8d850a2e057c1ef85108cff319c208841d0cfd1fc626685f113a91fb613383d70a461822058c0b10fe21fb4077482d93be11840aa84469053275c38e8a0d0c6d1efe69287bf1a4d20966328c2d07e520764638a95119114d640a8df107e2318c63c81f91a0a34646978d451aae35ac6c082f5047637fc28d83f309d2079c28e85250a4e09046f38dfb1c2a0fb418d82b50d0a0b7421483dd1c1e38441c48ddd0a69206e1cf83e8872334941c88d26903317c423e481793a208d40b0827a902b321c1158c84831f063c5f98bfa902334f416a8d3a8cb7150c32d480f858a18ba406c9db0bc61ce4404c45b152a0e2a403c54b12b60bea326c5b90b7e0492020c531024100fe01f804105f909364e6811b0b9a0932014c063018e00a417e42e98c7a192c32689d513c2132c16282e8900b276c2568a8508ed200e32689d29003161c2c48120836b06d40d889ea8fff1dbc1ab47fd82c2086a3bdcd5b1c2635bc6ff8d8502be1d8a14ac2b906fe0a521b3cbdf07de303c608868717e20fa2188c9d7014a08844eb831105090a5614a83668ea31a6434b86da8e7b08e411a84b48e2f36046c1841b1ac6149a1b3c36706bd19ae05283588bbf276c4ad857b0e3e1dec2ef87168b8b1c1c0f444f792ca12a2279c4f709e6316462d8c51188a28c462145a793b625741c5459b93a625740574431814a029c24d439f96d610c40ba42ff8bca276c2bd839f14e625b423d81bb0e7a04942cd82fe8b4b273c2d385a48a2b2744197832b0ace1712289c9db05b627b44b284ac871f0e3c24d44eb89d61452123c2470a2908de123851283f307e411b41e383c6304a0c7c18f182914563a8851484771d446f541a1847619ac0d08d0e8ff708ec68547f984763422122cd9904891f4605987d0845708ac4e6403980da00e2393c3bd13b61c9a38fc71f13b51c2638489d4892f1dac24b46ab8d5627823fac72713c119a61bf866886970d2c4ef45ad8b5a277a2e8c64b13c2193431e85d08ad7) (ReplayFast.packedGroup 6 0xfcc2098d051a3226445ef8759031e30ec6288c67109e1fe468e8d33119235bc29d800b09ea13ec28185070a1e057c123896d057e14d428e8d771af20d0c19e85250682154441282f50a3639244c187670d5223a41b189991336000c28f8609022223f40c28229112102c647483631332266c50086db0b9a21441ad8987031a0d941b7841f01621e3c20c88fd0a3e245c3208a0c9347392448f494b8aee101c3668ddb16d605d41f78861186e285c4eb8c710eb60884052894b03260a4c724884d10ce0bcc01789a294370c4c1774a1993aa23042f789890e9e25f250bc9cf0e7225b433089d50c7a26b4383857f0db628563b5876d13d1284e09b85cc9423275c0f2899c941b04842ed83cc94171d4c03e8320934b158c21c47e392da1f8a0dcc413134a06e2409c51f02410bb62a982ec864f1d4c409832694131c8c1e34a078b9a1bf42a247e38aaa1f8a077c67501de0d4a502c14b0eb607ac0cf8090940715ec4024a0184ce162c297826a8523275c3e8829093ff23f446a847093fb0a7443e431193ae055418849fb8ff63472418c229106127e642c87b293ef0b6c4f688fd08f527d6366846108e20e2c06e80ee93e7001c4f649f190d21cb24d9c7bd136527be18488c5136927a609085830bb60e2a4f3c63d0c3213024f2c3f10e6d098e0ea826293c7075c13140b5930623a2059c29d016602d41cc882c876b26041da46979192209434b4731840e08fa037c73100dd27763de853b13650b6626682d892fb273c42a85690e0e20ac12f861f12f9272e3dd89328c9b2e0c3268b809393295c22949c78d8e1b3a4e2c17507d1270e68e89c19a6623124dfc2d1137d1c6e4eb81470e3503fe5c180ff1701191e4e98647028924866b88529124126fe26484988f4726443d187bf0a3a1ed415f494f93a630b420e894e935f33f410a498b919235ba460c9890e9e2072111cd711b090856111840f1321053e0a7821489f30dfc17741f3808e07ca014c9cd005227620adc1d90026056a0d0c4f90341210e42181a089f713e427d42b5908613ea117c2b5045d081e15a82068a0f230428348c991823572462c8c11ab5078e0f188c8831f063c464484f98fe213a34fcc11118913664c584d913a901964e9847f0986019434f89d88b8b17144eb491d935e275a2b8c0cb0ae1211e42389d891eb23d44ec48eb90d223aa441c91d13b114f63e2853c8ca71b3444142f388c21b3417982b6807301cc01c43c189be0f0231fc86b0c7d16863b685a0866b194c43585f106690476270811c904b2094346496192c204b2472cd0703cf23940f349bd8de60a2a2e9c36b0ba526ee44c890886fb31143a1880318fa31e4427837c924336146c08920934317c43c540f997062e044d080f892eb1fe41f989748f1727542b4878a90b7236c2f6885a937308ac110849a828b05144e947578eae079a4dbcc6f126526c663184128e6f26c440141f984be15ec39b8124837306e40fc49b58a1235bc3de8d851367057c48fcdf113b6376c1c4891e8c47145c311496f86d20fc2472cc2d0ead1d1e0af896e85bb1d8c6f28dff1bf6384c70783ed05b91cde3a387370949224647388910751237e0c289ff0305065e0cb88c49077239447147f3907a19021b3c36711891e8e69888de85db109c3f9807d04ce238c41d875305da0c7c247840d10820f3c3d149b1934a318a4c3c5d306b5204603b881108fd259e18d868585ea0ad46f289670d0910a65c18b81130e03e216ec31b07ba0ad4214822f05ba07c24b0c4e108ed211e2aa8847091d13be4bc83f285470a8c4bb439f97be1d640c784ef119230ec2798c5118ce13e427d80a5073e31bc1b388c512c126be31e85c5900217124d6c563084d26ae5c18b810b82170c16b47338e661eac3c749a98afe16cc09240b994ce02e24d3c40f1295269620e8c449347061c4b689da934300143264187830e13841c5473b93ae086410a80a103c9087617a821d05b9105e3a280eb11a1080e46c874511a101be03c806f00ea1cea100cc5918b61ed41018201082d24660d88918933f08ec6ff46979ade0bd4287853b1bca1ef40af8dfb0a2e1a5a48ac385033118fe31f891491c3349469387bf11c125e65ef89d117e61a1c4bc421393ae0e6c10942c98592237a4cec9d7014a084a4cbcd19132118e631c80a7014a07a24a4cd771af20ce619c834113d503c6688840f129103ae07880ea932b31f44274993826a05aa37dc23b0df5218660788c490bf070443042d985b2217a4c8cd2f11bd263e01687b2931b2e0c5c080f91082261e09d864c92ff06fc2bd497d8a5e1e824bcc3e906d125de16886b286fb1fe40fc837c90231c8c2fb46978ec6383c6ff83dd1c260fb440844818bde236c2f08697090125d6209837c928f34cc28488c10f7a356c28b8d6f128d25c61b48c3887430e8418f81dd8ea607724b7c24705ea146a4b5c36907e5259e6fd82dd1c1e0f742144961986e252a4acc42905b925566838d1892a31d4c3d0494f87e60afa4a6cd2f11be355a47ac95b11e914ce6b785330a6907165ef8759031e23243138367118a30f43288c7d109e1fe468e84ef09e6210c27d85030612358c0cc860f06860cf468c81c51a0a08cc40a494b9ac6314433f8c7d109e1fe46268c630a02347463c8d3303f22304682850712933464307488f9872)))) (q (q (ReplayFast.packedGroup 6 0x1bdc23141f1845e07c211fc06713b508764ea863d0ad21c1c47183d30969081e1568a1082d3145c6ab85111ae21e6a058c76f088d019e4ef89d11c3605a44ef89d100ce02c20c6c8c50a6505a64e68441077a0eec2378df10d0e11d44898bdf0b9a281431383ef10c205a42d88c6f077a0eec2e6880f1a9a103c6888bdf0eb2063c6168c3b186e314c208800b09e626540d085030612274c313873909be25b44ff80391bb6125c1c48d8d06b20a4c17789cf19fa21342e9840d12f21fe433a855314020fc468e876d0e1a285439b86490bb6240c499825b100a341409288d71a3214bc144874f1142229c6b187c30c1e39240048771037e1b7436581fe82d30ef41dd85cd101e35342078d1117be1d640c78c2d18761a1c4e9862707de218461b8c530822002c27987bb109e0684281830909be2754037863d083a310c39c896d13fe00e46ed83891be23634168835905260bbc4e78cfd1432213420f840d142e1c1c4d687f91ac619d450089031a3a0494386852f0bb617c41448979100a1d4c45083f3096612fc209807d1a0a34643078e49091a00243f9832080cf11bc23a891313a6019c4e689cf06221d3c42a8565051214bc2988583092e048409b885b02d21dbc15685c70a8a18c42e686fd0fc505a62bb86cd130d019e4e682d11ac62f7c3ac818f001630b461d84f313a627f467e8e1b08de0e2423a840f1be2344423984690d0e363448983110b6231bc15a8503139e081c234847313a6273c16883110ba2133467e846f08ea244c21e82ad055e171c2b784a310ce019c18882ad05a20abc2b789d312da219c3b3899b1332260c47b876f11d61744266814b0e7226b40c689d312da155439f869904561b040b484b6831b23a41338a010db6238c4288753031a0ddc1888707055a0b44157856f1306219c2e3876f0ba213341338a010db6238c3878753021e0c7c4ff811700fa19044538692831b217c3c781371025019e11f840f1a222f7c3ac818f001630b461d84f30b6231bc15a85030d0e2dac0ba83ef10c21d0c4ca87f91a3a34cc2838c45186e313416884cd0b8e128c4e989cf1ac60e246f88d8d16b60634039806700ea0e143da850918c624cc6828d19132223246b7853b02be091c28b82ed0956129c6ed80ff0ec61d546ff83f304390bb60338073070a358c6c68d4d0a6906361bb82ad05a20abc2b788670b8e1dbc4e983110ba213344b68739031a0bb41bb806d0f622804471870f11420962176c57b04b215142e6870f098a01dc500872303ea01e42f088c0831b0ab416882af0ade219c4e983110ba225b439c89530406147418882ad05a20abc2b7899b06ee21244258867099a171c251876f11d625b439c806d0f6219a429782ed1402238c0c6870f0ea6029c09b810f063e27fc09084e100fa14ac28986cb0b7610ea28ec125007108fe3b788eb055e0ab44e9896d0e7208fc03687b10cd20bb4471878f0ea6147c34e885e847f08fc087825909c215ec2aa894b0fb108fe15685450b9a1bf440842078aee101c366845f081a0de40fe8ddb16d605d41f78861186e314c20889950ff234746998507040e25b439c89ad121a28542c4897c840f31146268c631266341468c8991119235bc287853b0f7a057c28b87631bfe384c1f6831b040e08fc4ac83dd1c1e37ec6f282f5104a149428e82bf12f20fca4c3c96d0e7228544bec8eb13d1259e1f68966921b1ce44b686610e0e26b450a88eb140224344f4494b817a12da10ece13057e0fb428e831b0a4a081c412821d047d14d64bc853491831ad425b4259822e043a0b4c4e10bb605fc017816a816327344ef89d108de11d40a58913016205a44ea8913118217bc4c4874f055a0abc508897c82d328644eb875b133a02940cf81d9140a05241308a1b04b102c64ef89d108de27f467e8c4317be1d640c7800b13aa274c20e84f5185a30ec6288c6709f6386c1c48475081e37c468886870296363439c891305a2252c4e789df0ede27544e989d108de052c15682af1422189c31e8d6308ea103c68889fd19fa310c5ef8759031e002c20e84f5185a30ec6288c6709f6140c70d86871b1a244c5f98bfb10c230dc3dd884f0ff2347469985070e0e15fc4bc83f30826341468c8991119235bc287853b02be091c058898710ce1aa403786db02d2284c1fb416991d6274c4ea89ad0242200431e87070afe25b439c89830ece1aa41b189a91332266c500852b0a3e214436086090f1e23f43fb864102d1261e724891e8163358c23a840f1a2233f44e98c2d0d0e2f7c3ac89d517e62fec4308c370f761074621846f02960ab41578a110c4e25e41f984131a0a34644c8818f18763144633884f0ff2347469988c91ade14ec00584f509f6140c283850f1b1a057c12389a313aa11bc4c188671a9a11d43b788eb055a10f416889d312da11cc0a58d8d0e72244c31e89ad0e0e15fc3b386a9016204dc4e989d5135a358c23a840f1a2233f4616868717be1d645f98bfb10c230dc3dd841d18860fcc2098d051a3226440c78c3b18a2319c42787f91a3a34cc4648d6f0a76002c27a84fb0a06141c287815f048e11bc3b788eb087a25b423984690296244c4c38c6f03b2088405287fd03261ecc017816b123e1b843b38e48930f23ac4e989d5135a04dc09087070c7a15fc6b1840f19fa1eec20e8c2d1886) (q (ReplayFast.packedGroup 6 0x59434e47c18262062a3dfc68710c11dc670d83ec8c3f187c3c34725898e27aa370c8d511ae25fa1dbc14b076d1b2e4b689e885c70bc4171845283371c1c0cd46ab88ea1c9434e832885bb358c412853b05ea091416e469d82ba046a1b0c37f06c1118e32586f508c51a5e16a86b28cd31ec4334467b985a30dc4f289d2893721d424b445988b22a6422b4463893629b4231465793c2219c21744ff9a22140c27f8d251a4e1efc68e87b90ff219ec282cc63109d10f64688a751199021604289de873f27544c489a085cb1fe44e142e19a3a08766b1869c837f0b944ea40b38c820b9204bc33f0e5502561b2837906b50216282823f13a202cc0df8e49043a1b34230843d139a274c2378e1b19fa30b423a8df10d0e244c1708407081a36344ed873912da19844ea841d18862f7c3ac818f18763144633800b09ea13ec20783891bb618f468889cf16d61c1c2bf817514020fbc50a88610f92025404b8c371ac60e7c04287bb101e0e144bc884f1a9a25d2324c91b13d508760df8e4901662744282823f139a274c4ed896d0e7211bc1c48ddb1c3611d420789d5083a310c5ef8759031e30b461d8c5118ce002c27a863d05c234446f886871226363410e84df08820eec1de806f0072101c2e6840d06ae0db467e84fb0c4e140c1f78861186e1eec42787f91a3a273c383857f024a14bc144874f1ac613bc34e421d88de0e2470d8475081e27544e9841d18862f7c3ac818f185a30ec6288c67001613d46888df114521a1c48980b113fa33f427d8627139e140c1f7821d10c2358c61b87bb109e1fe468e869d09df13bc209421d903e1d3c10e41bf922602cc4ea89d30c7a141411f82e1126e2a443e787cd037e1b3421e89db11e21ce44e68a15080e103436d8657139d06fe282823f13a202cc4e68e1b0bfa33f44ed846f1522250c39c89ff13aa24dc23a891311ee01bc1c48ddb13a630b43438bdf05c2189c1f78861186e1eec3e7863d1be2273c383857f13520d8c2978649014a06fc489876f055a0abc36d8a29014a0794110835b043621340c989f8837f0bbc16186db00121c3450a833f0c7e240c46b86df037d195e38382768c9327544e9841d18862f7c3ac818f185a30ec6288c67001613d442781a11a22103c28187f91a3a34cc28387c71ac63634637893312f2341417682150b761a5a2fec9fd06b20eec1de85cc8a0b277c28289d108de11d432485fd0c9227442378913016627544ed89e10f9e260c4e9895f0cae219c21786e10d8e1b8c31f84230e561c3429688e88bfb27544e9841d18862f7c3ac818f185a30ec6288c67001613d467e84fb1a22103c2818c6f132a1fe468e8d330a0e27843e38d8d1c36391c343862707de218461b87bb12663414318897905d9174e61b85d28a5b14b42fe464993aa2784059865713061aac4ed450593be27544e98bdf185a27844af89130166195c72389d10d0e11bc23a8df11306386c6c68549085e141423382d50f9e276c6ed838911ee189c1f78861186e1eec36589d513a610746218bdf0eb2063c6168c3b18a2319c00584f5109e068437086488d9718fc4e6829d13aa101c38689cf0db61c1c302464992f231bc17689331a0e1fec36540b393a202cc23789de8627376c6b18d6f0a1e277214cc15f08363612059c9d10d0e2f7c3b8862707de21844ea8c430eb2063c61e8c510cfe002c2798c71132a06846f889df1c3608fc17080b31c92276c6ed8389139a363423a8c2d186e27544e9841d13ae051c6388299040e1d6c4ce80a50ba6101c0cf81db140a0c4c04887de840f0abc10340b398e227443438bdf0ee2189c1f7886113aa310c3ac818f187a314433f899513a630b461b87bb12661fec00584f30342277c23a8d111a3a13f411f8e1b189a37c43e38d8d1ac6276c6ed83890fb2277c11f89d50c86275c4e889fd0166192424a87c08fb333f420788531a0a141c68c8991119235bc287853b0f7a057c28b87631bfe384c1f6831b0e6225641ee8e0f1bf6379417a88250b7625e4176477193c21dc43e38e4713a2276c6ed8389185a1a1c5ef862707de218461b89d513a610746218759031e30ec6288c67001613d46388995034236346f889d713be386c23a85d30cd627323cdcd330a0d1dc64ea89e11306274c32186ab13b51d1e15f841d13a51cfe67e82150b7623244128d6f05ea143c29d8de50f7a057c3b184dc8d970f6c68f84fd0a0e358c07841bf837e1bfa336c9d7014a19b234eccfd081e3414699850701e119263e38d6318e227443438bdf0eb22fcc5fd886113aa310c0c78c3d18a219fc4ca8c2d186e1eec49987fb001613cc0d089df08ea344468e84fd08de1aa46c683891be2275c4e78b6b0afe05d447089791a660bb42838d071a3226444648d6f0a1e14ec0af82470a2e192433589cc8c930e246f88e1b19fa16ec41282f5047637fc70983ed06361cc44ac83dd1c1e37ec6f28dda8c63358c67e8631042a262c286463199fa08542dd88c9104a35bc29d87468ba7344462189d519fa269a2dec7390f110f4e20483d3097d0a664eb8299133916ee688840f0ebd0636688840f0a06347469985070a121ef40c643d381520f4a29acd7906822242299cc370f75096e12d89de8a4b195c233451d93c2190c28243d3919e16f42fd812485db310c4a789d484b70a74416422f9332) (ReplayFast.packedGroup 6 0x1c8201bc2d1081e33f468889db0e72376c4e889df0296363470d8bdf0eb2063c005868717e62fec4308c3d09e6117c1b782291062050c6a689d3185a253c4e78b6b090e255c3fc817508562d6c2818d1d12f2244c23783091a6619ec6f888c5071227fc01c81ef0372341468c89911aae35c428787bd0a2e00dc0a58d7706860cf400188470aa2280446f81110e1d00de6c2815f0ec637fc70983ed06361cc44ac83dd1c1e37ec6f282f51b0235ac6b188c10fc622d201ac9cd1bb6276c49089df1502266c4cc89d101b2358c01a8037127a24c449f804108be0dbc1148577090e050a01bc9d11242273406c8a8113b6376c6b18035007a15dc36687390696219c238838b01ba27fc43e8df11c8e266c4cc8bdf0d0e2fcc4e78b6b03de05d44bc8d11081e33f43ac818f00162fec4308c3d09e630e4629841109f6140c4ed83891bb6363470d867b109e00dc170404185a2101c20689df02960d3c24b85fd13b61ce41a9861f05a2101c4e7840d13be052c24b89db0e7227fc2fe80a7014a028c04f83990aee033c366838b08e2235c02087070e0627541ea828b099a1e444e98a150c0e15cc2cf89508083273c15280c1071a026c26780408c3f18bc149884d084a19d429a86cd089215dc2e5848d0b8612b419d84e101a602fc46f86db0e1a065409a81490731170e4e788db0af61b84133852f086a282c3d0453593b61ce41c58471056e15ec28f834113a50e361c689ce86a70c041688407139e0e0420689db0e72277c0a589ff06fa107c14980a70146027c1cc857706521b3411f847105d6235c1a9848f07aa1c0c18e838d8af61b8429781fe86fb20f419c884513e50d1e29a8d768603277c0a5846908aa1122078c99512660b8201ec4df150224844ed8ddb139a03646b180350e7227444ef814b007a11bc22486cd08e2229444f88a908ce1f3416a87cf080e273c20682890a6227a44e9403d93b6137c4908e471502376c4e680d91ac600d44e889df1b1a386c4cd899917be1a1c5f98df101e224bc4e78b6b02ea25e401e8c6f0cd60c02078c9db0e72137c4ff83891c8e103c6888d631bb627446c68bdf0eb2063c005868717e62fec4308c3d09e6119c3fa8c450e86273c5b589ab02ea25e4401884f0342140c01b87fb05c234743358d3318de141c0788d0716b6079a1a0c5db0cbd0c06688840f0eb2063c5fd8861187a30e46298411001613cc67e84fb0a06276c39c89ff0712376c4e98c2d0cf600e442781ef05c22d6c0dc403d96d6273c18089d10d0e2f7c3ac8bf317f621845b5817512f2276c6ed803d0cf624ca180cd11081e2f7c3ac818f13a21a1c5f98bfb10c230f40ba89791872314c208800b09e626540d085031be2276c1c48d630e72376c0a58d8d188a200c49987fb05c234742308d330b96141c10180f11a0e274c01c864d16b6079a0f7cb83170219342e185c10f561d140d6883f13d900f64e78d11081e2f7c3ac818f13a21a1c5f98bfb10c230f45b5817512f230e46298411001613cc4ca81a10a0637c41c48d63029636343fd82e11a3a118469985cb0a0e080c47b80f10c9a2d6c6838747185a092a01bc9d3185a2d6c0dc403593a2277c0a58d8d1c362f7c3ac818f00161a1c5f98bfb10c230f427984750c661a5c4bb86b7076e0ca42248e47057200f40e08cfd09be115422f8d4d076600dc393803508ce37c44ea874309b20e2444a84fb18de2dac0ba897906fa35dc6bc88e706020d040f740d9939a276c49089d113be052c540899b1332036423a8633076e0d1c3e540d98f8e27344ed892113a2277c0a58a811336266430f893d12620d3c3a780d90f8e125c4ed873913fe27440a586cd071611c447789cf01ba1d3c3e38855071a033c40e8289017e14bc298880112fa048206cc5770b96124c1dd83bd103a0ed42a9840701b21344206825f051214bc4e7461f93b61f2a1a3c9cf13be11d419484df13b61ce422486cd08e20e2c06e87c70d560e6424983bb092a17343108553080e27fc42684d1084a10341a3825f0e461c0c23f807d053e187a4bec4cf02490e3606e87c70e72124c1dd83bd0aa621341b584d105e6220c1c6825f068e1b840468703096219944e943d7871611c406e83d685c334443fd82e092eb034c256495783421d0c33f8c53185a30da4a7c9d117be1d640c7868717e62fec4308c3d185a30dc6298411109e19ec4bc817516d506e612581b88eaf31143ab494b90aa157c415492192be274a48dcd6301e11a863508100921b33f42dd490989ce1394398437186e227322c0c74b0b01070e462850b124106f66028c0713a2070c0de48e18b9a0dac15c8356919b0c8c206879e806706cc01981a491831d3c42a879e8d27260c2ae86928fe7274c4ae84b687f30fe43f94891814e0294152482d905a276a2dec9050b792066134881890ef21dc23e47c184721f02438c2b108ad207e2a084c28d57004c00b83bd0d55154e2e6835687c3154c1f04615845a1852406c81f13c2276c4ad880d13a5216e5c185c1170120b64b6880c903f0b4435b89cc844b089410d45dd8bba279a406c9db120a203222cc9e10c96257c22c481383fe026c3704435886e29b421a481193b624142ec8871050d06f60de812288d7212c23547e993c2192c3f4446b9332255c23547f3895227b23ecc1d5021d1a76128890882cb))) (q (ReplayFast.packedGroup 6 0x6a400c818a83471f0451081a28e03277c0ab851e8d5711844c746818c96197e4ae84668c93274c32589d30bc61bd42cd46298fbe046a292c9e1130614921f1c72307c5187e2f1895d08ed03ce3db80f308e1181e4ea86410c7a06fa2fcce131bfe1d8c0af859f861e36121f0c3e113a515ce0a584488a3f1b3422344d18a96257444b44b387760ef424a82128827190c4e944118ea61d3c19043f38c2221da078c0f112650f9e28b82dc87571c8c22e437d8e4613b422e43658c961d721a9c76113a5018e03182fa8687178c2d34327900a11c43668184864b02043c742eb8bf2049211fc05f0199061627085e3030908ce4eb86f30e02127210bc1a7026206940f7c9d50e0e12ca070c0af01c204920dcc9db09be0e641c581330c55041e4eb839b042e076c083414f872627445f98bfb0f7d044661b874318a619fa083c9d70442053a010c01d00420d5207ac4e1045600bc314817e81e3189c1c98bfb10c230e4119873713a503be1d983b10b99038e5ef8b5b0ea9037636682868167384c03fc3ed121100de4ed803710cd01961458862806f00dc3138978806f2d6c4e98037127e391c3e389df006a27344908e1b1336266403289df006a0a9c688840f053a33f45ef8759031e002c4e8868717e62fec4308c3d09e630e4629841109f6140c01b893f1c8e1f1c6b18ddb1242363470d899b1332223c42787f91a3a34cc283807f13aa10744e8868717be1d645f98bfb10c2223c6218413185a0fca03fcd050e7e273c5b589d5083a310c4ed873913a21a1c5f98bdf13fe00e40f78c2d07cd01961538d11081e0a7467e8bdf0eb2063c00589d10d0e2fcc5fd8861187a13cc61c8c53082213ec28182ad055e225463789950ff2347469985071ac6276c39c8ddb1b1a273c5b589ff007207bc11987371266341439f81e7188a30b41258746806f2484540803708ce02cc5408921139a00d401b846713b61ce46ed8d8d00ca2a04490803708ce260c01a89cd1332266c5408921006e01fc6a689df054e103c688829d19fa0ab44e882af112a31bc3438bdf0eb22fcc5fd8861031e30f43a189950ff234746998c4513b623f400584f3056a140c18484671bb6363470d89cf16d605d44bc8803126634145ad8e470f9626ac6b181e70e7d01962388065130502ce4ea898280ff119c72389df054e103c14e8cfd1a220ab41578ddb13b6363470d8bdf0eb2063c00589d10d0e2fcc5fd8861187a13cc5b5817512f230e4629841109f6140c03f8b6b02ea25e44e7846713be0a743b789db0e72376c05980dd13be0a9c688840f053a33f45ef8759031e002c4e8868717e62fec4308c3d09e630e4629841109f6140c15682af112a31bc4ca87f91a3a34cc28384e105720c3c26c814b0d9a21fc46f8e090ace260c6228803126634140718df108de1f2c21583b30802151403b832081c7277c153840f1a66344468c89911192142c3de8e47053a33f43b787391c36246c28b853f1046209c2888e131bfe1d8c0af8d851ae2274c6168d590bb60fcc2dd869d057e14c462d826d0f4d037623880dd00ca1a0421184b904ce1fdc3c840b393aa260a03fc805007a0e243e587f513aa311444a880318de03c2032c03d13be0a9c688840f053a33f45ef8759031e002c4e8868717e62fec4308c3d09e62dac0ba89791872314c20884fb0a060ab4157889518de26543fc8d1d1a66141c70d8c45100624cc6828e4707121f2c48d403d9be2229201bc9df006a0a743b789cd13b61ce44908a81133626644e88931006e1b3421f838b08e2138406e803d0452019421189d480cb099c3c888490fee27544e984b90c82235201ec9df01ba13844e8814b0e721dbc14e80ef1092050c4e782d1055a125c16d8703037215ec37082670cd214bc3c6835b0a3e029c2e6843b026e04842b189d50b8e155a01bc76f13be0a9c14e803705a20abc4ed873913a2052c06c89ff092e0194426836b06ca283c1a484d1084a220c391803d04ce21643c7807f0296244c234847304060df409280830f4a0c9c25e864880ff10ac24a8399026a131423f89cf13aa01f4383827f037e17c40838801024201ec03f843b01ea038a032c9df13a2052c06c8497055a0abc059811105a20ef424a83990b9a0d6c20683ab0dfa131403b872300ca02f42474111885608fc17582d113be13342e389d3094615541788111091d0bae21189d48167277c153849713b61ce44ff83891a22103c14e8cfd17be1d640c7800b13a21a1c5f98bfb10c230f42798b6b02ea25e461c8c53082213ec28189cf0ede0ab401b82d1055e376c0a58df1007a099c020842b122608fc50086db11c62154428835b0ea6029463789950ff234746998507068635341758873064a275403e89d30e0e02ca1a1c9cf05a2277c153840f053a33f468882af0ede052c6c68e1b14021b6c42a835b1ac6029404f8c6f0732265421587f908d211cc68e83471a66142446287bd1ade145c6c2815f0ec637fc70983ed06361cc44ac83dd1c1e37ec6f282f51b0235ac6ab89911a32341433d893284530ab42e3810f140d06e60dc855513a506e624780bd0971050e426836b01dd038e07189ec822302f425c40d993be11bc1d7842a8083276c39c803d04ce0b441de83990b9a04d41ad840d0cd209ac09287210a62094c05f8120807b276c03688db12ea) (q (ReplayFast.packedGroup 6 0x21242ed86f30a2500d64ad852d12a6056423f897b12e61c8c4e9816311ea1bcc1ea4021801a00844e783bd077617344ed895b092a124c4078553084a1c8c01a81350e1a13144ea84d30cb2260c20f4035801a0ef41dd85cd101e276c39c895b0926154c1aa840d084a006c26f811b006a1adc24d81570122100c07b84ad0682274a07bc8a111360a2201ac00d077a0eec2e6880f13b61ce44ad84930aa60ddc33a836d01ee137c4ed895b0e7200341de83bb0b9a203c249855306ee19d424d811b06aa1034212836d0036125426980270562276c4ad89531332266c24d873913a200d429a822b0d861aec366817d071a21ba07bc9050a460ada00dc01b02660e6400683bd0776173424a849309be1db4010829d098a27544c1841301ed006e0998399001a0ef41dd85cd13b61ce44ad849309be1c8c02f89d311ea109401c839506ae18343b789cf003614c4319804184ce09aa006c3bd077617344ed873912b6125424984df127e1f1c4a2893706b20034099839901ee1c8c39b86e70035003624987c70d6e25141de83bb0b9a276c39c84df12b61b5c24a848d0e562044269800d023615140ab802706a60a4c1778091151e273c1bb840d00821f343e789db0e72256c36681b913a501062e5818908920104004838b100a08ac48189d10982166c4e98163033a067c37085c30fb60604182401b892a04cc1cc89d3105a134c00d872309261adc3b689db0e72256c24684df139e14c42c481950d6e0ef41dd83af081a0b0c08e835a832b09ac3d68267023e026c1df87030e16173c42582da823f02ec0558434823b0e84221843f01860314140803b02fe047c08e40f793b61ce44ad86d7139e14c426289d508fe01f43b689db0e72134c3838589096a150421d839510ae03dc05b808f120619044e9418189161902020c181089206544e8400d89261f1c35b89db092a0ef41dd85cd0e5620442698937128a1ce44ad848d09be0034020876f09da0a4c310840d0702273c1bb836f083e1c8c0618163077e274c37b85db13a2037440283c702960c0448c85cb017a0ce400485c280831f1c2498495077a0eec2e6805b0e56204449b894513b61ce41d7848d09be09dc221843f07ae137c24983af092a0ef41dd85cd0d6e09dc006872b126e1f344a289db12b6123420683490cd2273c104804100ee131403a89d30e46176c3f989d10d6a1a640fa43d786b60fdc1bb83d706ee016c40889db0e72256c03b84c50646274c39180c3018a176c1df803b0eca20121ebc9d5012e17c41eb87230186006c06283bf00761d9419143d788fe0f5c4e7441f88fe13144ea85f107af1c1c2054277801a1cac49b894513b61ce44ad82930c420bbc1bb840d0cd2082426289d30e46176c3f983bf100a02f42bd4209939e1f343e789d5012e1c1c13b857a80430d4c1de83bb0b9a276c24a849309be134c1ab837706d623d4391847f0a5a0d540108493092a0ef41dd85cd06a6276c26f83d709a60d5c1bb836b11ea1c8c23f807d0e72256c33a841f13ea04d44a0893100ee10344ea89d1006e052c35d844904fe035c1bf89130be2050c10481208a5b256c3b3807713a900862498495077a0eec2e6835313b6137c1eb84d306ae0ddc1b588f50e4611fc03e873912b619d420f89f50042177c4a0893100ee274401b814b0d761b0422489130d86035c206837f0a5a162a2efc493092a0ef41dd85cd08fe134c4ed895b09be1d9c03b89d487af20b44e94353877a0eec2e6849307ae0ef41dd811b026617344ed873912b60ebc24a84df0f9e251439586970f9a24dc14982ef06b20ddc20681570122134c201826b06a61e040c4838a86a70244201826b0f5a273c09989db0e72256c3c482f31206172c0c4881d05120024402826705b6229c2d287030cb61a5435f835287af0d5c1b6837713b61ce42ef89db06ee0dac39c895b0cea0ef41dd84df07ae27422efc78f13b60ddc1b5873912b619d426f89d30072099a291c9db120a148c2ef43d782ae046c2e6809108060db41bb89db0e720aa44e782c3011e1e0413541e383c630140c7875917be28ac603414d93a2053430b41df939a00bc0ef408f811e0f5a0a1c36d028520664fb89da864f0c9c4ed47e3942a276a2fec5fd13bd1f264f489da8cf3196433c41f7809e2062078c1f701e11f164f082c5093113b63b7835487c713b41f1461f8c3e276a350c1150d410fce32e83f2806700cc4e8458190d21602231c46313ad066e0cd89ce876f0edc4ef472d93c6278236bc9ff13b5198633089da84c7098c4f046a38f8a27c2338c9bf13c108be11789d68c671f8c4ec446593fa277a1dcc7c50e5904b61dc81d502590b9e4f082e70931115e4f084651526115a185c30b13c110d621a89ce85530aa4319449b8f9a126a2b2c7c90ac9056e007815a872b0dc41ca44b981361a8c36186d7097118de4eb86710c6d209e2c8831d0fe5208e1398872889f277c1948a25089d20764ed88db12ea233a2eac5d510091fde4ed886712ba17921d2c4d90749070e4ec8d4f03851f7e0b2834e83870c3c0e147c190e227823dbc76f0a3d1e862ed89d28ec308d437880a504421ff415682af0ce11d762a2880e8eab21544e7473f8c962574232473780be22342a2880f08c919e64e9895d09b6176c33c83cc85ef27641b5805f05ed1c9e16082fc8033) (ReplayFast.packedGroup 6 0xff420083b30666093c3b082af13a211bc3b782a70e82276c39a84e90d9a052c22687e504d604d439b89e10a7e274c2ed81210a62273a3b2c9d903f221040e087608bb3276c2ec87690e5e04823b0c06b06411d3653989d28e8322dc45787a88e6f277c0a581948e4b22a444f87a88bab236c2ea44dd9bb6379426e471f93b6256c36b4451853a11422c7c9db0bb6163a38dc4d913020b9a388c9e10f8e1fa22fdc3af0bf502ce3b180b2837315ec2c181b88e17276c433417f8222265201dc9db007605fc3b2886e882b20cc4a542b388060acc144427988de1f9413c84148dcf152c4ae81528dc7276c39a84e887070b6c1c146a19116276a1b2c86706c914061b5855289fb13f4280849f1a3913be5b5817506ce25e42774697985a04421b9c40d05a21aba150c62707d10a6e14d82a10d2d04063d787ad0d420dcc08046d9855a0abc34b40418ede01020ccc74103311b463fc85031a3a0c244a346c593b61cd446c847a8d5f1514203469783ca26dc2b685328ceb273c40089a5024114d64ca884f0a6a31ba23dc47b13b513be4e98c2d0cf624cc27781d118dd037e0e8871a81ab035406f833a8ce720244ed466f93c215b412a465998a2319a323cd11081e265a31ac0a5139918ce15c88228b1733f43fc858a8c4313644d44297852e277a2c5cddb1a22103c68e85030b150a5e23a8297076d16d626f891307f6234208cc1190b6a1b8230bc813139d07b626c813103da1a2a0d4c1290aae05b40d4460d84aa2782222c52f0889114e2a58452811302243d4446d90ce080a1dac9df08da0a9c19440d793aa1c1c2b480d681a7276c46d807300da26044338721076a034c288871e8bf7278426582e68bf3274c32583cc8bbf1cd4092447b88e229cc23d45cf8bc618d22e1c6cd0bc9162e69989ee8b0b244c2264575920a116a1f0c9d30dea0f821e8c2390e0e19b21e3c8dd100907fe30283c70b0a17ec1b183d08057048c2a8802b0f65024e04d81ff0126049215bcd1913220adc6934573985a0fc43138978816737fc28c80b2820b1e7c08287a6897f10341ad419b939e21540cd417d90b21e44366817c815312fc05484088ac3278443388848273155409c45598ac220cc415454f8afe16cc1b1844a8a6b0744299c9d3185a14ca254c96d0d3620fc47984a88a5b09d419683208a4711c436685728a231b34489844c898313044f044f9872e1132277c9d51886107444344c18a86257422b44938ede0d3a245c6cd01b10c164828304884b00142a84413882627821ecca850f1d0ee6053829306d62732031c0a707b2018c0e8854d13990c66234847313d5018e1ec86d9014e27540318989139e16242c3878b073e15a4090844310aa0c6403189cf014e0f644ea85890b0e1b641cf844310aa26243c585ef026204843688155077a076424189d313b613842bf8583084a1dbc29e89d90e5e2804162853f113a124c229431989161d344ea85ef13121dbc2a2831913b209441dc882b115a20cc357448b884a160c4ed431985be076c4e6815906321802212c9cf014e0f642c386d9139a1b1436886df101e2764212848a888b1ec41354099832a113448988c680c727340318445014e0f642218359139e2dac0ba85871b1a02644ec86d90d8a1b4436f848b082637c41c9818f0016103c67e8d111c92310c4ea89d3185a107461d84f518a2319c27d850313b6376c416838906ce386c61b87bb109e13bc17044938a962012245c9cf05a227540aa83550b96274c2bf89db13a618fc4b6870d0d9e1b6a222c9db08be115404c89d900c60f6436c80a70da21b7c4e785890b0e27342c182d104420254212843f055a0abc0f287fd093208b40484443854e13e2212c2d108c2276c39c86cd13aa0d5c1b889d30afe18fc4b6870d011d104e1d782ad055e0794338409987b20af403186d90d8a029c368815501320dac4e64099939e16242c3816306ae0d6c4e6876f055a0abc110866903ca1ff411689db0b06104c4ed82bd09b2131c25e831509861f842a58835072e274c04c81851405104e1c083a305ce274c2a58835087e15fc0c2857b1009018e4e680a7082627641ec82bd0db21b440aa86b7012a0fdc407836b139e10341c0876f0cd2274c4ec82bd13aa260c354860513520d8c500800504d6244c2018595042e159c2a8883500c5104e4ea86df0936273c40089db0c7e274a1ecc9db082610941ec89d8884b278443386d90d8a1b7c37183a712b61f344e989cf1002191c3e185db0fce228c25643d993c2104c16a88670dc627343b089d513060f644e9441393c2219c371888513a50f5e16a82b90fea27621e3c7b10cdd0e8616284d086a71c3433943439bb635c4287859f13650ce66ab8d710a1e1ef428b85f90a210c161a189da856f26443d187b91a490a06133857b0bde234a13bc30f1b0108264f089c9074506e626c84c90fe20cea0cec96311ae20120cac9df08de0ebc226418989aa217a0c0c9df07660ca2004c9110011058e04a89cc82af0a741db41278806049a004c857001104764e8846f0e21024625e8724806b278439585748043153c2ac8444803701d4039864d139d00364ed873909be256c36b83bd092a0eec24985cd001a006c4e780210ede151409a85810242134c15880351262266c4cc841f13b61ce44ad86d70e46017c47a89d302c6))))) (q (q (q (ReplayFast.packedGroup 6 0x13144e987230bee276a158c93715320fdc24b89d8846b08e411a85ae84ef05844e8427182320b6a137c96d11f109461bf83f6849f358c346423f8bf627820fccd4f13b214a413b41dd93b6257443387f7024a2a1401c41c9939a173411f415190d214f40748496802f005c09b815109c20724366876f054e16140ee874f026e094444c89ce83bb274c36686a30b0a1d3c4dd89ce8393274c4b687390ce5005e27089d312da005c00987390e0219ca044c0890f3d06e64ea863d0e0e15fa0d7c9e105a212820a2c9d3096e117437b826c812f005c007801313c20e64337407b8bb6276a034c0150026249a02ec2ad0a8a173402f84c48047008c15381bb0ede0a744e8826704d6219c02e89371256025c4ec81450392020c395857b0e4202fc402405d80460b7c1538a8b122606ec3b7829d13a2099c1358403037207740d781dd03721dbc2c0886705be04d4545840304ce01ec0418121024a15ec00281ad0e6a0cfc19989d503ae052c138855100ba01a423f834d05f6201c24381e0835f09bc4ea8983035e1dbc153826b0a5e273a0d7c1250c5a1c8400281ad0d9a04c4199814b0b0a07e40d3409793a2052c4e882df05620a74133876f012e274416f82b10806075c138824f010604940028013055a06cc0d7812300d211fc2e689cc849f100c14e82670ede0514127852f139d025e4ea82c7125624dc43382df1516244c4e8840304ce01ec04181250af61c8400281ad0e6a0cfc04b813106660a3c0d384710a221544246848700d60c8c1a482fa858f0514163852f139d0b1e545829d04ce1dbc092862d035a144419984870e990ac602f89cc84df100c127852f139d093e16f8a8b053a099c3b781250c5a00140d686cd0666052c2c2827103f3121c2a8805d0e990786288847083bb1dbc14e858110ce04d4133814500f6020c090857b0b1e274a0dcc76f053a160443382df026a2a2c13389d90e72256c0a2807b01060484092857b03f206b419f884113aa01dc0dc832303ae0d44262872311ea1e143d08892828b182436689cd001a03ce0a5858480470b34153890f12221dbc14e826704d627844338145059a0a9c0dd876f04ce09ac0798022828b27644ad849b03c2278414e849b0e7204d4545890f1222099c3b781c902420ac40ee87910f1e020c09281ad107220fc3ed890313da05144e941e1861622ec4b981e113c2256c433813500f6048415887c1066e00dc36087c313a50786163860907aa24144e984590de600da0a2c6f30289077613387d7035a0f3c4e741c98a62273a0c5c9810d0103ce153876f04d614bc4e7402380260abc12789e110ce2a2c4e88403053a099c3b78125000a06b439a833301e607e44ad849b0fba1fbc292830b0cc61ccc20c89d509b201ec03b814b0f820c8c138803706920d442a8822b004503ce14e82a704ce2a2c09281ad06661cd4002857b00260abc12789e110ce244c4e88403055a1dbc079800513a2100c153829d0ede05840e487350af6391c4f081351c36244c5f981e313a2100c4c1833f0e4204c40c58235139e2dac621853102ea04840a7853f1b1a30f46b18c510cfe35dc6a78bf303c6002c0ba814f187a13cc67e84fb0a66213c2c541c993aa09c4169805d0aa103ce63780f302960c344c1833f0e4204c40d3855100ba0d0c4f0876f03c209bc0e481dd05f20bf42a58371069214943c7807b051e24b21a1c3c307821614288817102de1ab41b8824c861b2fcc0f1800b032e30f42798d4f054e386c14e840f1a2233f4622874309f6265428187f916d60c2468e817512f2200c4998d4f081e33f46828d191322355c69988c51c8e36341a140f3920a198c1b889cd00be201c07942cd826a004c1538e1b03761dbc14e8bf303c6002c4e8826704d6103c6888cfd055a0abc4eb8c710c4a18dc4ea8c43059a27646a78369139e14c45b58175029e30f42798c51056a19fc281899506121fe468e8d33118a0f644998d051a3226446ab8d710a1e167c4e989db0af6160c0e189e11c8e260c321895d067e119c6c6828f02be358c123877b0a35070e2c1857b024a0a7439a89d31a9e355c4ec82a7081e344467e89d5029e310c5f981e3187a314433f89950ff2347469988c51ae2167c00584f3056a140c184850f061a386c6f8876f1bb61b1411b89050a2e25e417685bb0386392419f81210dda14fc6c6893f05b90f660ba814f0a650da629789ce859b1dbc153826704d60b3429889ce859b0a9c14e89d1055a0abc00989d70c4a18dc4ea816118e204d470d81bb17e6078c005840f1a2233f416689d310590b365ef81970d0e189c1f48c3d0a660da44e98c2d09e624cc1768111056a34144ca85030ff20f6c283829d054e36344e6820713c2391c4c182690a3a18c20c6cddd031906ee3b782a704ce09ac3928741059a06ea163c3d9058d06ee0dd852f139d06ee40289db13a204940dd86cd0e6e27844ae89d284132574104474d85f60be41b882c10f1d13a639a84a510820ccc4ec42cd8ede0a9c133826b059a1e7450089ce859b1dbc153826704d60b3429789ce859b0a9c3b7826713b61d344e8846f0e821c941358403055e04940028735094a13a4366814b089a0ecc20083fd059a1f942a88765024a00144ed87350e9a1dbc15382670e8227440a5826b080611bc27486cd089a0b342a882af0fca) (q (ReplayFast.packedGroup 6 0x17f44ed8081009e00240a5870d0e721b5c02289db000e089c48c81b1005e06140ce828707aa240c145878e808b1cdc0068585103a11342348473088e0ab42988133012a02641b8836f008a27ac2e381e50282275448e807b064901164f58141012201ec251804511c609ac3a9879281332a4449f815505aa1f3c4a28943126e011c39589d113be01944e689db01021cdc0a5804f001a161439c881d0e1a105c0048531007a0d6c25f86db04d6024c08f87ad00f609b438182db09ed020637b884b0f2d01ee133828b04da1554485406593be118436689db0e1a1ce423886d700f6276c39c847111ae1b5c00489d30dee1bcc032407b93b6235c4e684610d9a28940048531007a11ac03d808105e6182442483d50b4a1c0c1ca80a5093901ee4dc84310ae20e3a027c9df00c22732023c2d50f8e25144a1893702c6055402389cd13aa1c1c2f8827f00fa04dc02789d100f6037406089db09b6274a03dc9df001a052c03080a9032a111c22680b10b0a02641e983450a8a11a40428a010db61d4c3d8809f05820e5425f831f012a21641b789190121011e4ef813702aa00f449b8943128a24fc3e382d5008e1c1c2f889cd13a2052c2d8816503d2274c060800d01ba02c42c28099088e1d4c2e38545083e0b643a88a08808f055449b8943128a1f1c16a89df13a2052c4e9804700c22732023c165139a003402385c700f6111a023c9df139a003404a89d1008e13344ef89d1029604dc06880c101ba06542d680b10b0a02642a284170ea601dc26282d903ea282433486b4808f011c26d89da82cb274c4ef813713a2052c4e685cd001a0ab428f89db0e721a820aac9df13ae27440a38155040e27320aac9d102ca250c4e9807b13ae051c0aa844680f7037403d415593ae055425989cc82cb277c4eb815502ca24dc4a1894515221f3c0b380611399059e0b389d702aa275436689cd0e1a00340528221040e033c16189d30fd607fa0b3c167096627320b3c9d702aa059c10389cc82cf275c0aa844682cb277c18889cc82c7058c408872b139e277c2d083111399058e40889d50e56058c0b289cd13be055410385a1139d05960b1872b0f9e0b544e680a510f60d5c1b8870d0a4216f44ed41638f9a251449f87cf13ae168c2e289ce817f092c05f41039a22346416440f3851627b448787a88187274411c8131034502fe3a38756807b273401e89df00c30b4435b403d93be27444e782d1139a29b42c38589007a029c0308167017e2004386874b093627641fb880f0cd2030c1a485c7077a04a418c40c3939e2734053835919fa018436f8c6f16d605d41c9818f029e30f405f8801093627641fb880f185a04444ca87f9186e274c2c3870d0cd210341878d4f001613cc15a89d10daa103c5f98d111b1a16241348b5b14da00f44ea8c430afe14cc2d98363135210740dd893304d61bb46828e1b0b1a0a3c68c8b831ac6264444481c3031902fe03086bf0daa273c4e680a713a20b442c3858904d229b401e80c101a202fc09b82d10692276400680dd0aee15142e3841f059a0eaa05fc0bf0812165c3b7830b13a502fe31789d9001a03742d64061939e029c168816313a2161c2c48269007a0be4030804713a5018617c89cf139a029c5368587007a2004386874b093627641fb880f081a19a44e9864b00c202fc4ec805f06d60b4424481d705ee0bec2a785b306c626a41608333068502fe37e854f0b6615fc01189da80c3029c4e789cd06b2200424d89d907ee203c4e9864b055e161c3868669081a1d2c00082f9026200244e882d114da162401e875d02ca0e6418c81d903aa08bc2a785b306c626a4487889d0a2209ac39484a50f2216540818606808f273409b85f113aa0d244ec800d0fe202fc32e813105a2273c02389cd026e17c44ea834913b200343f885ed017e197416889cf00c2273409b834913b200342e380dd0aed0186030876f0a8a107c03b80dd1412166435c80f30db5018609b89d50692276400680dd0aed011e1ad84070d5e0dbc15785c7083e095c03b840500c2030c121859901ba011c0da814b0c890d26168880f0b8e01721a1c89d09490c664e9864b0e1a120c270830d099a153c2bf85110fed0c364e9864b0e1a002413484a313b6152c37488051206144446c88d711c626f407042f9939e273405389d10b0e16241348a6d007a0be4400870d093627641fb880f061a192c4e9430d881a274c24d89d905a20c2c2e3830d02ba0172186c2af093627643a582d10b8e1bf402e839913b6155c39784e10b4e1b3404c430b8b6610241b1859504d50be64ed84db13a505f6331817c85bf14a438b42dd8d8600da166c95b13b50b1e18c84f88563126c090403d939a273c4c08d631306311449889251532029c5ad8d8d0c4e0e4c0c7800b056234444ef8e1b06b233f420782cd058e184436f80c117be0d9c4e88bf312f231bc3438c3d0e86200c27984fb132a2dac49985030ff234141ed8d190a0e26444648d6f0a1a14ec0af82471ac614ec0af89db1bb6175440283890ec6236401e85190c9a0b740f385ba858f0b3449c892515320b1c05f89db0f86274a169c4e111bd0b362c3893710021c342c089da858f11f445188048563029c1bf82b1100204dc1bf898313aa0b1c0eb82a2858f029c168835b06e20fdc4ec89370936200409b89df0d5e) (ReplayFast.packedGroup 6 0x25742d384ad0f6e03ac257894501c1007600989d513a2007403589d9010601d44e64083877a05740ea810f0a221384054872f125619ca03ac0010b9a0d22035c8750e960154003819c8047275c0b08290803b1dac3a587b111c6273a009c0a9000e27640748013003a19a400080b70b9a273200ec0130152001c4ec894513a200044e7814b003a020c4eb87d1011208440ed875d139900764e880a90026273c0a5834505aa03a4073892b00ae0144147898310ea1d2c03a89130af6260c43a874b003a17bc46583af03c100761338125000a13a400e805100aa068a00ec1e1091a201429184e10a8a10fc011840d0646007403583950aa210640c140b787ee2732044c0a901d2273c3a5800110ea24ac073894513a2052c00389d901060a4404489d70fa2260c4e987090afe22fc44e8211092a0c72044c9830a9e274a041c9cf0aba260c01e870701c6273405b85cd069212d203ac28111c5004e009807514c6273a03ac075002627440ae83bd068a02a400389d905aa251407480e7125624fc4c188750e96020c3ca87ab0f5e1eb414089cf0112215c2ae8903091604041c1831d01821c1443f843b037e0aec01e81d5120d020e206874b00a2015c3d285110f221e344e683950c02273c4eb834d0c72020c0ef408993a205741de80a9000e276416a894501d224ac49f88750e96273c4e688570f5a1ebc3ca840d130618044eb803d0e0e0dec4e986f70de6153c480838303aa2582041c14d0506186a03ac013081a27440ae83bd0152001c4ec82d5128a03a4073892b127e21d43a587b100ea14bc4e740758f4a033c4e681e1040e18044e989cf007a08cc1bd86f71201004e4e8815d077a0d1405480e901ce1d2c00987b101121e9c288808280272744054800713b2251407480e7125621d43a58013080603743cf826b077a05742888329130617fc1c584e1139e273411489d307a20d8a009c9cf015227444a28983022e004c09881290e12274a009c0a9022e157403a89d102ba0ef4009894501ce24ac4c1800113a61864061891302b6120c27086730e0227340a2899c818710ac0d380c302da156a041c0830f190c760f0843c82b7003c1a9411793a205741de80130152039c495898310ea00042bd811702b6275c0f081450fbe23a20adc1d902b6120c0988720842308e43838210828b273c3838009007a27440ae80a9000e27644a280e901ce24ac4c188750e96238c3d581450916274c3fb84710c3222ac3494145939e1c1c1de88e90aba0c742c889cd028a12d4270822886a715b40ec81b913ad0d364eb803d0dc90d1605482d5053a0d141de839c868b00041a189cc8577274c4ae859b079a0aec0924343853a0db42a94325800e23aa16fc2df03f108262a5820886331cbc29f430b8e1a1b6a061c4b5018612ea182c46108a10be63cd82f704b109be4e0826f05ef127c68c42998f7a183c3118d6305321d8a179c4cd05a20c8a176c9df0a8a0d3a0e4c1c90d3e2fcc15041ff985a07fc4e942db92d62fcc4e241ff902a07fc20e8c4512d50b662a5895d07450b5e4ed873510f10b36343886085931a1c4b542b393aa274c616841d0ba509fe4ad80070ecd07be6ab81ee822b277c13f82ad055e0a9c3b78867022a22dc45988af09be19c433789d30196273c4ea8a67107509fe26f834b13a109de0fb874283df376c6a789d913821d7c28581f90f7a35c42cf82f502be1bea08ac11510ce137c13b811509be113c43389cf117222cc4e981ef13be137c13f427793ae277c2098277065109fe15782ad13c215b4306411593be11bc4e8411385ea1372086c51f07f621b2085c99b02260434085811505ae0d920bac1750d3e2fcc4e2407b89e201ea040c00b03ee13cc027808084f3002c0fb84f30e86020204ec053013909be69a88c484d334d446442599a6a141a12bcd33119109563fd84fc84971fec68f422f8ff213f2113cc65109d07fe632893283c7078c61e418f831e30ea0fbc18f1879002e0c7800a83d31c5461c41c98c4e0fba0e1c627072505d60ba83ee835306a44e84099920a026202ec2b900b9005600a82788057051c01541b58d2a12e20d8c0150391068e2ec8804833b015c1a9418d84de2762034c1db00d105fe43585d482cf09544f040df81be275a0b2c73f13c1058e4b4879882af0b441eb4155860a276a0a7c15713bd05060ce89da82331a044f040e386ba273a06ec913056503462b186550a8d030608a811881531dac2c0404596d605d40a78b6b02ea0e4c0c780a918de011461e88430d2e2652054c66b13bd02662f1857b0e7225b4449409190ce149203dc4f300f502064ca884280f705fc421406598de19ac4ef405382ea0e4a027c9d51886107432c40478c7a014c30885d703ed01160058c3d09e5001e4e789d3152224fc0aa82d50f9e1f1c4a28943126e058c023872b13a2277c03289cd0bfa276c0408737009e1c340a5800d0b0a105c39c881d0c9a1b5c1c48ddb088e0ab42078cfd1be200242988d111c3600f45ef8759031e002c6c68d63185a30ec2798007014a1734637856b16d6065c4a782b50752038c61b87f90a0619ec1f88d1d10a624cc2838d050a1234643de8991119235bc1f3890d05da171c12c88d7120201ec1354007952224fc0aa82d50f9a1f3c3e38945128624dc0b180470e5627444ef8065139a))) (q (ReplayFast.packedGroup 6 0x273402880d303060214343840f13aa310c0e181b90a622fcc5fd886103ee013c0e1868717f621842bd8d4d139a0f7c6888d8d0016107427a8389105a0d345ef8e1b0bfa0a8467e897109f631342818505016a39245b58b5b03862fec43082a112e231346ed8d631be22734170858b136235dc6bc833d131a0fd204cc583013102d61ef800700260da4090408593aa18f40ab87390806273c0dc853102da046c48981a7010a02d4171418381a605444e7817193aa18f41cf819c813b07244308bdf013a241416b82910c9903b637a89050bc603b20b7c6f5120a173a081c54b0ce61b3c05785de81a727640b789cd058a05c40d384751a2211cc2348d8d081e353c02883891be22d6c0e186870b6231bc0f689cf16b6070c343805102e2244c4ec89cd058a069c38d8bf317f621840fb816f0b6231bc1d084751a2228a46c6840f1a9e0e246f8852f061e059c5b58ddb08da05940698c2d17be1934088807b017e03c44ca85031a0e0c240c181030a16355c3de8d710b3e145c0af87631bfe384c70d85fd07da243418d81f90d0907b66b1830f099a273c0b38b6b094614bc6ed8165185a12ac2538bf317be065c0c7811100f603fc05f80f1132a140c68383090306040c2848d6f049e14ec3de824505ea145c3b18de51bfe37ec7098e0f07ca0c6c39889591c360f720d3c3bb077a1104280417182de27344ec840302960d940d2817113b2052c087417187760ef402e88e082df363420789cd13b20b146a780510386002c20189d51886107427a817102de273a0b8cd63061e1adc4e78d110a6214bc0dc8bf317f60b3470d81f7009e05c44ea87070c7a0cd40b6872f0e6a048430c823282e32f7c34385fd02360a844b88cfd1226313427d850509fe219418489c10a1235bc6c2815f048e05c405ac867016905c6724891e82370dac4e781b90af62754383863d058a052c1b2811b09be0eec1de8399034e173402d81590d9a2414542835b062a08a416c8005100a1544169416f80a227544c489cd13b20b143aa874f0c7a100c298852f03721c1c06b857b13520d8c0b78913053616d4236876f05ce0c5c203416f93aa1c1c31e8989135200144ec81b90ad22734162814b06ca085c2a8811b07760ef41cc85cd00b505b60dc857b120a178c0b6895d10ce224a0b6c1a700aa137c2294131939a0dac0a58365089e069422483bb077a04c208dc14b089e10ac37382ad0d9a17943fb85830f8a04d40f683670235043e4e6836b065210ac156816f02da05c4087824c834f27540dc863d0e0e0c8a098c16f02e20932095c6cd032901464ef83af08de27342018737089e052c22a845f055a069c098873913be1cdc36683af00a219c400383690256150c35081210935069e4ea84cb025e0b4435381a502da16742e68545012a01dc0f98578825714c44e740518806014409589d482632764201813113b20142098c9d50257277c1d7846f139a1cdc227814b06ca0ab41c181a480a3277c20183af08de273439b844f02960d94366876f055a0e0c02889df029611bc39b8403139a0d941d7844f055a0e0c0988671126a08fc4e785310d16150a028c9cf034a277c237813108060ebc33882c504120ba4383852f0a62069c09580510b9a04d4261807d08160a3449b86990c3220bc2d4862a870727341b5816d02e205bc1c1423f93be08fc1d7846f08061cdc227814b139e14c42a181a5026a05b42ce854487071674126436993b226b44e74367890605b40d340ed900a03b4070430582960c121b2c2af02910d864ef814b02890d761cc854502910d4e05982e0869b276c435858e851f2784433828f031504c62018131034d01be03786c50d9a172a1a2c36b0b9a0a9c1b04339903625c2192c96f03fd08a64ed8125135208a401c432393b61794362862105b10c76616896a861b386c02b84650b15039e03680e685bf2fec16642bb93aa26242d9429b922611d43d441b7880606dc0d2429180da01cc2f24283922623a2059cc4501650a063438970802f005c087427f80a609dc343815a84df09dc13c89950da1092e2da84488467158c0df422989b20b620adc97102b5089e4b8815b0b15015e15380568423264413441e590ca27ec14d8cfc83bf276c39c86ca82b73114626815b044d068e6828182833b14c434e40b392e202ca0c1c24b04dd057615c815c82cb276c48286490fed0576378857d00b207342a2415b985a25aa0a6c9d91a9e0ce20a2c9df075e0ffa094c9e109920ebc25041178bc22012080c25d10f903a64f0886702c9039e03c81dc81bb392401e8e4681870b441af40c190ce09fc32b40b7874e001c4a940b3989a07fa044cd6f0a1636143de815f0165020e29482df1b0e091403ac237016501ae63789d10d0e065c4b8857303fd015e4ef8475089d01562ba89da80a315143ef4023814e0d5a009c01313b5003e007856d021d007606581e50ada275c4ea87070d51004e4e7801313aa00741de802313b201d44e6402390ea1d2c02a800703390076011872f003a004c4ea89d110ea1d2c028805500ae1dac257893705aa13340a5806b0d9a1444245857711a2171c43f830c80d71dac19289d900262754397874b10ea12bc49589d1071613844e687d900e9008e00989d513a2275c0e8871d0456000401183bd021e138404181610e5e007443a874b13a6) (q (ReplayFast.packedGroup 6 0x21942f085e301f22f7c07883f503ce341401981ee81230f8c39381548107376c5ad81c3001607dc27982b50a06353c1848d630a121ef44e682a112e219444ca8865138235bc6c2815f0ec6137417a824f1322346468280b3027203c2032c9e10faa1302010cb5b038601444e689cf17e62fec3df85310a5e3444343800113c225743258e4713be020c4cd899900ca100c4e6800113be0d944e78a630a6227844ae864b10ce02a408c88a5100a17842ed8121100204d401087e503760d2a032c8670122046413b898112e6031c43383890c961ce404c898103862fcc5fd87bf04ee37c44cc8e1b1b1a002c0fb84f30d0e2f7c150815b034203ec5ad81c317f61efc13b800b03ee13cc3438bdf0542056c0d08981188a37c470d8d8d1a2227340328ddb01662dac12a89fb081e1c7c3cd89ab11ca246a07dccfd006e08bc3638c6f01660b846ed40c793b205745b58c6f04f2265401f80b305420fac5ef8b830036216c4d586f50b1a164c2bd890f11fe10cc30e813e807f27646a78e1b1b1a09544fd8309007e02d620789c0810700042b0405180a2275400089e10c9627340ab86b713bd01464e680c713b2353c0418e1b13be36340e189cf17e62fec3df81f7009e14c429789d50e0e002c621841d09ea00044f0864b1c8e0c3c07d892f1276181405a8cfd09f601444ea89cf0a5e277c00089e1010603ec49787070c96181453187f70d5206ec08640518e4217c41478d6300a2162a07dc9d5000227844ae809181222782028c1c317f61efc0fb804f13aa10746218050818f020c4e7853113aa00044f080c7105a1cac01b86c10c7d031e4ea800113c2192c3fa40b5829e010c141408393aa000400e40518a0a31346168c368087118414e835901de1b4a014c1e9038900764f0898301d100064e68051003a075c0ea82a313be052c0a28051003a273c5f985310a5e07544ef89cd080600044ec802909220eec2e38500807f376c6b1830f136900a62018051139e0074297853117e605140008d4f038630b40c781d118de2fec3df807b1a22103c281830913b2044429a81d503ae386c4ef80cb139a1a1c0398cfd10ca27042e383a106ca0dac16281310aee147c180847308be020c37a85e302ca0df40bd81790ce602bc44b80c705821cd409284a70c520bf4014813b007e010c09180fb072d020e4ec82c5139a33f46ed840f1a9e0e246f88bf31a2230b40e88c6f16b62f7c2778d051a3226446ab8d710b3e143c11b85170106353c6ab8ddb071237c45f9852f18de2d6c3fb801b1b1a057c5b58763017e37fc48680b48107392444b8083094e243407f80bf16d501ce08089de8003070c616818f03a231bc5fd87bf00f6044429a8d1103aa075c4ef89cd081e140c00089df139a097443e849107760d0a000ccfd10ca0d746888cfd019602642778d051a32103c4c882690f361ce44b683891be2386c4ef8ddb02da01cc1c2850b0b8e0d9428f856d0ce600042ed81210d3a20040108d63000e35bc6c68e49053105b639c896d0712386c2bd834d0236219c4348e490d3a36340b6409992da1bd42f183e1015e02620a2c9df0296007402881d503ae0bb200ec9df139a0f7c4ef814b139e00744ea841d03862fcc5fd87bf03ee01440058c4309ea043c53185310a5e27340a2818302a205c20c1c9d9058a27341b580cb13aa1c1c4c489a90ad206fc15d839f0e9e06e42bd83630e6a06b4274880b0152200409085f50e46199433382fb08b612143db8198828b06e429789d50d2e06846c68e1b1ac6060c0dc852f0af60e246f885311a2236344ea8e1b13be06740038013067e05120cece490bfa33f4117886502d9060e4ec8d4f061e060c72485fd0b1506662888a00830712544ae8867130623a42c285c282db376c41684ef043905164d68120803b277c0a589cf13aa00742b48a630e0e277c02880cb069e06e416581ba803b277c0a584c91ac6277c1d789d5083a070c4e78bf317f61efc0fb80510d2e002c62184f5021e0684531852f1a22363470d834f028a065415782ad0db2079467e8d0504aa103c17c8d19132209a46b7850f0a76057c12381b9022a15ec0dd801d035e194c0a04169865221b426f86c48283392412782f50476137209cc48101f1043e0fb86970a69042e18481a30a161ef40b4403399fa26bc15b82bf1a22080423c803281a70c3c70d8e49033102f61258576816b384c0fc8966810b0ebc182405180a2277a033c89d10090146028852f139d014604280d300a2273420183df00ce273406983df016a052c0698085139e0b144e681510e7225b42988565033a1f2409b80bd0776017428040bd80ba147a033cd63139e14c45f989cf017a0b444e6806707760ef402e850080cf20b44e6836502960b4426681670946001c1788067021e069205ecd4d0386002c5fd868710c207dc27989cd0b6231bc0a582d11b1a1ce44b6882d17be0a844b88651132a068405e84df07760ef40068039068639241c28e1b0b1502f6168873912da059c2e88007007a219c009871f0216046c2aa84cf1106123c090884b017a10b42ed86f30ced046e01c857b04ce17940f087b7089502d64e781510e9e1ce44b685310aca06742c187c90bb605fc1a686d71206050412f857b0aaa157c1d687750efe238c48885b707aa1ac409c4085810a14bc4e74085939e) (ReplayFast.packedGroup 6 0xf52037c06f13c217f44e6406f800627844e689df00de276c41685e3120a276415e809706d601ac1a480a3013e0d441cc85d109a219cc1be82c101fe0bf2042c407019e1b6a037c9d5083a310c67e8e4913c2273463789df1ac601bc4ec8d4f061e36341ef8b6b00a6002c27a82b51c36162c4ca804f185a063a037c82d0007277c4f0800308de02144f0800313be052c03782d1012e1cb4176406f99fa277c4f08003075e2f7c3ac800b18de2754621841d09ea0ad40378d11081e140c6ed8d8d0ce230b4277818f1a0a013c323899510ca1e6c05480bf046e057c05d8ddb1b1a33f44f089df00060ebc33884ef1a0a01bc3238d1118de2f7c3ac8c2d031e013c4ca88650152057c3b18d63081e002c62189d5083a13d415a85030f3602fc11b89cf029604ac72489cd1c36137417a8825121a0afc5b580ab1aee35e419e884108522d6c05a40ab9b0235ac6ab8d4d16d6278461682d106d602aa05dce1b028102ae4ed8c43022a006c5ad80b480df277c4f083df139900ee201827a80531de43bf847a8007000c4e685fd13c1000e4f089df000627641878d4f17be1d640058e49139a31bc6b18cfd005230b40c784f3056a363404b8b6b069205d4051809f02220e644ca830c805300a400189d91a9e2f7c3ac800b18de275420e8d8d16d605d40fb80d28053277c4e689e10006276415e86b68007278400185fd1399000e4ed896d0712376c4e78df117be1d6400589df029639244f089cd18de33f439c8d8d07be0b44688840f0246133404b802100761dbc2038e1b06020e041bc8b6b02ea07dc08684f309be0eec15a80390aa62384281836f1a9a07f4087800300de19345ad8bf30051000e6b1826f1aee000c18381f48077025c4f084cd07be0b446c689db0e7225b4093809713c20f7c2078d1105a236344ed873919fa25b41c48ddb17be1d640058e491ac6171c156854500ba059c2e680770d4a353426f843f098a30b401c8e1b031e00ec1b8870f06b609ac0e486690f5630dc3da891480771c8c4ed873912da00e40c6803b04ce1bbc05d80ab05e6103421a403b93b61ce420c826b05a2103425f82f3018a00ea093c407081a09ac09384df077600e42a988e104ce0ddc2aa811f0319049e5ef8b6b02ea276c1c48ddb1c360432091cc6f19fa2f7c3ac800b13aa107462184f5056a27344ef89e107be36344ed83891bb637c47248e1b039207dc159410f97be1d6472489e109de043c170410d881e344467e8bdf0eb2002c0fb84f3056a140c72489e1093230b42778111132a0b82080c10112262802080c9db0e7225b443681690cc20baa03ac40f0c8e358c3cd8257015235bc0af850d00e903fe181862881fb05d45ad81e881f7276c48286110c261ba2069c9db0712376c67e8df11ac6344420780d280372e0c5c0801b0b7e03f417f40a99ac602a207cc37f0552217a078c68717be141419c8c4c818f2f7c1508687063902a629d80a91add02fe6b1850d0a1235bc1878d4d034502d60bb82c88153095c17b8268800725240fd8002811309540548309011101e6480861680db1bd403680790bb902a668889fb0169027616882d508b1026620888cc81231f3c4d6408393b20dac048406b87ee027c35740658042052c4ef403f93c2219c0c5402180a227344e7800113c225743258e4716b6070c34380210552277c15384750e16386c14b886d19fa363435982d503820b3c15c8b6b030222544ec8d4d101a31bc3e587f517be1b8c478809d04f23114326817704fe02cc11781a31a0a0c2418989af17e6079a010c68700a227344e7800113c225743258e4716b6070c688852f0a62298c5f98bfb0f7e3634010803310ce277c70d806b13b20c3c0ae8b6b18de00fc49780651bb627346a78e1b10ce0e246f88d8d16b601140a789130406103c0ee850300360c2432481c317f61efc0fb83eb050219444ca8d4f0d0e2f7c07889fb016a053461680831321019604c80ed17bd00fe4e6805113be00044e7852f0a62298c010803300d627640ae8c6f16d60c3c6a78e1b1b1a2d6c0e18bf317f61efc688868713c2192c7238065003a358c13b8279132a162c01f829d01660ee415083eb17be2e0c2c985ae8133353c0e1800b03ee13cc67e82b51a22103c28183091bb6278443383891be2257472382a112e219444ca858b10ca358c4e0828f029a176c0bf8991100a346446c8d050c9a03c2041c0bf12a901ae4e689cf13c2002443381c300162fcc5fd87bf03ee13cc343895d0c9620b439587cb0e722f7c2ed82a112e2194401c84ad0d42094c1c2812511aa235c48185b700d600dc37983d5027a2062035c40f1bb61a1c6b18e1b13be0e246f88d8d1a22391c00e80e902b622840d085030106162c1708d4d02ba01aa041c9df029e1e0c3bb829a806700044f0802105aa36340e1840300a227344e78bf317f61efc298852f1a221a1c4ae864b1c8e219c00489df1c36010c237827b102e2dac67e81b7024e069411c8c6f081e06cc47d803313c2219c4ae864b0e56176c2c788ab114a15ec23e80e90d8202ba019c9d906d6159c019899901222f7c0418821051e1f543e985db100a235446b88ab0af6196c2db86dd01c500ce5ad81c300162fcc5fd87bf03ee13cc67e82b5081e140c6a7830913c2219c343895d1c8e273400e80e9188a09dc4528995100a)))) (q (q (ReplayFast.packedGroup 6 0x11c5f989c4808f37c46ed8d8d13b20c3c6a782b90d6e34442078503061214243de851719fa25c4328899500a235bc6c2815f0ec637fc70983ed06361cc44ac83dd1c1e37ec6f282f50d1a191c6828c2d0649003e007800305ba011c688840f18de33f45ef875900162dac0ba81f709e60ad428180030936276c39c8ddb0712219c4ae800f1c3626644cd8d8d13be052c34389cf1be200444e68bf3006e271411586f30d761b044b880210ca201e44ca834d100a11ec19386cd185a03d419282e11c8e1334003800d126210ac05885770676064c0b585c70796109a023c00313b6219c39c895d0072386c6c68bdf0eb2277c0a5868719fa273c32589cd18de11d435b8061054e05a415c81571c8e19346a68b6b188a2d6c0ba817704f209fc059822f1a0a068c1848313042a2fcc0f3400f9b1a2f7c3ac800b19fa37c40018c6f1ac6065c0fb84f3056a276c1c4804713b2353c1878ddb00aa34442078503061214243de8517001e00f406e801d04ee26540288d6f1b0a057c3b18dff1c26386c03f400f9be2276c1c48ddb1b1a011c4ec830f1ac6353c6378cfd17be1d64005819703ee13cc15a8055081e344428183090a121ef428b8b6b0d0e003c13b899500a235bc6c2815f0ec637fc709806f01663414323868d05ea37946fd8e0f07ca0c6c0f889591c360f72037cbf31389003e001864b139e15ac00489df057227341b5886712ba052c0088983003a1c1c1bd80210dee01e4402833b09c21a0c21c840d018601ac15683bd001d01564ef804713b20ae435b89cc808f276c1c48c6f19fa2f7c3ac800b0006065c0fb84f3056a36343438df1018209dc4ca822f1bb6015403780dd1c362fcc023406f800601544ed873910ce1c7c6ed8c6f19fa2f7c3ac800b0c96273c0cb81f709e60ad40608277132a08bc4ae80b712f625cc1c48d8d13be052c3438df10ad60f540b1828b13da214470d806d1c8e0b840598bf3054101b639c800310ce27344ef800d004203dc13587b708f5015604e89cd0d6e277a023c2a106a50046008800313b6178c4ae89d5139e241402a899b1332168403685870dd2011a036c9d50dea24142f1895d0e0e0a9407d856301c625740dc88670dc211da02ac5e312ba1b94231858701f5014667e8d11081e0b92021c2a903821ada009c2b9076a0dfc15380ef0dd500464ef814b00262734021800313aa10746218bdf0eb2002c27a864b139a31bc4ef8d6319fa0ad400889d91a9e0c3c4ed8ddb139e1c1c0dc86a9072236340ab8b6b0d6e05d468881f70a06013c18489950a1221943de89c11ade36140af876300a236346ed801113b20c3c6b18d4f18de275420e8c4317be1d6400584f519fa0ad4001864b139e1c1c35481b90722277c4ed89cd02ae1adc6888503061214243de838916d605d40fb804f132a21944e08d6f1b0a057c3b1851906d6219c0a580130256006c70d8c2d186e272c68286470d1a0bd46f28e011c260fb418d873112b20f7470785370482149c48682bf16b602d2028ce471c36137417a868d0c8e34144e58c2d186d004600189d51306277c32589cd12be276c43380c10e72266c4cc80390e3e00544e781570c0a024435b82670936004200ac6bb006d004e4ea80030c9627344ef8983139e1c1c0dc80150dea011c0098359053a029c44886e50296184c4cd89990a92276c4ae8157080e10341c6805108c21da405e80e50ce9004e4e689df000627544e7801500aa276415c830f1ac6353c35b8d110372192c38386a9072231bc67e841d18862dac029800b09ea0ad428183090a12004c7238d8d1c3601b40298c2d031d01b6027899510ca27046b78d8502be091c28d82f50d1a191c68289cb00a62fcc5fd82cd185a30da009c9df000627544e780150dea06e432587071306273401e86e50866266c4cc8929127a24fc03080130b46158c06880e3096a19944ed86e11009015602380910b420ac200ac0030c9627544e787070d5206e44c189cd13be052c00a89db10ce015400a85fd1399015600e811906b2266c4cc814f05aa0a740538913080e10340288421071a0cfc185401593b60e246f88d8d002a27641878d631a9e273c0dc80030c96275438386a9072227344ef82b90d6e344467e8c6f17be1d645b5817503ee013c4ca8865138235bc6c2815f1bb61d8c6ff8e13083a310c00584f5056a140c1848509048e145c70d83ed06361cc44ac83dd1c1e37ec6f282f50d1a191c68289cb185a30da00ac9df0006192c4ea89cf0e0e1aa44c189cd0122276c43380c10e72055c4cd89990e3e1adc24d83630023004431f81210e1a2004298852b04d60a944d488510de612a44f640118d8200da001c00300de01b44ec89db0bc6277c4f082bd0252152c02a8263099227341a485cd13b604bc0088015022a0f1a036c0031059015602a806f06c2278202ac9e105a233f44ea863d083a310c4ef89e100de000c37a89cd18de358c094854b185a13c427a82b500aa27646a7830f13b6376c2f186cf015e0e446c683df1a222dac28180530612063c284804f0f7a265443289c11ade36140af8e1b0282191c68289cb186e0b345f98bfa80ab27544f0806f13be0ebc094854b0c7a000c37a880d00da108c4ed85e30e7205141e6868f00aa1a6c4e780970ede0d2a04bc739120a099c3f68265024a03ac476826b0212) (q (ReplayFast.packedGroup 6 0x1e3c320891709c2022c04684b10a25003e00d876f09da0c0431785531c360e046a6836f021e2fcc00780f1009a25242c5401b93b609ac222801b0032076c4b6875d13b1006e4ed82670032120416c84d901a900664ed857b022e099a00ac9db0af6179440285c3150a061421282288027000c4ef89cd002a20b44ec801313b60f8c1b5890512ba23c4052816104420064064817b0b0a02c41fb89cf03721b6a00cc00313be273400a882d02ba2762009c00313be273400a882d13b2276c0328905014a278416881cb13aa17442f186f502c21bc44e783f70ede19a4009810302a500564ed801510ce25744ef800302c200644e680a50afa05740e781cd13b2151439c849b05260dc400d87b70eda1f8c14383410f9e23d200dc9db12ba219c4ec873900720a4c00d82d5059e1c040a1401b85260dc44ed895d10ce276439c803913be000c0b08355010a10342aa83bf00ca047a00cc9cf002a192c00189df13b605844ea815700322734052801b0ede1edc3b5876d0c5e276404881de803702944ea87070372192c00d866907ee276406086c7006d006e4ea89830a9e14443fb40198d6e273200ac00304b6277c00189e1002234445ef875900160b440e58c4313aa107427a8e491b1a276c1c486871bb6058467e840f002a124c70d8df116d605d40fb804f09f6140c5f989c512e2313428282e1018e26c200ac9df0006278400882d1039627544e787070ba205844ed80210026054c24c84d9097a131c2d9836304d6273411080a5012a086c25f822d00920b1a009c01113aa1c1c0dc82d10ba2083c0ec81db0a8a0d5406782c30cd21b6c3cf854f0af617841d288b11009004631a8442801f1854112400393b6004c48285e30006219c4ae89df001e11bc00889cd0296273c00a899b133220b40aa880513b20b0439788ab07c60ae41b582fd066e0cac2b3832f100204740d282390462090c2018617072e12fc077842a802b052c3258015007a065411a81730239005643380e9114a187a009c00313b625744ef89cd002a276415c836b139e004c35b8019014e29b403284bf0ffe09ac0da80e704cd006600a89d90572004c4e689df0006003c1b5814b13b6219c4ae801109aa192c00c83b307621004077806b0a0212fc3ff8669087e151403b83210ace0ccc46f806109c2077440280e10d76209a00cc003002636346ed801513b20c3c6b18d4f13be003c237814f0572273435b840f1a2231bc67e8bdf0eb2002c1b58b6b02ea07dc27982b50a060c2428487bd1c3626644cd89cf02961a1c4ed8867089a0d2c36686c5003630b461b8111132a01446b78d8502be1d8c00c89cd13be0044007876f0296000c4ed886712ba00842e3805d025a258427088a9113e00c447186f30f6201ba00cce4709ba0bd434686471a0a0c945ad81768027273400a89d906d60ae44ef814b13b6003c00180130066011400c80a7007a00ea00cc0030c96273c2b589df139a003c0a5801513b2004c004801116d611bc0a78cfd1c362f7c3ac819703ee0dac15c830f1a9e376c34389db10ce25740978c6f1ac611341a586cd08be11543b788f10d8a006c6c68c2d022226540288d6f1b0a057c3b180471152227c46b88e305161bdc00c404793b20c3c6a78c6f17be1d64005819703ee13cc15a8d11081e140c18485091bb636343de80fd100a11ec27082c11b1a27641b582b917be31bc5f985150ae6271417e81ff00be34142a28647025a1a347238112808b0ebc077803b81d212fc46188bd051100ce4ef814b0066003a00cc2b913be052c00189db12ba0044007812f09aa11bc32583750076081408e801904e6026403e80710aa209d4319840d0cd21b6c21b80ad01b500560018015006e277c4e68003001e276c4e7846f13321ce40a5886712ba1bcc3608065008a0ecc021849b006212b423d834d0a461b343b7854501ea264a022c14b08de10ac02b86cd08f600c6454889f12020a2200ac9df139a276c39c814b0006219c4ae8011001e1354237864b016e229446188bd095a11ec2ed86cd139e10ac06c83b30762100401a80f9026614c40c4840d0511003e00189cd13be003c00a836d053a276c01889d9052a0ae41af840d00ca276c43381550efa1dcc1354031905a00564e6800f008a37c46378d6317be1a1c3ac89db071200544ec8d4f061e0a546c68e1b0bfa391c5b58ddb02ea07dc0188bdf17e62712018c9710ca226540448c2d064900564ef800f139a00540538358802b003c4ef89cd00060a744ed8047052e0d6423280a300ca00542068407038200c437c8036802b26644cd873910ce257402a80150c2d01562f3847b0eee09aa023c00f13be273400189cf13b6219c39c871f12ba36346ed838917be1d640a58687008a37c43258c6f032e15ac06080b703ee31143a1897312f626541ea8b6b02c627b44d5804713be2734007829d013a1aca023cd11081e0a2c428850300da391c70d8bf3138a02cc4fd80751a0e2d6c0f3400f80aa27644ed82b90006219c00789cd01060cb44e7833300c210a45b5805300160cc40de83891c3633f463789df1ac62fcc5fd82cd03c613cc15a804716b60faa037c95d0c9617e4070826d112626643bc816280c31d143d581ac80ab20b4007ccfd139a31bc4ef8d6317be1a1c3ac800b1c36276c1c4800f16d605d40fb84f3056a) (ReplayFast.packedGroup 6 0x217401683bb0d22067c083400582be1c64275899f0a2e0012000c00113b500160048e130e620fb40024029801a1cc200dcde50035008e688840f0a05008611d8518803b1d8c28c401b8ec6380200ccd6f0a19005e6b78d868017002c27a4013801613ca008ce4709c5003e72384e6801b391c27240099c92138a002ce4909c9000e38989de8003277c001800500120f7c000400993c2192c3e54001800a000400189e10c961f2a000c003139e2154002800100220eec1de83af0b9a37c403285b118de003426f896d0e7200e43a789cf10aa1dbc004879f04d624443d887ad04ce097c2aa855f031a10d44258271005100364078d4d001a3924616800e800b000c00282a7002600041dd83bd13b20b141a28004802700fc16a86b2800b01945b5805300161a1c00189cf17e62fec43081f709e6103c00b8ddb0e9e34441c489d906d6353c0008013000a386c4898bdf076e271467e89710ca213ec28183090032005c00089d907760ef416285008033391c01f82d51b1a1bc41ab802318de03bc0cd89951be202cc0288d050c8e053200bc00313b2000400880650013273c42a876f088a1d3c26f801304d6041448887ad0f5600243b7826b0f5a273c22282ad055e0dac26f83bd0b8e0e642e6815900fa10d400b801b139d005e00b80190b7206c2004c9e10c9625744c081dd08ae157c08f8999086a09b413884f70b6d00164e785a1120a178c3a784df002600144ec83bb077a0b14280400593c20a3c30f889d07e500064e780110012015c39c80030aca25b40a588550e9e00043e3898110ce105408d84450f6e1f8a000c0030e9e052c4f080050002004c06782af055a09842b7400980ae052c4e780030e9e0084001874f003a219c4c0895d0c96273c3b783190012000c4e788550ede1d3c00e895d13b2052c0088001007a171c00985c904d614442c287ab11e2024c11c81a900b9002607489990012200436e80650bb61f0c03380128013000c4e788550e9e260403289cf088a0024433895d04d604143d6826d0032169404d811f0e060fe2010c0cf00ca004a00ec05713c20044000814b139e000c3a78013019e171c306401b8b8206c2009c8550511003e3a7840f105a2f7c3ac818f039204444ca807b186e0e246ed868708363444144850317e6244c1508e1b076e0c9467e8d051b1a003a008c00313aa0044009801b0c7a273c000839f0041006e4f089850e21004e00889d50006276400982a7139e1c1c032801b0039004e4ec801113aa18f40018989003a00043aa89cf033606e406b80a70082203a008c9d50c7a000c4e7839f005627544e78707000626241b58013054e019400d803f00220b540d5835e80270dac00189d5131218f44e780d7073e0ae4032819b014e1b742c487ff00260a3a015c9d90f960004010c9cf03360544400401b86d60b14407835f014e06aa00bc96512d203ca00ac9d513120aec30181ba8023278405385870b12074c0084013939e27540cd8587014e21542b484350e0e18f4302836304fa1e9c14f85bf0e9205ac066813700be1d72008c5430231003e323810a800b075400b400393be000c009800f139e00144e680a513b6178c37a83af13c2192c4ae83b10766137c0aa89050e721cbc4ec83e307ee0dac15c8083081a238418385a10a8a130c09a80590416168c374865b13aa03b42fc82490cf219f4043816e800b277c009800f075e27844ed83b108de137c0018161139a00144ec87390022277c0018013001e00144ec83af13c2005436380368023275444a80110d8e00da00ac9df0026003c1d789db003900464f08133055e00d443686a0800b000c4ef89cd0442003c0528063139e004c1d789e10c96276c4ae83b10766137c15c83f702ba0dac470840d13aa10fc2a2870700ca06c440f86ff0a82026c10685390b7e0044002852d024a271c26b401188de0584102802a801f000c007801113b220b400a809d0d8e00da00ac9cf001e277c00889d90006273400984df0cd600344ed882d12be1ce4031801513aa15f40e68043001202940e7854505260ddc01c806502c21abc206801b0f9e008437986f70d7a01e404d834d0e1a0402010c00f002227644168037001e00444ec89df000627343358013001a257c26f89db0e72273c41686d7002a27542be81cd039e151402180a505260ddc357838100120dbc5ef875900162dac0ba81f709e633f413b84fb0d0e391c6c68d4d1ac6058c5f98e1b060227141a382268037276441684590d8e00da00ac42f0d8e00da008c9df000600440ae89cc80230ae44ef8003001e192c4ea89cf03721c1c35489cd0c021bc435b840d0ede099c135806513b5003e009800313be27841de83bb001e27540e889cd07361532007c9df0006058400989e113b600841dd83bd09be003c00882d10fa2273441689d90de20d241fb876f139e10340dc801a801f277c001800f0cd62732007c9df0006004c4f080111a220ef41dd87d105a236345ef8759001610740b089db00420e246ed8e491be2137c6b18cfd081e27342d88095188613d44e78b6b037205d40fb804f09f6140c00780030b62277c00983bb139e06e438383bd0fa20b4404a82210c7a276c26f8161081a0dcc25f885710a20b0c1ca83f709da076c02d806906de10fc4ec823d12da1ce400a86d7011e1ec4481885902fa))) (q (ReplayFast.packedGroup 5 0x35ac00b815f0016113400183b30a8a007c26f83fd080200e42bf800f063d00464ed8007000a278432189d90fe900366f887cb0fea20b41c48d6305aa2f7c6c686b706221d646888b6b1886063c009840f02ea19643058995004620540288689003225346b5801702be091c0068dda801f10340dd400b93be117c22a8949078a0042003c9df02c20004005836b014a20a400381cf0a8a0a4a005cb6b00a6273c4ef800513c2000463889d51886009c20e86431306002c6c6836b014a003c6b18251061e0a4c33583f71a2233f4206840f056a140c616818f009e2654432803117e600d430588150d120844015815f048e276c6ed8389001a37c40dd86990aba1cf4364400f814a277c15c81c706d6277c05289d5139e15a400d88550e9e0ae41ab876f1a2200046388b6b17e600ec027899500a600d40408d8d000a27844c18643083a009c621816119fa08bc2078865088a00dc6a78c2d00a2182c40a868913b6376c1c4800f1be2005411c82210509006e052800503a617a44ed84df13c22614016400f805e1ef44a68025001b16ac00e8033001e0032008c719003600840088033005100ee01a81e2806f1f1c2ac864e805f0c3c017403593a2014c16f400f9c26003a019ce130ee1004670d801080330c2400c40318f361422017c2590a15008e0d08022805b2784321865e8057358c187863a804f2754321898301721aa2012c15f061e088a009c18f0025003600687308013087c440400793ae073441b40058002275c0198147044200c400384df000a1dbc4ef83bb0056276c39d8027029225b439c819f032221b40c34005800e00044eb814713be0eec1de802b0426009c012849500120012015c3bb077a00d2003c0310002275c0198221028e00dc003876f0f6e17cc052866d13b6064c1498a8f12da1ce442687870ce600bc49140078002275c11080df13aa00c401680070c8600ac025402d93be0f7c0008033006e0016207800118e200b40198bdf16d605d44eb822101be02040fb804f132a33f41178d1110ca1e6c70d89df13aa051c34389cf1b1a0294336899d040e17ac3f58293101e0bbc616823d019613bc1a783010afe0dbc6a68669129234146f889db07920144002403793be275c0a38036806b00d44eb40058a16001201bc0090d5608640c98386800b34644c88d57044600144ea841d188614a43af82db057d00c600089d7028e267400089d713b2277c0ec81db006100d61cd81ea806720b4019800113ae277c0b0899c8067276400089df13ae07640ed8030804b02841558024806302943ae402d80a62daa015c2390cd900264eb81db03b2277c0b0807304ba) (q (ReplayFast.packedGroup 2 0x144f08643083a001c6a689d9000231c467e800d1b1a277c237800713b2276c39c8cfd000205840528009185a00144f08643083a257c6a68c711bb600443e382d5105a358c35b809517be3444188875b09a61d6420789cf16d6310c11c823d031e004c0ba86590c162654011881500a21a2400c894d0f7a) (ReplayFast.packedGroup 1 0x4e989d1139a000c00089d6800727444ef800313aa0004188400393be19ac4ef89db185a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800400a000000040001000000004000010088000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800400a000000040001000000004000010088000000010200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800400a000000040001000000004000010088000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 91, 100, 122, 156, 174, 205, 207, 218, 231, 234] 0x4800400a000000040001000000004000010088000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

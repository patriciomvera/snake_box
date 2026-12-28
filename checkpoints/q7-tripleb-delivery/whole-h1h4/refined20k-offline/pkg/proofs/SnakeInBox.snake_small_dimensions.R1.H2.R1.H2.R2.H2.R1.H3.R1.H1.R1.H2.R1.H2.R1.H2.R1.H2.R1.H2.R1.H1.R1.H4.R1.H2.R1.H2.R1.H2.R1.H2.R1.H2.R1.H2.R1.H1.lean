import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224447889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e891) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1021f42e83d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1be17c2d81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2984b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xe61ac31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b859) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x109145) (leaf 0x12222408809)) (.fork (leaf 0x1171a5) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x15629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x10f1bd)) (.fork (leaf 0x1021842f821) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b627c4e89b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d432855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1a224446889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10d1ef)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x102145) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c64859)) (.fork (leaf 0x13623c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b616c2581b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10316d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220430841) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x10815f) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc32835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1b61742d81b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f478881)) (.fork (leaf 0x1c22844e899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1101a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d855) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15224444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59833) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11518f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xe61ac33863) (leaf 0x122894))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xd219c31827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b859)) (.fork (leaf 0x13623445883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1b616c2984b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x116a2b)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x85)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2844e895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10e1b9)) (.fork (leaf 0xba16c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f821) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c631461883)) (.fork (leaf 0xea19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4b81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2444688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6a054)) (.fork (leaf 0x1c62ac51883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18628c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10d18f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d454839)) (.fork (leaf 0x102159) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1181ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa3144a855)) (.fork (leaf 0x106a0b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba1542681d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x105145) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b452825) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4d88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b859)) (.fork (leaf 0x19623c45883) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c16d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x10c15f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xbe16c2981b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec5589b)) (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x15226444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc59893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235462855)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23746689d)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224447889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x118a2f)) (.fork (leaf 0x1c61ac32863) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xee1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646b899)) (.fork (leaf 0x11e23445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xb614c2581b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1942682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe17c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x107147) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1b61742d853) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de37c678cb)) (.fork (leaf 0xe21b43582d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x1322240c809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5d03a)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19422825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x13a2544681d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18624c41803) (leaf 0x133836))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10e1e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10e1dd)) (.fork (leaf 0x16228448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045e8b9)) (.fork (leaf 0x1c61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1161ef)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35462855)) (.fork (leaf 0x1ee1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da39452865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x103145) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x15623c45883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x107151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a25449815) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10616d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x4e01c)) (.fork (leaf 0x15629451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1422744681d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10aa13) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba35469855)) (.fork (leaf 0xea1cc2a835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2444788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe16c2984b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a626c49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b435865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e478881)) (.fork (leaf 0x1422744c821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2844f81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc21742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d2394718c5)) (.fork (leaf 0x10f195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae31c61847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x11718f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21e42c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8b1)) (.fork (leaf 0xd619c31843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3544a855)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0xee1bc34867) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19623445883) (leaf 0x134838))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b616c2981b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10216d) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7)) (.fork (leaf 0x1101a1) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744a81d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0x10115f) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b61742d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19631c61883)) (.fork (leaf 0xca18c22825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x10d1a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1181e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x6b056)) (.fork (leaf 0x1c62cc51883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10a139) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x121892))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1942a835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10f1ab) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11018f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0x104159) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e43b869) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x107145) (leaf 0x18620c21803)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2844f89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1962ac45883) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc35867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18622c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f859) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0xf21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c634c61883)) (.fork (leaf 0xda1a432825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021f43683d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x101153) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239471865)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19226444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc59833) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619431843) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d81b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x108175) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac2582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa667e181271f8909ae1358b2c81ab035406b8780852b1f0c3e0811284c3258c130428990922fbc427427f926229e447c427d966e25741028aeb040e1fa406c811684d71bc45ec86f284d302f408b42678f7a1eec089425784ae2caa132cb33049a087a112c9f50449098e05f878284c32584089425b966621b412082c684b324bc4988b4684af1afc5ec86bc847702ec08b422d95c62b9c5a3422989762e9425e42259402281c59a83cf0859088e59b89b1180226aa0e6c1cd1669087e1628b328437259c0894217824e165a10ac653166d083e46a88a511ed082e08b81f5116e24a2025c4b7097e012c26c811484132cc40c685370289075e1c481d6840f26a407989ae840b2bac3f14201823a1ebc39f873883ff063426441fb841e2cc20fccaf9159e2a0c58641f79656025416c810283eb24cc496811683e7178449988fa83db2cdc4d78aef08ee157a0f4c6c31655077e4dc81de83cf111421681e587b20f6c08841cd839a265c0efc9bd022d07763638b2a83af0e0c08841d3929a254408941cd966a264c07b899683870f441e68110836f022c07f4159870a05620d9cfe51fe9053e0a78e2a835f053c71441a5829e389a0d1c14f1c4906860a78e22825704ac6a0419f825634fa0cec12b1a79066e0958d3a833304ac69c4139827234ca0cbc1391a61065609c8d2e832704e46964191827234aa09dc13b1a29063e09d8d12830304ec688417f8276343a0bec13b1a1905ee0058d0482f3050c6564177828632aa0bac143195105ce0a18ca682df0214645413d827a31ea0b4c13d18f104fe09f8c6c828f04fc635413398ba051c0998c4e82cf051c625416196521d520aecb2706bd056e1be850a82b310fc21641578e1e1c445a3414f9c3e0004710414584162cc20a0cc83190a026631a8099166904ee684811d1a1504e66938d29026b063c59841319a2e2e0c68c412f9a863514096c1c3166104ae69a81211a6d021e67a8cf3198e2dec664400b801633bc66e400b829e021c0a18caf026e32840a08c91027a3204097812d026204d409c812b00163fcc7f88c108017002c60f412b825630b209cc139186d04d609a8c44826304c462a412d825a3192097c13b18e5021e0a18137010a04f409f8cc3198a32cc6568c9d193e32546468c7b18da0514099812f189a313c6248c3d010e30ea0a2cc5d18b205120a7c143026e021466c8cdb198e33240a48cbf195a327c6458c8316ca32120a4ccc9198e32c45b98cb2828f051c61c81191875051e0978c3c828b1b7459641439946047c6524137810a050464740858286051409b8133025e317c6308c59189a313c6248c3d010a30ea0a2c13f18dd050e09e8c7c8283050409f813b18e1050609e8c7e827f319c0018c68827b31d408d8c76827704b409b8c62825b04c40968c52826304d40988c42826b04e409a8c34827304e409d8ff11fde303a09dc00b183904e60958c2a826f04b40998c50825b04c40968c40826304d40988c32826b04d409b8fef1fda303209bc00b183504d60958c28826704b40978c3e825b04c40968c30826304c40998fed1fd6302a099c00b183104c60958c26825f04b4617812f02623fa47f38c068263002c60a412f8256308a096c12d025e3fac7f48c08825f002c60b412d984a04ae5938c2080172c8c609400980122f0c005412980122f04005412780122efc005412580122ef4005412380122ecc005400780122e840054005800a2d5c0034121800a2d54003411f800a2d4c0034003800a2d44003400180022d3c001411d80022d34001411b80022d2c001411980022d24001411796522c945a14115964e2c8c5a04113964a2ca459f411196462c9c59e410f80162c74004410d9616002a085ca930015041e548800a81f7289c00540f9919a001a07bc8c9000d03d6463800681e7230c00340f19182001a077c8bf000d03b644e800281d7226400140e9912a000a072c76b000d037e3b4800681bb1d9400340db8ec6001a06cc75f000d035e3ae800681ab1d6c00340c78e6a000a062c7330005030e398800281831cbc00140bf8e52000a05ec667000d02ee33280068173198c00340b78cc2001a05ac65d000d02ce32d80068163195c00340af8c1e001a056c60d000d02ae30580068153182400340a78c0e001a050c605000d027e3018006813b1804003409b8bfe001a047c5fd000d021e2e28002810b170c0014083800e1704002407f800e16fc002407d800e16f4002407b800e16ec0024079800e16e40024077800e16dc0024075800616d40004073800616c40004071800616bc000406f800616b4000406d800616ac000406b8b220022034c46f0011019e1ba800480cb0dbc002406386da0012030c3670009017e1b2800480bb0cac000405b8652000202cc3270001015e191800080a70c6c004405186320022027c1a3000901360d0800480970674002404983360012023c0bb0009011605c8004807f02dc002403d816a001201ac0b3000900ce0568004806302a4002402f80fe0002015c077000100a60348004804f019c002402580c60012011c05f000900860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x59e0b3819d027e347c0ca4167825e352a0a3c1470336064c0bf8d1c828f04bc6a4414182e60dbc0a08169028e059c1bd445d9f2a14e47cb445b943e2cda0afc11d037a061c0af408182360224040434f869e274c218435582360d5222cc12313a228aa22bc11d037606240af4335965619d419a445382360aca21dcad3145a2ae20bbc1771675002629d800908b2169a21acb2b0d822f3c0ee42cb96660b1c5c982ca84c7098c5974207840e2cda144c289166510ce3c58b2e87df0fbc59a442b80022282093c12715ed109e09485a28207040c59544238d7e2caa210c6bd1655107e3608b2a883b212c599441b908e2cca20cc9ab166d105e4d98b368827265459a4161826a0582051c215164e028a196c001065910464cb8b34881f000c3084405824628aa1fec11d02bd0fb61f68b3487e30fc459a43f387e62cd21fbc3f716690fd61fa8b348233046c04040fd81fa2caa07fc0ff165504060808b2a820b0414595402d823200b2108c21116610496092854c841b083459841ef83de2cba0f8c1f1165d0fae2848b3a87d3140c59d43e78a0a2cea1f1c11d0e710f862858b3a87bf1e1c59743dd8f022cba1ebc789165d0f563c18b2e879704a458643c9935e2cda1e3c9a9166d0f164268b32859b0b3459943c38dee2cb21e0c11b0c390efe37d8b2c877b1bc459643bb8df22cb21dcc6f3165906064278b3282eb21145994043808617a4597413f830205d467e8cff010e04fc0ba8cfd19e633d43838b2c827f2cac66e8ce3199a04fc069ccb101a632ca0bac17519b90ede77183251dc90cae599885f065507ae0f58b2e876b11244f7842e85732cac2f182b887672c0c21543b1890204421d7c50916750dee1bd8c5a82eb05d467342a5854a3ee21d6c2a51f6d05060a08c8686df0dbc64b436981c208fc1b443ab84e62e1413b43a99d1e0efc748436982360f441b443a59b8e1fe46e443a39dc626fc772439f91fe23f453e85e7165e010c595439d8386110c219439b9c0a04e470143999baa371c5cf8dc8871b3a3c49a8e90871310ac5b88434870f1a1c422438390b2211a1c0c18d09a10dfe0f2855e86fb17c459643679252133c45e8b36842707d41b38116840b084c598417b959e2b245a341778a122ea4280416f867a15dc25b4149937626dc5a341438c9e081209dc53f035a143209cc881165904de12a8253022104c632786f0825706d416340e7880626fc59a408582321742005c13106fa04ac09c813d1a4a04ec0bb816f0016021409b81431a0a341c0a4817b196632c467a8cf3190632140738693165505ee6458c9f02f632cc67a8c950d962cb20bdccad193632ac6608cd519ba33aa0b7c16f197605ec0438cd082ef05ec043817719aa33b40058d0686fb04bc6a741319ac635841be8d510262354a1bec13d1a42065c0cf818f825e353209ec18f06fa05d4676813d02ee335a1becd0302ea339c66e4175827a334c6688149027f04cc65b413d826605bc65e413382ea0df41bf813d027e0dec099437f828232221bec36f19310dee5968c570be23162003ce11000e384a1bcce4b000a39321bbce5911b6396a161cb2d1e3a0b0c78f43759f160d0c7c641b99faa04a47eb41799fba00247ef417782de33040bc836f026e32720b7c177037205040b741b986de326a0a0cc8302822cac04b8c84825f350c0dc8d43025e2ccc3b98d4483732cbc6a281b916750dce59b8e3d117a38fa1b8c47500950dbe649821519290db66798cf50e3e1c6c08b436b9d123a7474f8e8f1d223a0c5d78e7a86d302340404367915623fa1b2c9ff13f22d1a1b1c7f50fe607d205ccb2d0c861bcc05c87e886c3264459a435f956e2ff455f415b967614d40ad435d8f0a2cba096c12d0ee62cca1a6cb2d0dea0d341acc701022d0d5e11a823702210106081810910be01045974355846e02021a9c51908fe12da066c4d909b60452064c0c9019a04421a8c493092204421a7c2c316590d3659686f501621bc21a5c99316690d2642f8863165611341a3c09501fd0d161388b6104e90d0e28d8b3a86832cec2848bad0a050cd631386be86631e643ca8b46865f1e5c3ce8b46843725a410d432b96661dbc3e08846854b3ecc7da82a515b22cd2194cb3310f21edc425432790be211a192c9cf1392045a191c57707dd0c865c38210863f26b459b431d83ea23e218dcd7f1b290a7e6e3829f1b910c6650e8b36862f28644f543158c861fa2189cbcb0df50c464d98bd513590c3e59d84850a6a0bda185c99b16690c2659d8485060f14dc17b43058dfe07d2180c9b317ae26c2163c2c716650bfe17f8b2a84c7030c13140dd965e035406e87ea85f70bec59d42ff8da21b7436042f192860bc217dc501176e141217bc50116750bce7cf81251f41099659982fd04c90bc63828a2a84b7217c12d42ef822e22ac4cd42e395762fbc56042dd885e2ec421542db9d663b22169cf2b02463cb2162cfbf05890b262a3836285330a647e442c585323f1a157c2af16690b0e5118b36857b19c436042bb96660b245cd821e85732cac42f866f0d8103be07780f111e9036e597878501b61e0a06ec0df01ba1e0206ac0d5165d0ace335861c855f0fcc5d283f48557045c0fa88d5114623ea153cf7109ba3dca152cfb30af23ed2151c901121e23e2150c8f717f223d214dc9cb168d)) (q (ReplayFast.packedGroup 6 0xf5a2e2c9bd0c8a0f222e1c805022d17060c7819e8b7f367c6d345bd8ad2157a2ddcdc7100a37222dcc16d097903663f480d90fc5092e18580b706950926124824b022116de11e823f022116d62f689248b67178454285528b633ae476045af9ebe0a9c27e8f691ef215922d6ce2d067e38ba2bfc57f166d114678684511e1d16ae71688b31c5d02f632383c9017a1fa2056c4d7015916a64588a5e85ab0b7c16a8b448b4f2bac327814301b21fa2109c117042622ac2d2cbc911f9168e67a8cf3029b05340a881148b430f8c089459f822e077c2cec8b71369166e0968b2e8b333b6c77845979de23c122cacb3b071e14ca2c9c1c1043d015602a81aa8b23028404783b88aff15fc2c7c1df079116360fa8117116e24aa2bfcb3717ae191c20b457d888610b22bcc8ad11f5029e1ea80a707ad15be7ab8f691ef115b60e08b3081cf039c08a456586f60dbc14c8497031e0b140cf40ad89aa2d1204fc09f015a0ee22b0c7f5022d15761818b448aaf10c45d5842c8aab369c6dd45058a0a2cea2a9c8f917e223ea2a7cb3b0a6e14ea11dcb37165a193c1e4820704760f0a2a6c7f50fd1152e3fa86470fd1105e59b81df022e22dc20b43c18c4a0f02177c0d1088610c2054c8f7015223fa0e6cb35039a077c31882ee86832cec28c83408a932cb437f8645078504ee28c813a8a6714cc59d45478bc629f447b45438c960f022a0cb2b1402178c595863310d2108a29dcb3b03820bda299c1c10a7e0bda142c283050a0512296c0cb019e0442295c8590a362142128c0ab07b9093e128824f08e10c1e0d683068a5305540a98b448a4f05d45f2841c8a4b091c12284708a470bf4167451d86122cc228dc7710ede044a1a3c5db010900de01b83468a23058c285c18907f914260e081ad165e216409681808a0f145c2824327838206b4597812d064d026604c8b2a864304e417e841c83f72cc419081fa8a0b0fa45ca83e0876311fc1d8434796560b941a342f985f20c345a2450390ea215414441ab806e033c0d5802c896321d4429841c830f061c1fe448d891e12340884495812a0fba248c5670abd120e044835488e71a041e0445188a2280c59a4471872a0e5c088446f945a28bc089442b945a07e645c842a82b7145c59d847502b504a64f9812910d607e20d1cf3f1e26068a236cee91df911ae75e8ed888cb3af476944639d2a3aaa230ce6b1cfd0dde7358e84834306841bb445f9b9a378a0ccc1991b6d0e6e6d18db686f3368c6de419183223652097c12f1ae10dce6ab8d70832704bc6b541699aae35aa003c007092a3baa003c00709223b52003c00709063afa003c00708e63ab2003c00707363a5a003c00706f23a02003c37302d2064c0038e3486e70dcc736416988be05a42388dfa88bf10342378de4881b0e0c2368dce870706642318db8833306642308da48333064422f8d96832305f40cc8d8082fb04bc0c88d6c825f05f40978d5885e3070459981ad038e0e0c597412393fa048c178437588b61192159c9630c4a046c3d8864b05650bce5828a0a814b11ac05241b98b321032099c1330961051e0998ce3028e0dd467d417d826605f40dc8ce4854b0bcc152449985e612621bdc37b093114067b68f7e89ff3dbc7be44fd9eda3df227dcf471eb913e67a38f5a89ef3c240d744f59dc23bda279cedf1ded13c67708ef489df3b7c77a44eb9d663b2a274ceb51d91139e7458ea089cb3a3475044e39d1a3a8a270c19d1ced053e6f7814e89bf37c40a744c59b8a3762261cdc31bb113066e28dda897336746d7400b8016363225ac00b1b1512c6671817c826712c40998cb8896332d466741799f9a05e20cfcfcb02f1065e7e68fd0831f3f2c7e8413d827a35d20b3c13d1ae5002e09e800b1aed04fe0b38d5a827b12c40c7819f032e04fc09e8d228963059c6af44a782ce35720bccfcf02f10a667e08298854b3ec415244999f5e0a921d6cfad0759125e7d583ac85e73e24179437b9f0e0bca1b7cf8506f50b4e7c1836e835f3c6c0d741a59e320692161cf1705a60b0c79242d385a63cca24aced109233aec241cea908e73a4c1cdce7d06f30dcc734419d9c7606720cdce390335065671b819486ef38cc0c94373800e0ddc1bc8e3106e639021bcc3791c9d0dde1bb8e5c829f38040a7417f9bfe05fa0b9cdfd02e506866fc8168800f11c40d080071bee0e6c7034007800e3852238cde108df372c236cdb508c73684230cd9308bf35f40cccd69032304bc6aa417d99f2051a097c375025e06640c88d1b19ee05f2097c12f1a8d0dd667081b9996a332a0a0cc49028106ce623814082f306cc0bc81b91fb505e60bc8fe2836706cc1ba81b91fb10dd60bc8fe085e70bcc7ce83751f250bce1798fa686f70dec7cd83751f210dee1798fa486df0dbc7cc83751f1d0dbe1798fa2835f06bc1618f28835f0b4c79b41a5834a0b0c79341a585a63cd20d1c1a305863c8a0d1c2d31e6106760ce81a306e639220d1c3791cad06761bb8e648337066c0ce83731c8d06761bc8e5483370ddc7314195832a066c1b98e4483370de4729419586ee39820c9c193032a0dcc721419586f239420c9c3771cbd053e0a781930736383a0c9c0071c3905fe0d7817f073638320bfc0071c3505ce0d281730736382a0b9c0071c3105a60d18169073638220b4c0071c2d) (ReplayFast.packedGroup 6 0x1b964f288db08591b8e0e082ce8dbf3b147bc8edb1ed23bc4356866c8dbb35940b446db90f219bc1e146d78cde214236aceed1dde0e8c767846481932ccc16c80c9058d0a6e4e1829a8da3116c21746cd917a2cda363c09504dd1b164b28b368d872ccc16c80d1058d1b0624384890d151afe5968a1d04d509d613a8b6704ed1af66e382ad1b91131643c8174898313142608dc71b9236fc5cf8db2883f27bc4aa89ea816b107c05a84228d772ae45f68ac08caf2c0c16344fb81a2194420d44f982ca115a228c45109f506be0d784fa832b06bc27c417382e606520b3c1671b0d04f609e8d8889f7195c27d419d8cae3d620cdc19b0b56067473c46a5833639d232cc19b1ce50b0e1618658834b3c1c0d2468b81c21a92339c67316591a265778b3685db1a2c59642e985d22cbc176886d165519463448b2c891b0054246452385b203440e085228bf70e2c1e685fa892b2cd42bb84948b17161c2c5451d837a1942288c12d0a390c1e1838b3a896312c4599442b92c210aa239c7ab0c5211ca0d3c1a70a21140e2818b328a0f2cec1c285068d73161c1c046b79656110c0fb467f8cfe2cca285c4890a1510462088b348a4f149c59943e38f521cfc3b783e282b7056c59d46158c2a35ea1b9c4a706e51ad656b8abc8d672bac55e46af890e122408843518f5a2ae2196c35106590c061808b368d5b3c140d2448d891a0d6a354cb37129e2bac1e446a581c60442126c24d0bd5151e45885468d47114427c46978d2e2cdc1d18b34806300c401982728d433bb434fc6591e020b0a34ecd79065e35ea118cd79046235ea34dc03d008e09ca34cc7b50f66044a072c0e5022d1a5e77184091dc9193600f801d0b462cac3118b2c8b2f3b6c2cb81a488db3a3c5d78e90834711b40d143c18f4a19341e0441388262caa34ac0cd006b09bc01a82748d2736cc1d28dbb1ba1187659785e30c391a4607084708adf195c2b7468f879e15ac2af40379656110c59580cf006d1a3659980d10c551a1604d80d904750dc62bb833b06e10e666eb83991b6636ea33fc2cd16de087a33dc3150b76045a33bcb2b13ea178c20f426981b21fa4134831e8cdb195c7ab44c98a6e1322335c53709a119a6347868d0225142e0de850a8ccf21e43f1409990b618cc2114097812e0262332c1630cc70b94137402985da09ba011c02900460842330c6871659197e1c68e988cbb110c1e9855681f323fc05480f9022d162e2c58b3712ba2af21acc6ff06b10126137804904e505be28b816e8cb7021c66e45af8ad217aa2d6c1c30af90d1e34187710bde0d1a2b2c56b07dd08665988183043208420d9c1b30b5d13de0d9856488a3114427b41a38b5a11440d142d383660b4a161c4510585129e22e84a6834316ac0d041958b5606520cdc5ab033513862d584e082cf11740b3413f88ba04fa097c14108ba04ba09ec45d0279066622e814103310e0e22e81410705064e0a0845d032510360a0845d081a378a0bec45d028205f2043c45d0282021a25cc00b09710dee0d9837a854b06cc1524499836612621b7c1b306dd13ee2d684fa89f316b427c41a588a206920d7c4511e1606ba32cc5ad1e85195e2d68f448cab19d433c8112867f22cc19f8b348317062c1fe41eb83d600a40f841bf837606fc0884653966a044c32988a5069507260e481cb0221104e0828b59020510462098bf10821194e4ab89590225194629b81890289190603181148c7f2cbc2198be106b918f659d853f038a0bda31dcb2b088a00e407f46399b8e0ac46e44637966a02542bb83ec8c6b1edc5758ab68c5f191c18f462b96660b641654625966a110c157462399ea1c1c67940d3996232cc06986731655188659987b716660ca443c8be51089187e59981c105fa0b32058cb37137a02c41e4461d90d20f52304cf710c123dca0c8c14108ba359c0c8461b942a27aa080cb2b02022d8408245c58b8a2cda30cc18d0409185e1d48e831cce39ba30acd790b961e5c597460f8532125c162860e8c271f945f387e28c1b235446c81128bcf1fd432187e6896b034416c82ca8017117425a85e71aca1754306800a8bcf059c00545d58b9635422d6cb3b1e72122c79d445d9a2e05c468c41b388ba2cea0a0c1410baa2cac2f381b28b5716ac2d68b3488a33c3c78684510c23281c595460f9fa605e2306c13f0279182e068857c8c1329bc5368116886f110c21b40f181f203c420c4607813a02ac1dc409b8786026c1de454d8c861532302c7030e0a2d1a301cb2d022e17b41a64601965a1bfc32183c28bff14dc28645fd91fa23fc2f3834303d5114e32484528bf70cdc1ad40f591f203d447b435b86b60cb22fcc0f901e20c7a135cb2d0c9e09aa2fbc331081d17d63858709168d0fa659d81b50a320fa22bcc1f50af2045a026c04d0229084e0fa82128be707d408b88ad11fd16962d288fe8b6724cc2d945f18b062d122f5c5870abd164e59982fd0b2517a659b8aeb0c9e0f1a2f2c2a71ef117767b28f74845f35e41178d7a862b371c4008dc8828f359c0b4413383ea0d8c18a40878266021c0a345d78086178c07f45d58366010c0a045d383ea154a2e8ce6f1d05173e6bc87931af517367b88a6f1ee5009e081802701fd172e6bc82211af502f605e8b368b93077c188c311166d13362668ba709a1171e59787450f26))) (q (q (ReplayFast.packedGroup 6 0x111e2b98446832f190c3f64179832e05e218fc3c917ee0c7a18bcb03062d1cee08e84708c9319241de430b84721a3a125c6310e7503e612580f906150c5e34383168f5f3bb40d2417f96660bf40bf47ab8d4a3a1a3d4ceef0349037e06f81168f4b2f5c3f647a1836219da0cfc7a30ac21f420c7c18f033d1a4e34981728bb31cb40b94099965628042ec809883d32fdc0f4479f810e05a23cdce870f1b3a7439b475f9d9a1192169cf551eca3dec1b782a5031e0b4c0cf47338ad60254139452999ea14a467942d38ebe0b4c7ba82a68e5b367c6d383790e591cbe76e8ef0880b0d9420243839eea0b120d0cd9f0706117c39781a089f30f641ad43bf877e2cb226fcb3304821b0a23dc47b047a13e20cdc4df03351c8e391819a89c3137c27042998e4613820cbc299032d063e14c818e89d71ccc275476b8e663b1a39bc7331d89059e0b38736827b04f439b47259bda1c9239acd850e6913162628b3280830ba402046db8ed62cca1c3c387166507e64a681f88adf15bc59d45fb8db62cb2246c01109190dc600f801b06e1148e23a81ad0a3217fa28ec2330a450eb61d68b3283bb0774595447988f217ea1a3c8d9068d057628e8b30809f1b340ae4047808e013a137c247011209ba3bbccf519e61ddc2d1478b879e110c2ab4789811200a2333c64f0ccd1e1e7788ecd1db51e1643c809a881b2cb443c860e834310340d044998d463bc424c47838f4621423c0cecd1dad026604c8b2a82ff2ccc16b817e8eff04e43becb3305ae0904166431b86360de2274c36f05a613a2080c6f5020107be0f88b5903dd1de606280eb0dd11ce674d8738875b19bc43c876a836719b40d942c5854a0b4c14c83ad032e0b140bc44c58dd213123bbc0050de90e1e43c8386884706747b440a18142108a32fc65f0e711dd6741876682ab33d40aa8cf28ee7194406881748e5b1cb414f8dd08edb37ac392476b8f46216c20e47699b061cd23b3ce990e711d96122824702211d8e18d8da88ec30c6c1cd43bf8c860efa3afc3ad05891d767388e828eb73a6439c8ec08eb31c9c002867a8e5b36a43964755800a0db2396cdb30d2636ec39641739bce05ca3a8ccc716562cb466e86230331126635684fd0cda3da47bc836f0931177e2ef88f8810b1ba408985ef01091d3e08984738c9611ca1d4c3a91ccd111e223842688c71184231474d8bb60f5239dc9bd08211ca65968a1d0c9e0f0a1fec16507f91c2659b8a1d0e110b4617a82d1059918be1ac843483d32cdc4de862e814302840f446278cde2cb20fcc8a903f113a615283ad09d1180e02281148c03180430144538c4e114a1dfc07f00fa0d641df8bcb0c011c9e6e382b11b9119de0b183fc8b83047c08b44e985320b142e04497892e0b12069c7270e5213a2003c7270cee034c003414f8e4e1ca40a741918cee034c0c841b38e5206ca231c72708c513ae39384ea85b71c9c16d412f81a604ba0ccc0d30cee06621c1c0d30cee0e0a0c9c0d3032510360698677081905f6069817c810f034c043431b8cee0c6a25cc6770971002e33b800b1b3a36c214cc72905310b1639482c48e731c9c75747378cee366a39ac6771b311cce3938eb086270c4c1e14731943a17b42c646c98cde0d6436445618fe6158225bc16d0ad212da307cb2d0cde28742a4860289331ca424c860e8e5f0a7c6d9472d9ba6367c1cd435196620df428e406795a60d42027c067009e0452395c4ab095e0fba236c46d1cf51ca67dd86891f791c9e75287271d4a2cdc4a98ea68e4f2cd41e98ea68df737041cc44cd826a1a2426641dd83d22f1c0ee46df8cde2cb2158c2b1055a045233bcd8f1b22090e12187b9166512fe0688445085912ee25f8b850975196e3368f688c0b1814433867688bf117c0d0445d88fa15a422e43e786860f9a0afc16502bd16e60698b2d19ba188c0be45ab8cb6034e0698b2c89ef1964743445d8a3216e222ac7a90f56044a21ec1bd038a07921a5c455087a10ba025c1150676012a161c1731ba2379a0bfc233059900f61f7803d07ed050659a86330695001e37d82c308ba16ac0a080071e0505ce37d8172829f1bec2608dc1029e37542708deb09ce05fc16d865909de3a1c3518e9d09fa3ac436f84f683431bec0d047258df605fa26fc6fb09bd1c8e37d814e8e43159c23b84be86972cd456b834a8e3f19c44fa89ea8e3b0344595428f96660bf410f428b851e0a2c0a2471b8bc62cba38ccad7129e2aea2b7c38f0a7e0bea274ce6f1d120dac2718eb109d23b142778edb0d463bc427e86ad0ade13da38bcb0312ba2ada38ac16b09b612f2388c3a31d9d16fe6ea8399074a16fa05bc0b712f625d407c448b89162cea30fcb330c3e2dbc2c9470f9af21e6c6bd4301966e22dc4dc830081cb029c07283d68e1b005c00881e48e1710cc5e483d68e13171420b44c9800a045a14ec18d09910a5e14e8297168907fe2a281fe8e0b1b1455b470396620bf40e082088df737d41748df2827b04f46b38d6e8b4311bc2d046f9879e15f237bc0ab022d1bd63868713022d0b7606882dc80a709bc02982708de70254172826f173209b2378c64f0d091bbe09c887905751bb645c85ef02250fd6327809a80bf017c03083f48dd7019c03283f4836f2cac088852d036d07fe2c381fe8dd31a0434181128dcf2cdc1e38bfb0831) (ReplayFast.packedGroup 6 0x1b1443c864f143a1a12058c1ff0b2a14fc1c787d9005e140c1aa86c5166e2fbc5808afb15d6193c55d8ac7143a09641e386a9122225cc14b402f83fe0e3c1aa853f05ee06b41f0838b0fb21b145818bef16022bec328882f0cde20841a58cc901622a940178b370a7e0e3c3ec86c50002016437480c50182050c05380a9053a126c24f8b370c9e0a1c3f787f30e1100be3cc802f005605440048b37143a09e20a8cb3702861de41c040b1871e0d2c77c8cdd0a7e1b141c783e10c7a0bdc0de8b3706b63d2c28a850f1cce16546ee81ad1aa2070c75b8f8101621b3402c8799005e00ac1c08009042d02c6153813f027a002c2d581471b5a130414c8f5f166e0e8c7668fa915d61c646cf8da71b820e643b6865901a605cc396819119ea33cc32686cf0d9602c43898151019a081c08b80a90b4d0a060c68cf519e619342948151019a0c3213ccb370c9e145437386cd01520a7424d849f015a0a0413c429792f2169210bcb3715d61aec55d83110af626fc14b80ed09ae160c10b4381966e169c57583cb06210d6e56884a115761334344838102850d5623a835516562fbc2ca885f071e189c29f87d9030221e4596435588ea155c3ea80290a8e2a941c7853f05ee16540de87d9165a0d6c3cc852d0d6a0e3c581838908b62cb459b8bef103217a432780890d9a0d541f246b590f20a222a3c557071e14fc2ca87d9165a1ad40ff838f0a7e0bdc0de802906b614b4283838b16062fbc40c85468d6b21e414441cd95ae07322abcb03071e14fc17b81ad0c7a0e2c3ec838908b62cb43ea8bef16022bec0148651105e20841ad8799166e17a432786a90d9a0f2c2d38357053a0a4c04045478712116c3ea802906b61e645968b3715d617a43278abb0d9a1aa44bc80890aae0d561aa8293053907fe58181fe879726ec1e543b39402151a1c5c34307c107fe596848503fe2cac337885f17de0e3c29f87d90b2a21e40c041ff890a07fc1c7853f0fb216541d9838f0a7e0bdc21e838908b607fc5578aa717de00a440c838a876721e4144438b871e14fc17b843d037a18f41c587990a5a1d9404082150dce202c34241ff890a1944410883d105e2abc5f78b0115f60e3c29f82f7087a0ecc22d838f0a7e0bdc0d683e106862cdc32785e90d521b344dd83cb03fe169a34cc6990ccd18be595866f10be036c31742d585aa0b3a359c0bf014d014602882108c5f2cac42f862e80530e3c014415f846a057a33dc3bb17ba0ee22fcc11106ae057a2e4c6810c4114ce50085e3054113d6568867a8953217c36b402988ea14fc3ec802889331edc3594345831a19aa143c28705020d12113c227022909c64ff8270879726dc0ef85e10fd90ed64c18eb687431eb435a436b9cde0dac744873709c63b6c27584f509310c362c1866a84e32bec56683ca805300a459640ed968a0a5c1708272805311d4014853f07c2127407640098b120c3400440ed966e253c29f80ed143a17a207cc8590e961d340e940ed8d9a02a60c684ce80530e840148b2d166e2bac3db871709162c0c2a7838680532cb41d08b3700522bac3db8719091614fc4a78ad705ee06f41f083430a6621e42d386670e9e203c06286e91656141c24e80ed101a03e2014cb2d0a7e0bec0e08879101e2cac23a853f0ffa04ec0548b3715d61edc43c85a7129e0f8424e84ad095220341c480570f32046c044802f0052183459b8667026a02fc26780a70d9a1722054c15b10f214fc17d81c1101e2cac23a853f05f606f459b8aeb0f6e21e432787e90b4e253c1f0849d095a12a4406853f0ffa0cfc1c480570a5a1e641da8089005e169405482710bf2170a407c85f0cde0a22406cb370f6e2bac3338135129e116c2f486cd099d0f9622d868481f30cfc1c4805707ca14b407c47b183821ec4284480b8d9a07fa2eecf5f054e1772404c127168d201e09682fa90071a1c3a747ff825a15ba3fec34307c11d3e3d188790a11074e0e9874e8b8b07142e247fb826a05123fccf8106dd1fb6198835c8fcb091c04047e1848609040c047df8b22181c1ef455787922cdc34280d90ca2077c2ab85e1013e112447a47dd86fa0ef222ac2e910be03fa20dc85908aa106a0a3c373028e1cd2098c87902610ff60de824503120ff23edc6cd078d09e617082788fb304b417b47998a7e18f42e282f687431214596838f0a660e84595885f0a7e0bdc096862710f20a222e2c1bd02210e8623e87b707422c0c1c7853f0a660bdc096838716590e861c7853f0742156421e82f687430e3c59b87d5067e14fc1c4845b165a1e6457587b70c9e21e406c85c5040e1a1408b86510bc2027c2ab83a1140623d41a1847d07c11e6611c84850b0e16f2057c799066202ac057814908091f5e3d688590fa51f564a78b368fa7106c5ee83c48f37374439242b19002132415847498cb21e6a39ec7530e7a168233cc0790e92067a04ccb2b0cf202623e8c64f0fd11f3e59688790c011f3659d8537166114e629c8b3a8f973a742754751998e2cac5968cdd0ea2188c22f83a503411f2613380c3028506660d08199074a117a3e0c8b1096d1efe1a18521116223da1a0c47d06811ee673d838d08c51ec65ef83c489f3193c1e4438b871613e235dc7a70e3103262db80c88cf711bc35d46438cf6000c39340f9876a03e20a0ca01028115ce57d885d0789)) (q (ReplayFast.packedGroup 6 0xd402644d18bb2166c17b4185830a1342014c02916651d3623a83ae8a5f2f941ee41079242041c49444d58a5e1354269473d965a2874098472d967607042b7471d879e124238bc94f166d175e22185d68def16dc36146d996561504434863317b2056a36bc94f0cba2cd22e0c5cf0b82089a25ac24109691b4e09b855e85bf0b7c21346cf966e22dc373431f863e2cda363c3b70006008235bc6b51661019e237806685c3025417045f188de2b4c2f846b5836a14641b5468f8af6159c24c44bf870a12fa33dc8db06110f961a183e48cf31214347466397e623f2330c51906d514f6298853d168916d649985b484cb1c7435b41bf966606fc13243bd965a04e432783bc8c8b087c09c86be8c7b1a7c318c75f1ddd07a659b8647137a2bac4a781e90d5118be09a818d0fc518ae597851b07a910d621a80b50ded0e4e59d83930c79189e59d8537090a0faa30cc33f0f81121e59d848905ed052e50c814a84330df410c4205966214dc30c40bb840a23fa059c0bb01660e4221fc43f090d059e0b38d79027a04fc6a98d51172e35ea057c795015d184e3178b2e8bfb16942fe45af847216ba185c485061518463cc8b3a8bf3020c33c45f78fae2cca098c1311659123e4078b3287fb123c1fe424b84962cd22b9c573166505060a08b348be32afc6008ab888e71e943f541ff950607fa0afc48102bd0e4633d8b2c80ab0e4402a42b1900a0ac21aac7d316650d3e4a8847281cf0d541a7402181ce3b8a00cc01b0032089a00ec021003a089a0d9cf4b03650c8602180fe84932ccc124859283e31984190404d897a01340f8417b82f62af22eccb3b05ee2e441f041a5834a3bb477783a31d721192199c333166917262e283088837106c59945bf82420eda091c9c11422048a269c4d31716133a2c7c4710df11576499840e890f2cbc42c835508862cac27c85e30caa121c47c4557943a2cb2185c5870615039e772869701cd151e5968359022e19141dd41eb835a2cba026c1eb0099140e59a833d09290cce19983ee89af135c23844f9965e1cfc30e44f58dd6017c26744d7966a110c04583ee840b2f1c47d4025840a00940a2420d971a0832266cb0312ba131624c8c050c6912ae3d68ad315750cb62c485f082230cb408841bb8af615ac55f4187846606ec0b2818689530b642b582410d8d0b86120856b00910aa64e289cd168d09ce17082a904e51236777869e890f02d40fa444b8116104a20fc211026a07ec43c861286a705b41a9414b91ae107a07ecb2b0122112c0a580fc8127024c34d83f888f7369c6e085be8893116c50b8430888f0cf41fc406f80de1cf2028c37d00a110b624484870a59108643c85a687cb2cec29b8485075d07e630681f887af236c47e43cb965e2cc459d81ad0a320daa0f7c1ef165d02a604480a8866b2cac5008334873b2cec23a847b073311c42a743878d02149a1c0c3b10bf10dae59d84750a6e0faa1adce670f710d562248610845f2cdc50b84f8844f35e46bd8b31045e089a193c7b7156d0c36599823f0c550bae121862a855b0f3c382428182f62022136c65101a20a2210bc6bd0eed051e59b80d90b1d00ae343830c80130e3c00440298a361f5a004c029001200ac0a38b3682b72cac50085e30841051e56b894f093100260048b2c81d714541758446801311d4004802b0b2a1882004c475001102a60b6866280132cb42b787b7005219bc59580eb166e253c01581c1037a07143438ef90ca23ea424c82170af6002429f845b0bd21b34054829d050e127c1f04009873a3adc66e8b2b00123d2c6648f81054e3d7c6cf85ab094e04f46d581ad1aa2051c6d38dc1073212e426081c11bba1db40cd853f07c2056c28785151cce0a0432c81910bb209b2075c02b038204b43e9885510c22f7401487d5166e18d424c85a702862bac56380c5098a03ac18885e9136e077c51086e10d9e2d1c2f089470bed09b659b8ecd07460daa0f6c0c5098900a63db802882771d140cf402980522cb2069c16b055a09b2014c53f0052070417d4029805600a43ff8386805314fc01482fa80a301440a2402980562cb40e086210a7e11f43fe802b064e2cac3ff8355087a0e2422d8b2d17ba19440158327165600a442c8b370faa15a421e81c508fa04ec3ff848d0b8a1d9404080d30bd608540b885a703da1f7c0ef435583821f4c596434b82721fea193c627064d0c3643c87828573285c138429790f21edc254427985b613ba138c09b0475085e31085c90d0613d20ffc86104e10546296842c81f3173c387811681df21643a583d681db0bd42ae40d390be1e2459540b18c62067a015c02b1656217c5808afb071e14fc3ff856f08ea056c29181c10716178c59b80db07962cb45958a010bc6203c15c862f0db21b4c0778222805f04fc3b48d671add00ae23a8b2d0a0e07fc1c7853f05ee18f41aa81bd03860e2c5818bef1f5200bc0588aa502a200ac7a5853f071e0f8473382f7166e0e8c75b8ecd0b2a3e0477c850f0012145414082a71ebe06b46a8813f027a002c6ee853f071e1f643a788791b3e203c6d58cc9098216ac14c81471b4e37041cc876d0cb2034c0b9872d03223372015c18d001214fc1c783e10a2a143c31e82f7037a2cdc0d687d9095612845178a2d015219ac07c80590b061e64296835700560d2c0764151966e) (q (ReplayFast.packedGroup 6 0x1420dbc6510f1503f633c8b3a80a3142c0db4005967614dc213851f0a2606b457587a3165a0df443c864f0ef217b431680510432153420f81170a4608740ec81d5000a03f408a419f8c5210444dc819e882318a44a884108a1b06b42864857872e06aa09dc079010604ea413cb2f1aa2173c413424d88ee093218bc82f035a0c5a230c4611d8120466b78810857f01fc15f41a38d8e068a126c3cf0499215675c878c849b159c126433d867e0cf405d48538ece1daa428c9fd125e23e2427c879165919f633e884e839b2cd44a781cc909f2c0c30d484b90960eda154c2a90831185e3d5861686db173c1b648479cde211a3a7c7630e9e16aa426c7630635212e3c883509093027404783dc908f1f7c40f48458e8a1c2a41bc47105f51cde3a58ad314fa17e42bc807f033d1c1e06d831c862f2cbc3a58706843727d410d83168e2b2354215461b92ba186a223c577088d12ee06684ba8d3f165c56146178f1a185c39b4631853e0b0a2b2c6310d3d148e2c285811689012e38a804a893f02542b241cd839a2cd224ac7831b3e11ea1bfc4710a450c461888b2c849f125459a418b849e126c24f818b06fd20d659b896111722cb4418cb37143a17a236dc34306d50afe15f8b2a863b02d418e461b93ea186a1bbce7106ed1b5643d86da843f04e443c821e833306641ad44b78a3212da318c6d50c61132e2658bbb099d0fd643c83f482ef122c0bb8537167510ae453842a905f071c598434d965a19bc1a645219ee229ac7b9450d8a421432416c38f0a6a0f82415c9610c6913ae3e5881d09d520a606585ac904f1e7c3b0481f8f1a1cdc40ec46d1d051c1e5978a7d06691bae59d8471061112ee23a84ba86e70dcc39a8d6702d1051659b864f101104260a28b3080bf1bac02f84ca81ff2cb407f81090cde1c1c18945d7812a175a22fc45f044e1d8240cc31b058605cc40bc29f100912562218494902b0fcc013864090272cb466e8623032520463b485d5010d203e50689ed13d51e4e3b085d5073505fe0d4817e8de715dc37945a994fa16a21efc79307bd03be0778b2e901b271c08b480b8b0e08e42ed4809966e287437348059b661d823ffc5e313ea23e23fdcb330d0e0ca23f6c6890b0e12aa0fcc1f902251fae5258a510541021e04387351ace1e7a39cc5ab0ec6186639c8d50897312e430c43638fea0d8a097c7d3025d1cde74f87368ed73a7c3b544eb9d3e13aa352ce9d0ed5138e35284e28fbf1a9474446598cb2138a3ebc6591d111c966e9872482e7374c0b9416782ce36aa3ddc1671b59002e0b3800a827b04f46d547b1827a36b21bcc13d001506460c88378873706441cd45ab832236a21b9c5ab06e5129e2d584a6810f021c1b942b985722cda3d2c1c70f61112e00a844a8a5f116c29745ff88ea17fa037c7bb00dd1c6e28b871a8d931e9459d43a18d922cea0d8c1b107410d061a08b3a8fab14dc598475f8ebe2cda36bc95d0dad16be23b85ae86270c4c596445392b2114a30dc8d70c350f064b183c0889b057c22646198982186439147d3810e129a226cb35038611323c1cdb3074a1e0a1efc3df165d07ae00481ea8b2f253c59b41b39e9613c4351859703651c2e3858b2e8bd7093c2f5442f888a0e142174665812a15ac122866483cf0e140f347658d7a1b1a054c015001a1d9405441ef8a3207ba331c1f50cc617ca38dc3430a321c6c15046d588d61b52109c5cf0e1e084a3e8c2390b791f0609c82fd0a4d1e1659686e90f091ef64a78aeb05c5052e3438b0302951ee6071865105111e9628c81ad075d1d661a1851711fd18c675c846b0c61112e595852d08951d36599866f0c4102d659585e301691ce62e58b308d9314dc3a6467790b618cc36445db8ad612142af44618ece1ce423684608a07117c00c870f0eb1113659a844d0a0513164b184c488a71ef4229457594fa15e2297c64f08310c8e59a808d06450f7e29783de884f2cec0d6862685cf15d41738441084d14361c2850c892722e459b43a1892619da038caeb04ce2ada036cb2f00e201b453e85db0c5508364a783a0828b08340a245bf8a3216fa25ac4b5166502062db80808f332bac3e8430789160c1a30cc47b0ed916fe23e861889cb16fc010435186a23b8a0a8c44302a1138e27184e508da3a1a0b4c5ab02d11bf63278a1d0df9177e42d863315c217e218ac9f511ae0c521b1c7f306c6177a18ac3150b7617ca3bcc6890ef117ce0fa85df8bbe17ca36ec0870db91e566b787688c932cb4374864902251e2623b824c857b2cac1ac82bc862f235c18b47839b7e37523bace7b071a1dd22e0c51b052d0ec638785c087331b043aa42bf86b2216c0ee415d8ca20ec439e80e1057e2cec0ae839916611de609a82910ccd0cd619a8b2e85732cb443c864f05711d5659d85350ea90c3e59d838f061d1d7e3278a17040d1d561c782f68c5b21e432780d88b630e8c2d8433383860cca110c2210f262cba1d8c6c116750d461548ee481c703841a880e307622cea0eec62d03b9166e597851b14fa1d2c30e4351965a2cdc59d859b057e19443488a1d06a204c20aec37d02b91d3e32685cf0eaa089a2ffc5170bfd150e4b185428e0b1c3438246138f6e199a2cdc54f166113e6597876f09f10cd62f183d4809b2cac597885f0bc60cd45008533041e22ac28d8612806b) (ReplayFast.packedGroup 6 0x2cdc596838f143a0e5446d8b35165e02543d18085031a14dc2218a7d0e9621643128219038e06f418b80b107aa001402180ef016604120cfc50505ee1cac0e281bd0385065e59a8443079e161c35c8491094a07420bbcb37129e1d2c57087ed051903f625086890fb6134a058cb3712ba05da042cb37010a02c41c781eb03560c2406140b1816206b433040b1966e06ac04280c3165a287443c864f15c21e8c59781f910b21d2c10e866f000a0ee453e8251016203f443c87a30b4e2cda07ec20b11b619ec28881c10789030e575820c810b2cdc59a8085165a06dc2668803061d02160d58b37165a067c59b8b2d166a110c0d581f9035a03f433d83e507ea1a1c328866f0d061adc00280c310362cb43d18aeb08420212061cb2d143a21e432783b908861e8c1e2842b0c920474061858f08e6065c22587f30e26082a1facb37165a287443c87a30e7a046439480050dfe1aac2108578833f067c2f786830e7907e62428b37165a287443c864f0a6e06ac3d18b2f10b21d2c01588db070a29f40fc866f000a0ee412883f483f32cbc42c8b37165a287443c873d02321ca400286ab0d4e1cda015c8590f461f6401584fb0df106ae5818b3703560e3c59681b7166a2b840048b2f03f22c0c0d58b2d036e2cd40f5830e83f30c1c3de41b790f20e3c29b87a3166e07e443c87a3090a06dc3aa41f995d62b4c0fc850905ee10b4245865d157507e632886810d06197420d41ab8a6e1e8c59b8b2d143a21e40fc8b2d10f214dc58187a3166e104c46d88d511b206ac46d84430ca21a0437c841f0dc906ae284873d05ee121c1be8005085a16b40d582b30b35104e2138b2d10f22cdc3278a1d0f46104c33785fb0a921aac35884210cc5104e5968879166e193c50e87a3000a1cf441e88210d062bac210842b0a9a192410587430c0e1c2c0ea41f9966a2b841a7821d107a20843418aeb08de253c2a6871903f212143a183cb14fa16a4364830101c9087659a8ae1165a21e459b864f143a1cf408c8313000a1a9c35586b10bbe19dc0ef821c810b2cb439e86810ca22874327839110f21e8c2a68133041624a42c8871311720214209811d0116163a213cb2d10f22cdc58187a3070a109c32886810d06056437c841e884f14242ff441f87a62bac20dc46f095502c603f80b081df2cdc2158b2f10b21d2c0368a7d038e171407780a70236082c06b85a08823146c1a3841a88171a1c43c852684a32cbc2f0825087eb2bac2a6862d04150f8e2f687010df90d86287853107d50b7e28a8571089e0b7a188c3430a32187216ac0ed05a90bc62fa8458857f399c73d838d0e910aa6737877484130df410442918a2e0e82136cb010da90876457836083b3173c38781d880fb2cac337807d057d06e6352881d0ed5042e73d87ab0439023e7388e830cbd019e6e488011b8d001659587ad00ce00143628b3b037a20bc0d68b95165e21643a58717011e2cd404a82f1166e258c4b08b2d14fa01b438583d50b42010c09a80d702160c441928104821706b44178b2f0e962164385896312c21eb403685a101ae07041aa8afb1602300438b8b350886025404786c510f2193c284826d0a9a1fa437086d70dca045c39887f1116e042c1548624820b2cac59a84430e560a4423a85830b120f8427a882d072a14b4218810500d20dd4022840b0372119a188cb35012a1892178c95d166d0a4659a8443167611d439583450a0a128c25284d6851b16a426e8475068900160028b3700ce2cec3d68aeb095628b45178b2d10f21ba4284417796762b4c3d68b0305e22ae421d8a2f0cd1019e59b8067129e2cd4595809508861b1410c406782ee001459b81d5165e2cb459d837d0bde2f2c10480670522122c552846f0c960f1c366828d05390a4657584aa84470dac23a84a10689019e3d680670d021f04104421d871a1e320bbc1d5165a21e400287ad165617b45e58b3708422bac32781770a96045c04a88b7040e1b3c11186c5064a189210cc72b06d507ee23787bc833f1eb426285f082ef2cbc59d874b10b22b4c59a87bd091605dc29b82f7075e236c03685b3033e11ba0eacb3b0a6e11d43644005800a08e40ea41b783d614240db8b3483ab2cb40028bcb0bda075443c8b3b04862cdc10c85090ca22cac121821d0c9e21e40fd421d966a149437c421996760014292830883f7165c575814683b3132411341d5800a2cb459d88030a4a0c220e8cb350aa202541f741978fea065a08cc3f51659027600e8776811f0274047863e82132c0c2fb40fd8a6e12142864051851a0a440844005966e03f459d8051165e1d2c53e885900da212400288b115c2121429b819f02320144570800501fa2cbc42c874b14fa21240cf806d08dd046652f81f909ba0f8c09a8753099e19ac0ef86cd0d12165c18840fd967614dc24286c8800b014407e8005166d03f6597885914fa1d2c424806d166e2164570855715d620d44a7857f0bf203f431481f90a3601ba07ecaeb15c2253c237857f0c5217e2028cb3b090a14dc5958b35079e110c3d186c90ace2cbc59b885914fa1d2c04a884900da189439583ef106a189c25283370aae06f441785c50a5a046c08c81130b4208540378135099e0c943668222800b2cec242853716560df421385d9035a215c1ca8051000a03f2028c1fb1656110c0e881d903aa))))) (q (q (q (ReplayFast.packedGroup 6 0xfb4204831e824f14dc42c87ad000a2c0c07d83ae821b2574094880f045a05ea082c005166e2cb450b8b3512ba110c3d68b0310b21fec575868f10f2193c0828b3b0f4a153429b83af0a2e0d0c46b853b084a043419f81f304f9043659a809507dd041624584770c6903f639f870a81df1a8c7a984fd0bba0b12017cecd005d03a60fc8465032a1ea415440e58baa1e52061c0870baa03ba059c9cf03b102be2808290810719d41e0402b854a0a9c10c4005800a2cb40598b35166e2cec0ea8b2f10b214dc3d6802b000a2cb459a8b37129e0754597834f0106146c249883081072cec0ea8b2f000a2cd405783a108ea141c29b82fb11b616cc36d8b2d01662c0459b8ad7129e092c0ff87ad143a2164074841701061d142e3870b0086039428e82050f1e1e4409c814903020f2409382810d960964202402b81f60e8417d802b018503ee0e0812d06a902be58080af1676001459680b308ea161c21e87d0815f0754597812d166e001459a8b2d15ae1ef4575864f10f22cbc0ff894f0f5a0d1c50e885910621aa418088b91376074c39f80c50e161fbc057856081d32bac59b40b3966e193c3d18b3b03aa2cbc59a8a1d0a6e11d428380b307420bec46d85b3129e2b5c2108aeb0496167a059cb3b08ea141c43c87a303aa2cbc42c8b37038204b41aa8573160203f2058ce7b071a139a015c3970a6e11d42c3818b0d71001659d8475000a11e459d838f072606ac3084029840e045a002cb3b016214740028b2d00562cdc4a781d500522cba058c02b0f46075459b8aeb165a21e42a6810480572cec015851d166e2cb40ea8b2f000a0d1c2fb876f04c200a2045c567079e067c2884029943a00a401ec8b90bd100ae59d87a3166e2cb43278aeb10f21fa42a6861308422874002844303aa2cbc42c8475068e04cc01e844303aa2cbc59d853708ea159c1e7883500560e541cb80290382038c16f86d305de04dc1b583610b0a160416a8069055e0fdc04584ad08ae163a01ec03d016207042a786db01d228742f68251016503a608b88b70bd20914130808b0e7502c659d8b370c9e287457581d5165e0eb42fb80290ede04b445c896111aa20ac074816106d626d455e87590eae0bcc08680fb12e6282201ec73f0f8a05da014c85906521a04014402f83f23b5c35181eb09fa1ab40db865b02f23de41464005800a08a45964005807a00640018005167611d4283838d1cce2bec5808e7b03aa354409f8b2f10b20a9c29b8f5f1f023be47a58b371d7209b40c68ecd0a3a03ac1858ddd005e1ec40e3829909ce0b6c187876d057e07e435184fd036e063c0d9836f1ef2196c35685991dc63b94058840707fe04b41b082f900490c3e09f87b119ba1bec3b18d670f3d0b9e35186ad055313f432d8291836e3de40c7828d86de06ca136cb37165a287401e80030f46110c210887915d6193c2a68117116e0254122c419040e27241e982ae81632cbc1db80b1108900f601e8b2d0453075459b81e90209001e7768006844735bc39a419d833a13fa10ec19d1ed5086633684fe841b3b7477941f99db613ca0f5cedb1de507461bc84c2838f0de4260400b801613020dbcfa906f506ce7d484968363172459d41ab802620a20cfc4850bd501b60368b32832f09b4599419185222cea0bfc1ad0cc1055e043874e821304245994075893e2cd2037c07500dd05560bf8b3282a704bc0c8414f8a3e0b9a09dc245036104d630b810a825f0dcc2d541058c9e2bac1a78ad7129e2cbc42c8831063e22e44c1851b027604ba07ec34f143a253c3d68b2f10b2108457588790c9e04cc309854d0fd21fdc2cf85ed0bc202bc207815714f2154c131860c807b2cec01e851d1676075401e8b37165e216442081c10db620cc0ae8b2d0f5a2bac32787e9165e0b643e385d707a900f65968afb1602001459d81d5165e216429b8b37020a063401e84e5126603f201ec005020a3b346ee8b37165a00f47d481d5165e0d1c75c838d1cf604d466482b310f2123c3b7851b04c222e44184135967611d42838e6703aa354409f8379054e3d7c7c08ef91e960dcc3d883a5029e03ac2bb8cdd0b5633d4679864d02aa054c066804b068a143c19641059bba2cdc0028b2d007a3ea475c8afb16021eb459d84750a0e0e347338e7b03aa354409f8379165e216429b8f811df236cc21083a515d621e432784c3026618bc14c84e705b63b3407e81b3057e1db43c187b106e503f650e8b3b08ea1a5c27280fd019a17b426888db06cd00f60ea8b2f167611d41a384430a6e20d45538aaf079e159c08286b90bd603341f0849d0079041634c864f026a041406688310d9a132a07ecb2f09ca178459784751dc63b9434b84e500422714066807901fa0d740b58343045105de1308498825f287459788590c9e21e440486cf1172045c2c887850c0e1cfc219411d90f219bc1f14105966a024418f84090c4903f67718ee5076e27341984005800a2cea077c12f0ed1037e16d84f081672cb4327839081630edc3c7884a814f399c15440858b6a1632002c475000a0752036cb0110fa1072002cb2d010a001459b834f165e21643a5806d08de05da021c70b014e037a002cb35088614dc04a819f166e02145978537032e2cd442c874b00da2cb446d8397143a10ac00283d3038604740de8113075e088c32580fc800b) (ReplayFast.packedGroup 6 0x4de5968b3b00a62cac1d68b3103820e3c184412d88d618f2078c781041903b676681f880a7014c59881d481cf20042e14097915a03c447a406b9b3e35446d9839b165e140c0d04053967602345978b2b00a605dc1858b3480a72cb4598808d165e2cac2f18177166a0f3c035885f10f20874029406b965601ac5038b3116660704597808d02ee189c09b839c80d72cb459b8a1d16622ccc0e080e708fa2cac597808d02ee2cd438e83cf106a15a453e85e305421fac456806b05d2096c166867302720ef40a5860080d70cfc59a8b2b165e178c12b8335012e04b41f7806b0872110429e8b3303820d8426880ed082a0aea0a5c5ef04ce169a029c3fd00a6189c3758439026f12bc09b41498fae207a099c569030e1e22073c2d11665038e2838475167500f659b8a1d12c200f2046c0251662023206ec47502dd023659d84750a0d01b6663808c809b05fc59d402580da2cb40128b3103aa21e45958b2f009a2cec1a184750a6e08741d740b784f60a0c13a4025804a2cc40ea402995d609840a58028804b2cdc66384a71b3e04f46a8837308f62cc4596806d016e37743b68e6716762cac06e838f1cf613dc75c81a309c2196416d8b2f1ace05a410d8ef91f02369c59a8623054e3d2c7668025029233740f88e6f014e3d7c032402596760e3c7c08db31b7606fc01240dd96622cb40368b2b165e2cec29b847505ee21e410e40b7967611d4595839d038208b408d86db016e2cd41b4821507a2038c5958b2f10be178c33788331082086406d8a0701ce04dc19e8305078502de59785c1106901b659881d516622cb40368b3716662cec1ce847503821b6c11680b680db2cc40ea8b3716762cac59680dd1d72331c2538d9f0346399c6ef8299027a35441b9847b0eda196416d8b310c4633742dc81f11666041477c8ddf1f021cb41ce800d002a03841248db300d90416338861a81bb2cc40ea8b37020a2cb45988b3b166611d40e086db045a0e7405bcb2b165e178c500820f166607044a78a1d001a0054070823f04920aec165864502720ba42f782ff05462bac1338257136a037405b4105966e2cc40ea8eb9198e129c6cf81a31cce377c14c813d16622cac596862319ba030c23d876d0cb20b6c0f8884701d32cac59785e31aa22cd475c8ddf16660a9c1c68e6716763e04396839d08ea14dc0e086db1cf6029c00a811b01c20da411f83eb1d8207ac15d82150596191428a8db302720c0c17485ef15d6359c0748ab1106a1f8c131811281d33b3476b820d01d204cc2318ee30d2e04143a8408d83e219346cf8d5106e6369c5978819045601fc0ec405387fa15dc29b8475075e1b6c17d83610dd6145441a8525023602340b080530c5508b646d854e8457367c6638d5106e6369c5978b2b03e20db440c42298cde21e41df421b868e19bc581832b0435089e2f6855c843b0704417848e833b2cac50083430e36036c1ae88ab0869054e2538d9f027a35441b9847b1b4e2cbc0ce879b03b219340a9421996562cbc2f1870683ff2574575822e83f7145c25d41f3965619c43028b4683e3367c6a883731b4e2cbc0a9817d037f0b0c31c8d9f10320b0c2dd81d8830f2ccc2ac818716661c341ed868b037d07ae599815f0d16164a0cecd9f063606720e9c1c3088d014e0b88052834704f40e340e99d863b5c10680e9074604ca096c33f012e26341f84065837207e4173812d0b62166201ac47d165e12dc22e80650a3205b42b48241036a0b5c01a419f998e204c595419d8f36205c392418b95a207ea047c08f1d8105ee237869e82673d2c09941798d5a3d2c27886a1032a00aa0bbc8b114fa14ca083c3b70c12041a094c6a102520a9a0b0c5230bb503ee7af81f908ca1ab40d7848d0252108c7b88f730b9a03ec27681a2829701fc03b8b3715d6098432380bd17ee09a2095cb3305ae04aa074cf4b1d723d7c074402b9e963d4c10e85e506de06cc015818e82930f3c2d74137966a0f4419140e99d9a03a2099c4f1026d009675c80a71d820afc59b82a70cfa3be47668f5f1e96367c0fc8ed70d46083427e86ad0cb63de427485dd1ea61a8401280670ec901b659b8ecd1d720afc0538ec11dae08341538f5f1e962cd46cf81330d5a05247718ee50cb6000c2018f790e4e01b20a4ceb9057e029c760820d054e3d7c7a58d9f02661ab41db865b1d9a019c7bc806c826f06543d7810c82671cbc356878101dd04b676681f91dae083417341298d5a06bc0ce8423036e3de4146818e824f2bac38c40858a720212084c1091d8104367af8f4b054e0aa2042ca1d0109042634980a6820f1a8421180ae820b35e46bd8231044e08ac04540fb8a020b4a077c65b1ef20dbc27886a10d463d4c0ce8f65070503960728372815b02b4265409181aa1f9a045c3fb08022d12036c36f054e3d7c0fc80ef004b3ae459a86a1091a3b8c772869708ca100c22f835a800b0094596814b000900960128475167500960128b2f167606b428c8537075d00960128475167500965968859000a2c0c01285950ff5009601284751675009608287ad000a2c0c5968b3b024e009459d851d02090096012857b0936162c1a24025800a235c59b895d16062cb442c87ad01f607c40c68537004a082450b8b3508861a1c08484b100da022c0868931020e0d9c249849d019a2bac20880910c96)) (q (ReplayFast.packedGroup 6 0x2cec33788790c9e28741c781ad0e7a1f74142890b123218b420688ad07ce02ea059c715165e217c36f80b2804b3be47c08f5f004902160038b31047e0e7203fc07f156d01f65988007166608fc1ce4007800e2cea012ceb9025a0212003cb2b000e009433e8b3680a7331c59581570ec6337c03e80f8804b001c029802516562cb403e8b31165a19bc43c87ad166e1424575873d0c9e0acc08e85ef03aa216c59785e30db613e408982ab0fe603543f740fb8cde1eb443c85090add035e29a84750bb101967668b370eea0192029c053165e2cc40ea40978d5e153a042ceb9014e3b0407880ed0d5a06bc07d4053966207545958053000e025c596866f166e1c541a382951f02331c2538b311ace03943d881c71cce377414c8623033e337439c86fb0eda19640bb8eb905b614dc7668a7d0bc63be47af808500da211c07680d716562cb4337885f0165035e0538ec101e23b5c35681af023a08a439e8aeb10f2193c1be821d0c5e0844083874707bd02ce59b8b2d143a1cf457588790c9e247c14483c712c6146a057c15f106d020e0418182812f001c5968347165619bc53e85e3166e057450e8715052a025c59b8b3105fa07045968209000e2cac50e866f0261025e210887915d6193c08c87cf045208ec07080970aea1b1414b8a070dc902161598182800f001c59b407f980a2af2003cb3b1d9a377c7338cc7094e035c6cf81a3053204f40428d5106e611ec3b6865916562cbc04681771d720b6c05989f50bc629f446b80f504fe214450a838d00a6257400380d7011a02145978a7d01662cac46b87ff121603f459840079cf62cc415f80ed165a33742dc86230e3e01b47c08af915fe029c0f98ec1021e14840788ed706a21ebc0d7807f1b660c540ff8f5f1ace272c05780f9000d01fe599859300fe10a42a740fd966607041cc864481f70a9c05740ef871a1e32059c053166e377c66380d7010a3544597808d16562cb466e85b90c4601b40bb8eb91662359c7668f811bbe129c6cf813d1aa20dcc23d876d1cce39bc3ef81a305321964275884701da3be45978f5f01662ccc39640b3814e3b040788ed701f604a41ad8ee31dca1a5c05981a0810b2ccc59881a9167604ac29b86c1010a0bda057c423015d03864b087c904c1035e59580d713ea038446b80fd166603bc595810901ad03be59d8b2b165e21a459882fd01dd04263388b2c81c3035c07e8b311676164c21480e081fb2cdc57587a701ae257459589f516662cb459d80fd16762ccc0da851907422cc207ecb2f10d2178c074875f057903be5958b2f0bc62cc40e0820501560c743a2822107b9038659d8b3307d206d4240847f0d160a3c59840db82ae042206bcb3316622cec06d859301c2035a06dcb3116762ccc596805301b62cdc59580ef165e1b6475c85e310d20e346ef8e67198e129c6b380e50f62071c14c8e7b09ce067c66e86230e721bec3b684f70f961a4c3d38aeb1cde029c0dc80e901da3b040788ef916763e043c080b481df075459840db96621cb459940d7873a2cc205acf5f08ea14dc094822d029502160d3869080ff2ccc360859280ef15041e54053816a014c03b8b31010a2cac42d807f167614dc5f78aad106a05bc3648b2f0bc61d1428d80db086602ac06b82010caa213c0c040b588fa2cea042c07f1676014c595807710b62cdc07780a1079e0f0441a8085109e281c59881d5165e146c5538aaf17de216c3dc850902c1021659d883500ee014c03f8b3701de2cac1e08b3103aa2cbc28d85e308fa216c050871d17de021405a81f5109e0604284822d026d03be03b8b2b0cde2cb2050cb2b166a04cc3198a01014102165988b2b00a601dc41a81d502de166a03bc08500a601dc5978b33165a1b641268b34810b2cec03b807f00a62abc0778b2b166a16fc0a0407780fe2a9c5588b3300a62cac59d8077166e021459788690bc62cb4074c7f30c9e1f9c59880ab01a9021659981b501fa2cb203bcb3b166601dc46d847d166214dc29d4077965a2cdc595862319ba2cec6ef8e6700a60e9466384a71b66074414c807f154e2ac40428b2f1aa21b641b9812f1d721ec43498dbb0f0639bc3cd87df029219642758b3100ee03a2042c47d166606d428c834102b602141d74161965a2cdc327821f089209c20adc54d02721df207ec77f0b4d02ae0e086da80ff2cac0b0805300fe1eb40b78835015619bc59640ab965e14ac4274099965e2cac42d8b35026618cc500809915ae056c32980ab01f9060e38a859a82df2cdc33a83c082c32cc40ea41378b4a23e419f83430e42131c1d74133966a28040e6407f966201fc0998b32820b2cac49681f506b20772077c3cf101501fe5988b3300a62cac3d38b3b03822cb403f87f30c4e0d0c0ea8b37165e2bac32788690bc6024203fce6700a6377c5988cc7094e359c0728cdd16562cb4311819f0e721a4c73781371cf61ec43c1876d09ee029c0dc838d038e0a6427387cb166e2cec23e8b2b026e2ccc59681051df22bac0e08f8100a61e9c29b867b00ee0a9c0ea814b1e962cbc36c8eb91d823b340788ed70d5a3d7c077407796662cb43278a1d038214dc33d83e502c201dc03f854b0bce087c1a5867306fa151a0b0cb2d143a07d42f980bb178e22b42bc83590bda0eec3398644829728741db86c7126617b40c184db06cd) (ReplayFast.packedGroup 6 0x22c0fe813b08e202243f280930101039e0e08308804b00940f24093806609da045c1ef165d0206044826f04ee158c07382b4808f0e1401d80071662236c59a83b3165e070459684b50cde03443778a0102c611c43f2821506261aac3df86268077001c07d8b2d01a20b6459881c10dde12d412086e306060bd4254812509660e141ca88db000e03ec16c82e1012a09043998443095215ac1e780d100ea024c1fc8a0111620ecc59787cd029e19942388081007607840e7839f022a011c49a808a824b001c59680d11662070425a866f0df208940a0408b824a022a0a0c00701a20f3c21b845b04820b6446b865713d6041c59b413783d2174a099c12f064d0416596864f077209ac0824005800a001a098c38f08ea11e4308412f95d62cda096caeb166d04ae5758b3682531bdc5994127966a0cdc127406799ba2cb46cf80db0586064c0338216814f07546a840779cf603b2039cb33160601ca005ce671bba002c14c87bb054e3d2c23d876d0cb209e435184fd0132063c0d980a70cb61ab42cc82bf108e01dc06d8d5102d103b673384e701d9020616c800d0102022410a80fe815315a40544123966a110c03a400581f60014599410f826a11b43c6410d81f62ccc0028b3081df166427e86ad0132196c077818e81af1d7406b83a90eb5041e4ae81068213136c0c240ed8ba20e3413c82bf0b3203b2083c6c50af903ee07d8b30820b1bd40fb40fd8c9e2bac2cf40fb800a0344186839c80df064c03740bb99ba35443cf882700dd0276192852e805f02ec017406f99ba2cb43b0809d00dd03de1c6875a81db1ab43ad8ed70d4206bc07640ef814e06ca076c4230a0202640c781b301d3029c15340e58d5a038e32d80a680171eec00540db909a18c44028172810b3b3404240c38b3203c41d180c2810b02140788ed70349035e1bb8460811f39ec04740d5871a1d6a061ceb90eb502ee4e0869c816b00340d540b3894e039459840b196621f4c40840a79ef21fe2050ce710fbd02667c081b6812f1f2c0fc409185b607e2046c7cb09dd02163b38ec281070c84595402980522cda03bc0d7167501ce2058b3280df1e4c598406d80e601ba032c19b0161014e25c80b0800f001c59880e2805f1a744e180f88057030c59840258912062411e87a0800f2cec595802b005e00940038b310a6e08dc11a847502fe11c4597874507c21344188402b96562cdc015802510b62cc40328b350142253c33a814103aa22940298b2e80cb2cac0368b3b16622cdc015802508ea01dc03282b3165901de59d8007005e11d4598853700ee1ff41cb839506ad01de59d806d08ea2cc429b8b2b0056009427c8b2f0bc62cec017885b000e097c12e8237046a11c417d88070a0a07142e281c300020cdc21f8655033a0fba036cb3103a9019646d860d0a0a0d0c27c40538a360262017cb3b16562cdc0158007005e156c0128b310a6e20d4029865500ca2cc40ea406589f214943fe405390b6090c1e080530582095412986ea80a705fc597851b0302213a017cb3b166200bc597817e805f01b41c68e7b1cce00941d284a71b6607445988d6701ca1ec424a84e109ce2cec042808d1bba1db427b87cb00ca01b41c68e7b1cce00941d284a71b6607445988d6701ca1ec424a84e109ce02346ee876d09ee1f2c595802b166e2cec04280831e9635440b4867d1df201dc0cb8f811d720afc07686a3005e2bec0298693014e3b0407886ad021901960128b3700562cac0418f4b1aa20a9c7af806d004a331c0b48b2b005619bc66f81570d26399c7378b371f0219f477c806480a72cdc0158025000e090c6638b2b0ec6055c0298d791af6337c091832f10f21fdc3cc402f9bba2cac59b802b00da19f477c8025198e1d340178cdf01b502365988007167611d429b853b072e0e542db4085966205fa015cb33000e0904012802b010a2cbc36c8b2c810b00ac59b8025000e090c0938b3b16620c1c5998007072a0e5c2db407d88e2025a015cb3b1666001c1198b2b165a188c66e8b371d72377c599806d071a39ec01280070486399c66384a71b660e9457581d11662359c14c80c3033e139c3d884950e720b6c3b68693057e029c0768ec101e23e047668ed7011a2cbc6a885e310d200ac0128b2b011a2cbc43485e31d7201b46ef8cdd198e2cb43118b371662030c6b3819f0e721a4c0538ec11d9a3b5c7c084a70f6212543b682bf01e20e3473d8e671b660e940e8829909ce0b6c076864f15d62ccc003824300fa3be407480b480573d2c0748195010a3be4356817900560edc096870f0331023659881d4810b193c5758a1d004a2cac4fa895d11ae19c415e81050b3a03dc47e407d965e29f40128b2b10d2178c003824313ea235c338836301220c72036c06d167500be7af82a7005d01b60368b3116562ccc01280fb165901b63968b30804b2cdc595807d0cfa2cec5988537004a12140038525048e01f40468b2b0362176428284d100022cbc1a1885f066a1d0432a87e110f22cb2012cb3103aa399c0428ddd1b3e01f40598b31198e129c6b380e51cf604f423d876d09ee2cbc595808d02ee3ae46a8816901de2cec003838d03460a6427387cb165a3374311866f10f20874036873d014e0df429b8ec1050a0094035835a816702145988b2b000e023403e80b30a8a2cc45758243165a))) (q (q (ReplayFast.packedGroup 6 0x1764021400b8d8a0f64596805116760f3459a8681166e1a0c0c586871df21edc66e83a3025e3adc766805700b6017435d870505c6367c421857b06a62cbc6a88087143a07a41808b311ebe03e42838d670015014659d83d9079a3adc59a805d0d8a01445968b371062247c39e40519ebe2cb443c87b7166e193c66e83a3025e3b3473d88310e7a28740f488b71662359c019837d12021a14002853701623a44381809b00a2367c6ee8b2f1aa211ec25c807301f21e7c3b68ef901b603b4283404f966621e4229851b091d0036006818e80932ccc0e486c28067359c59880051b3e059a018c0fb000d00960868006801b06cc001cb3b0146009402480a3025e2cc4596802510f21edc03a800d087a001400380cb0fca085431780d90fc6013c5978033166a0d1c123811b105e14dc2cb8b37028a00f43848a1d0d9a044c00185910c0e132c2b480bf019a10cc174803080eb2cc400681c5087a06f40128033166a14dc2428b2d10f21edc0978471166e051432786cd0c5e132c088849d07c101a659686f1166d00360068b3107fa1baa006c02500662cd459880070b2e2cb405188790f6e04bc065800d07b61f9410a867b01b21b6c59b81370e1228742c8404f9662001c0494033800e025404f856b014600943db8b2d025e00cc027802501460122027c78b08860f3c1c78b370ca20fcc1c4862d143a1cf408c891f013901263db812f166e25740244033809e2cb4051802510f21edc0978033166e193c50e873d0d0a17bc55780e102e9013e5988005012a027c2b58b2d0146009443c87b70ca21a1c37c83950a4a121429b8443079e157c1f9807508622cdc2c2877900d20dd43cc846904e60b2402780eb0159027e59680a3004a21e43db812f0b2e2cdc024864f0c5a001c1e78709063e287404f859112ee25f4342865102b20f5c37c4025804a2cca03ac07507e5024e00283fd01520dfa024cb37165a1a1c049400f801e00441cb8150807f012401f40a381462cc2006c007001a004c06581e6814708e42c384850b7a057c21e83db0dd5026e14e86cd1061024e596862d0571022e0e1812681032b440bd406f83aa2cc2023c16d0de500d64a78b36802b2cc400a806f1675005600380d11af200d43468015057608f41018837167500d60198081165a00d4045848b0b962cbc6bc8615008e2bec58080930406026c3de8b368127001c16c80d1059e024a04dcd791af61e745638b4706ca096417d8a1305e2236c1094093847e0e7201acb2d0146024c59d80070a3a2cd422180d10382172c59786ef006a001c59a80d10b962cbc16c85d7167607041ca839702520c6404d4035825a001c30582dd0d8a116c2f48035017a03cc07c40a3800e0344040883b05d5024e59d8007025a03442e58b2f03821c3c6bd8d79044202044f489dd13c22cb4377823a81172cec04585cb165e001c16c80d101262cd42eb8b2d0632026e2e58b2f068e001c040851d106620ec412870f1af635e41108b370c9e050c01480ab04c5024e59685cb165e1c3c6bd8d790442026c50e8b368117024c007808a81372cdc32781df0d51024e0e080070116005c37b408b838200540038d7901a211c415d82030a75011e0238b36802b001c009801480df070459840479676011c59785cb1661011e5988047047e08f40eb81c105f614dc5984047966207042e7870f000e0b640408093142a022c0378b2d0c9e011c0968270812707040038081097e0344361842f1066210c09686c508b608ea045cc0301030204598407580c601d2040c081167502264a787088103172c597870f1af635e4110801d0112001c59b80810916022c11e823f08e2153a045c51d025a034459b82d903821b0c37187b702722cb450e864f0c2603141a38028810300cc002812d166a110c068809505b2070404083d3020e258c4b08397072a04a42db87b70a362cb40dd8297007e0fba044c089129e2cda044c5cb165e04b43878d7b1af208843848b2c810304b455b813305d5019e0028d9f19ba02c42aa806702e6172c05d40798c860b0a00ac00d002a0322037c2ed10860b1a023c13910f219fa01fc3f3004e1a6c320403b99ba02c42aa87d3027a11ec596879b0e4a1af43bb8cdd00dd00960128b3a806b2cdc327822f0da20f22019cb3b004b001c07d824105b203440128033166a0f3c2b584430e6602541708265024600fc40a403396622cdc4a780070a3a2cb459b8a1d0c9e00d4019803b165a2cdc50e80070c9e12d441c87b50f661cf43768aeb0dcd00ee5758146806b001c07d8b31096a000c019824105b22cb459b864f006a2cc435a40358bda287439e86070b2220fc411803508660d740b883430ad211f434a84bc806b026c2c888230c7d00ce003824105b2034409c86e31661009659b8025165a17b403d8079143a00cc0e08b308067001c0688b2d09be1bbc1a64025804a2cc400380fb08fa00d40688b2d096a14740e086ef0256141c2f187b7165a19bc59b862d143a1ca430086b1015608b407a40259662039c01d8b35000e03ec06882d91662070412086e30a3a236c1cb838507662cbc01280470102022c15b81fd014a04ec23880890fca09dc01980a28103236c01d8b35070a0ecc59788b11402001c07d8b310a3a2cb425a866f01a20b640e086ef077e090437182f5008e17f40fa892d0242) (ReplayFast.packedGroup 6 0x3d7c0284031807600c46a98b2d166e00a40038001004a21e459d8b31035a0b9401b8b35012a110c32780ff03c6076c05b8204807735446b381688063359c3cf8cdc805b359c0588cdc80472cdc0148025000e000459a80111aa22cbc2bb8023006e110c59d8b2d19ba21e423a8b311ace063429b8061005a168c0d08cc90d7e08741be803105160f44241402d80020094003816b050e0422015c029000e2cec1cb8b2d0c9e21e45978037166a110c38a8b31038a00b41be80bb0ede01b401588b7020e20c201bc0070002033c0658b3b1662008c1c040358052001c0008025091e2cd404a84450ee60d541a482e9007202240e1803e804f009c000800700361f4c09e808708f61db43cd8ddd002a147436e884c806314dc2e280af000100a60038001166608cc598861f1675009e14f8000803700946cf400d9cf60026598800700022cec28e801b16662cbc004838f0a7e0032011c08f000d00360008003000e057c59a80b5001a0bea00dcb3b0002055400d8b350012027a00dcb3b000e000c1c78055016a14fc35785d8802f1f0c1c34013826a002c05180a500b900460038047000100360e2808b0b89002e77c80039676001c000806f16661474598400196762cc4001800103960e5c29b82fa800700040018b31000e0034068830d00f9000e0038b3700022cb4068800b000604bc3db8613143a00f403488430d061ba40628070801b001c0098017047a0122001c003006a2cd2001cb3b000e0004006844301a21b14008860b0862003c00188db08b62cc40038b37000216dc04a844301a20b6409781c105962cb43db88790c5a193c054862f01fe14dc011801b000e000401882d90bda0ac41d5401b820a02e403d820a8023257459b400d801a257459b400d800e034432e400180022cbc0ea8b30800300045964005966e10642ab4003800e004400b83950b5900060038b330f6e04bc59b862d1d9a009c75c8003003600a46648b3b00de3be46ee8db31662359c01980050166019c6cf803b0972138c000800716622ccc00d8b3b00de0e3c05a81308003042c0488001070a0e347af800d008201da000c007166e287401e8b330a6e01bc05a8001000e01bc05a8537166e193c3db812f0c5a184c43c842d0d5e041c0e28037040e01a405e83e7107a208437486b3022d000617b85c50002049a020ccf519e61c4c1db400d800e3d7c733802519ba39ec599806f1df237746d980670ba203dc07886ad035e00342b2806b0099009e59b894f0c9e2ccc3db812f0c5a184c00d803d00b20c7c2f68981018e031405d400396661edc310868100060d5401e851a8007001c0978b330f6e006c31086830d02024c2bb802900f2010404a865108862cec17480430206009c04180c10136000c040848b05422cdc1a1877b01a6012c1b8814d023e089c02d4043800e006c59986211036010c04a844307e6001c59986210ca2006c0498095088600a41748103008a009c03c83ef00c60454069404396661edc09782ad166e00f40f6861280830234003802916662cec00d80950c421a04341865108861edc09782e908aa010431d80270086020403f846f0d8a06ec1d383ee811b2ccc59d87b706aa2cc441781908087001c06e857708ea145c0b2804b008a010a03ccb330f6e02a459b401b96662cd400d80790f6e04bc43c8b37129e287403440798d061a040648b3680373adc59a84a716662cec0378ef91bba04bc6d98b371d9a0e8c00d8b3516662cec0048b30803700940a28d9f116e04f40468053092a155413c876d00ea029415f810b003601e2046cb31014e0dca014cb3310f2123c3b7877110f21edc0978b37143a18b4327811d005101be0378b3080af3b34046805700b901ce03f807480c3001c59a833b09b218dc03084ce80df2cb4003806f0f6e04bc59d868710f201cc59b895d142e1474034406f80de2cba00fc44d000d006e00f801b067207ea042c0d50142043c07840519d7201443ae80f10aca021405f40038006027204dc003013501de001807680ff000c03f40c98006062a038c00300e1031e00182e28187000c24c40c180060d7a05fc1af001b108c28080e9001901ae0358e67071a118a052c0a5166d02ee59686e90e7902b66b380b2815704fc3ca8ddd02d2036a02dc12f0f6e18b402d40a990f21e62052c3a30f0d023659b8ecd0119028e048871101bd027e59781d4813b25ac4c28abc813725b44c58abc812f1b3414e40758d5a114403a405790a6015a046c08d012e0e8c42a40759e963d7c153807481333ae4766809081270014598408f966a0f340934089846a0ccc1ab405d8d46017203ac4fd00e9017627e805c80eb038c006405d81ca003201fc03f07dd016e4a78a1d01f900360068003013101660448b3680af030c59b405181ae023a021c445012a074a015cb2d143a183c080839080030004599805b00ba153c598400b8ada1bba000c007165a21e41ec87b7166e193c1e68b35025e3adc02b805900b6017400086c500a21ba459d800b018e03140608f5f0cce1fbc3ea82a709a6136426d85a3165a1a0459b86830cde33243438ef9143a07a4180804303d233743e9802b0f62071c59d8b3703163d2c1d18ecd0af62b5c6cf829f06a611ec5978d51166205f4004851d02a639ec0328ddd04f207c4351813501dd010e24c88210716)) (q (ReplayFast.packedGroup 4 0x4a007c00f19b90046001870f0b9e0162007c00f03aa2cc2007c00f143a2cb2007c003003607a46a880871bba2cbc4a7830101f2036c6b3879e800b003c0028b3a801f009400180010036001c5968b3b002233746a880871bba2cc45978a1d01d6253c18085e903d200f423a86cd012e03e402784d50b06162406d8cc90a5205f2002cb31000a11d42834005804a006c0068cdd1bba00446a8813f027a071c013872309c61eac73385d11e960a9c0058f5f071a015a001c00700022cec0018ddd0a3a2cc2001c01f0006172c598400380360024014801f0c3204fc6b38167165e00ec111847b00a61db400a8afb1602000c0038001006e2cec59a8b31025e02542218b37000a35ec6bc87970f3a173c387829b101a00ba002c0050c9e2cb2002c31f000a1b1445b8537001e0ec40c684f500be1abc1498482802b007400c8eb9166e3b340108279165a001c01480090016000400c801d166e00847668b3b1662057c59a8577002a1edc0978037012a110c75c88790e9a005c01e851b06aa00d417482bf020616640398475031a14dc36280610c060aba00fc0310036003400580091d72008c59b802d01b61d74019847b00a61db409a8085013201d4004800d00163ae409a8b31007e00940008007166a004459d801f007200aa01fc35b071a) (q (ReplayFast.packedGroup 2 0x399c14c8bef0e2a0e346b38f5f0746253c76680c7002228bc23780ab0dd2192c2a18077076a0c7a007c0030052003459b894f018500360028ad10005001659b8005000e0004598851d16750016598801b054e3d7c00780051d6e37747a581d51aa204fc09e81c7001a11ec1b9400d80120034001876d00ca) (ReplayFast.packedGroup 1 0x2cec23a8b310a6e1b24596812f000e00040068005003600a4004800b00062cbc1a38b37166214746ee8d51027e04f423a800f0a0e02b423d876d038e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400000a0000080400000000000040000a0084000000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400000a0000080400000000000040000a0084000000020000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400000a0000080400000000000040000a0084000000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 86, 91, 101, 103, 122, 174, 183, 205, 207, 230, 234, 243] 0x804400000a0000080400000000000040000a0084000000020000040000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

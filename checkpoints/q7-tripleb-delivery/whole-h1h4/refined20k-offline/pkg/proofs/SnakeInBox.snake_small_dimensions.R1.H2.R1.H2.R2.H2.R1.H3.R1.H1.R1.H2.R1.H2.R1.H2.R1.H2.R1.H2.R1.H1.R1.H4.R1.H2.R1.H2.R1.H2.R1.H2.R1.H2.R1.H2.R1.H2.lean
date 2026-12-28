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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8e31b86331656041c1d0c137027209aa1cec94d12a209a21cdcaeb166d0e662308b37137226ca1bfcb351326080c4cb437986f20df61e883cd04cd0dee04580fe86f30e14184437787ae0f541334375876e0ef413543739fca3fd2182c3051c550dc61828e2886df0c14713436d860a38921b5c3051c450a961528d4086d30a9469f4367854a34f21b2c2a51a750d8e1528d38856b0ad4699435f856a34c21aac2b51a5d0d4615a8d2c869f0ad469542bb857634521a6c2bb1a250d2e15d8d10868b0aec6874343857634321a0c00b1a090cd616e8cac86670b74655433185ba32a2195c2dd194d0ca615b8c8a857f0afc63d4327857e31e2161c2c318d90b8e1618c6a855f317417182af189d0c961718c4a86472ca43aa4321964a1d3a18ecb290be50c6e593835e86332b5c31987d0862f0df42854309887e10b2183c70f0e222d1a182ce1f0002388217fc9d7089210c2177c20b16610b4e0458080857b320c64280998c6a026459a42bb9a120a1468542b59a4e34a40c7c18f16610aae68b8b831a310a9e6a18d450387070c59842a59a6a0a2c69b40df8cfe037c599411d99ea33cc6638b7b199104360868cde8017002c6778cdf0546002c16d82dd19de047464e8cad197e002c16e82b719de04746788cd519ae331c6648cbb19560bbc64d42a399622de4659411d99be324c5b58c9480170bfc08e82dd195e0b6c65082d319220afc64082a7054a0aac15a82bb0546002c7f98ff11821002e0058c1e85470a8c61642bb857630da15ac2b518890aae1558c54854b0a9463242a7857a31ca08ec2dd05b60adc15f82c3198633146588cb3195a327464f8c93191a31ec636811d055e0a9c6268c4f189230f40938c3a823b317462b811c85ff0b7416d82b719b2336c6638cc905ce32fc6568c9f05df322c6418b6519090b9e6648cc719622dcc65942e385c630e413e8c3a85c70a9c61e42dd99460a2465242db856e0b4c64742b785b60b7415b82af054e317c6308c59189a313c6248c3d024a30ea16ec2c318dd0b6e15f8c7c85a70b4c16182bd18e10b4e15f8c7e8587319c0018c68857f31d41418c76857b0a9415b8c62854b0aac1528c5285570ad41558c42856b0aec15a8c3485770aec15e8ff11fde303a15ec00b18390aee1518c2a856f0a941578c50854b0aac1528c4085570ad41558c32856b0ad415b8fef1fda303215bc00b18350ad61518c28855f0a941538c3e854b0aac1528c3085570aac1578fed1fd6302a157c00b18310aae1518c26854f0a9461782a705563fa47f38c068557002c60a42a78546308a152c2a5054e3fac7f48c08854f002c60b42a5984a0a8e5938c2080172c8c609400980122f0c00542a180122f04005429580122efc005428f80122ef4005428d80122ecc005400780122e840054005800a2d5c003428b800a2d540034289800a2d4c0034003800a2d44003400180022d3c001428580022d34001428380022d2c001427d80022d24001427b96522c945a1426b964e2c8c5a04269964a2ca459f426796462c9c59e426580162c84004426180162c6c004425780162c64004424d80162c5c004424b80162c5400442499622002a11dcb0f0015088e549800a843f2a44005421b9452002a10bc8d1000d08164668006840723240034201918e001a0fec8c3000d07ce460800683db22fc00341e3913a000a0ecc8990005075644a800283a7224400541d1911e002a0e7c88900150736443800a83971dac00341c98ed2001a0dfc765000d06de3b18006836b1d8400341b38ebe001a0d8c75d000d06be3ad8006834b1ccc00141a38e62000a0d0c72f0005067e3948002833b199c003419b8cca001a0ccc663000d065e3308006832b197c00341938cba001a0c8c65b000d061632c80068303195c003417b8caa001a0bcc615000505de307800682eb183400341738c16001a0b7c609000d05a6303800682bb1814003415b8c06001a0acc601000d055e2ff800682ab17f400341538b96000a0a5c5c90005049e2e28002824b170c001411b800e17040024119800e16fc0024115800e16f40024113800e16ec00240fd800e16e400240f7800e16dc00240f3800616d400040f1800616cc00040ef800616c400040ed800616bc00040eb800616b400040e9800616ac00040e58b4a002206cc5a1001103362ca80088193164c00440bb8b22002205cc58f001102de2a58008816b11bc00440b386ea0012058c371000902be1b78004815b0db400240ab86d60012054c3690009029e1b38004814b0d9400240a3864e000203fc325000101f6191800080f70c840004079863a002203bc31b001101d618b800880e3068c002406f83420012036c19f000901ae0ce800480d3066c002406783320012032c1970009018e0ca800480c3064c002405f8322001202ec15b0001016e05d800480a702e4002404f816a0012025c0af000901260558004808f01fc000404580f6000201fc079000100d603b8000806701bc002403180da0012017c06b000900ae03480048053019c002402780c60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4746798cf519fe1c1c66f8ce3199a0b0c65880df19650a8e595813e818f18541988cdf054618dc30a80c70586333c65a832b0b9a0a9c19382e30be60c946238b5d189118de30a8b2b1992333406382c28547331c66682a30585031e65880c7196518d677185911dc907ae0f58b2e8c570e341c982668c47036c06b82668c3f11244f7842e89d72cac2f184ea8c37120413346198a122cea2f9c5f318b50cc61988ce688db11b47dc461788da3eda30ac33119d10a9e1538c868b9b173464b4613966a22c450189928c1f038411f820a84ef09cc5c282768c1b2cd422488b113350efe74783bf1d21082e14183d10415182e6e387f91b91182677189bf1dc9181e1be84430865181670282ab1c05180e6ea8dc7173e3722300ce8f126a3a422ffc42b16e210d22fec687108917de42c88468ba3063426845c78756157a280cb3b091214dc16e43c59252133c45e8b3686830ecc2e3827a86530374167421384262cc2189c18916610b9e5678ac9168d0b762848ba90a010b6e19e8577096d0af64dd89b7168d0aee55e894f16690ade32783c4856b14fc0d6850c85570c4c59842a584aa094c133410d880626fc59a410b88fa145c25b40e784fa1742005c2ab0bee0a9415a82bf1a4a0aec19482bd00160adc16d82dd1a0a33cc6838cb105ce042c6598cb119ea33cc6418c8501ce1a4c595410b9916327c0868cb119e6324c085410d995a326c6558cc119aa043467542bd857a32ec1a0811d19a10ca61a0811d06523354676800b1a0d17de0dc8d4e8557358c6b085f71aa20aac6a945f7857e34841af8369069b06e46a642bf869a17dc1988ced057e0ca466b45f79a060cc46738cdf1a0233d45be8cf286630afc6698cd105ce0b0e1578cb6857f0abc15e8cbc855f0cc42fb85fd057e0b0c2f982ae8bfb0a9c64445f78b9a32622f9cc5700b231622f8ce11000e384a2f2ce4b000a39322eece5911b6396a2ebcf1d08c23c7a2eacf8b0a363e3219acfd505423f5a199cfdd00123f7a194c2bd19820cd42e682db19390af619982bd054e0ca215ec5cd19350a9e64182bd1656025c64241b99a8606e46a182a716661dcc6a241b9965e35140dc8b3a8ba72cdc71e88bd1c7d173e23a83c88567371c1598dc88b9b324c1f58c948b9733cc67a871f0e3609ea107ce891d3a3a7c7478e911d062ebc73d420b811a0202030cb310416018410745c98bba1e2a2e3c8ab11fd17164ff89f9168d170e3fa87f30765170631687d08b7f2adc5fe8abe80b7016c0278270862f2cec29a83168b7b1e1459741c383861dcc59945bb8e0209ea2dcc235046e099a2dbc3a1007a040228ec86305d22cba288c5110a3a2d122dac1030212217c0208b2e8b671aec17681028b6308dc040405980b22cc22d7c4d909b609aa248c4930922099a2d6c993166916ae2b3847d0abd085e59b89b3042e26a214dc29b04d516a604a80fe84eb09c45b082748a37146c59d45a596561dec3be86bc8b4304cc13d80050741167e3908723168d167631386be8b371e643ca8b468b2f1e5c3ce8b4688db3ecc7da846d15b22cd22cacb3310f21edc425459390be211a2c8c9cf139209ea2c7c57707dd16364018b468aff26b459b457d876623e22bccd7f1b290a7e6e3829f1b9115d632187e88adf26cc5ea89ac8abb2cec24285350a8d154e4cd8b348aa32cec242854d8a6e151a246c9b317ae26c20cdcb2b091a066c35e4199965606640ca86bc858f0b1c5994419966208545c483ba8347068c20c41bf965e06bc0df87ea8a971dbc3a087388a93152459d452d928614b22a4c501176e14122a3c501167514be7cf828f1f41085e0c882168a5b1c14515452b861604ca294c27b1156266a293cb690259149655d8bef158113f62178bb1085513e67598ec889ef3cac1468f2c89db3efc276446588ca3f22276c4651f8d120e2418b3485932ccc1648b9b058913ae595885f0cde1b02274c1ed03e623d2271c917121223e2262c76f08a5130e5978785036e1e0a246c197091906fe0e481bf0f011236246827a835f06bc59744a18cd61872246c405040a23d2241c3f3174a0fd2202c197080911ce13d83b311aa228c47d446f851e11ba238cf7109ba3dca237c50f09aa14bc2a6446d9f6615e47da446b9202243c47c446991ee2fe447a446793962d1a232cfc3052a3f120d7c1af03621e0222ec7c30f8209a220ac9630829114e4248bef109d11064988a7911f1109e59b895d078a2bac0fe87e9036609ea20ec19d04f5102e4fa840a8833067c3c1441592c209a210ac2151661104e4978931168d104613d88ab11e9066e0cd83b304f6080c47a440f95c62b9c5a3440d89762e9425e440b9402281c59a83cf08591016101827a87fb2cdc4d88c011355085e10b827a87ab2cac42f83d486ff0dfc59a42c5858a2cca1f5c653166d0fa63db83c487cf23541f0c8a511ed0f5659589f50cfa1afa1e5c27b076622dc49443c9896e12fc03584d904d50f1e598818d0a6e0bba1c1c389070507f64d481fd135d0f1657587e287870a143d7873f0e710f060c684c8877b1e3c3ca83a88777083c59843b995f22b3c5418b0c876f2b5c56d83ee876724cc496827a8763178449988fa875f1b0c59543a993720ea21d6c445085a0eae1ec83db04cd0dfe1bf8997075326f413d43a58d8e2caa1c1c38304cd) (ReplayFast.packedGroup 6 0x1d3e43a885508a51d3601b80cf035600b23a1c251049e099a39dc87510a6199210cc219043a09aa39cc09507dd1cde2b3855e8e6b00e40e2802c8e671a04272445188a2280c59a4731872a0e5c133472f812a2cd2396ca2d145e09a2395c4130ff60eca394ca2d077322e433943178a2e2cec23a8316854327cc150886b07711c9e595810716c60402392c09102051c8e7a78f6686db3cfc789836c8e3b3ba477e471586d63b62389cebd1db11c4675e8ed28e1f3a5475546b39cd639fa2f8ce6b1d0917762f885dc8d4f37346f146a59b9a37a2351c5f71b6d1a7e6d18db68d33368c6de436386c636520dcc1b91ae11a5e6ab8d708d2706e46b546059aae35aa2f2c5d30d4e3baa2e9c36b0d4a3b521b5c36b0d463afa1b5c3510d3e3ab21a8c3270c0a3a5a193c3270bca3a02193c5d3064e0d441b58e348ba7174c73643278d160c9c34c8dfa8d171a2434b8de48d131a143498dce8d0b17dc3458db88bef17dc3448da48bef0d8c3428d9686c70d3c1b18d80869f06e41a78d6c85a70a0c009837705a506e61a181b91ab116de0e08b33035a071c2fb8b2e8a5b007400d8b2b018a16da146c9fd051a14b22a5c285145e1f042a545fb90d60a844ff8a8315be2c322fcc8830ea1175644185fa8b3328942fc452f960e1d621b9cb0510290c5658287a085e70c5417943498b320d22157c2af0d650b8e1578ce305c6175467d4343855e0d0c1b98ce488db14bc23645f38be611b2356c52f0d591c362f986ac8e0b3db47bf47039ede3df237dcf6d1ef91be67a38f5c8def3d1c7ad46f59e120dc2379cee11ded1bc676f8ef68ddf3b8477a46eb9dbe3bd2373ceb31d951b7675a8ec88db73a2c75046d19d1a3a82366ce8b1d451b1e7468ea28d8b0d9c73b43059bde0c12361cdf106091b066e28dd88d7f370c6ec46bd9b8a376a35ccd9d1b5d002e0058d8c8d6f002c6c546b399c60d0a157c6b3055e32e2359ccb5199d0cce7e6833286d33f2c199435f9f9a3f421a6cfcb1fa1031e0638d74864b031c6b9400b818e002c6bb42bf864a356a063c6b3069a0da41af80c7057e348a359c3251abd1ac61928d5c86673f3c19944659f821192236cfb108d91ab67d7846c8c2f3eb430b46a99f56185a297cf890a5d17ce7c3852e8baf3e142f945cd9f0617321b8cf1b06e10dbe78c836e89ef3c5c27b85d71e4913de27b8f328d4f3b44352cebb0d473aa434fce930c0b39f42f2c5d31cd10d9e71d836686cb38e41b243559c6e0d522eece3306a1174e1b585dd0bca38c42e98e408bcb179472745dd8bba3972182ce0106090d166ff8344865737f419545f19bf20c9a1b5c69906d617c46fb86051c0d17c62f88e148d33378434bcdcb0d2736d4345cda10d13364c342cd7d06c735a41a7c1b91aa90d0e67c82e2837317540dc8363069e346c67b8342837306e46a345d599c20dce65a8cca854f31241534335988e0a9a199c37306660cd47ed433386663f8a1b9c3730baa0cd47ec45d586663f82297c52f1f3a17547c9452f8a5e3e9a2f9c5f31f3617547c845f38a5e3e922e6c5cd1f3217547c745cd8a5e3e8a1b8c3710bae3ca21b8c4f71e6d0dbe1b785d71e4d0dbe27b8f3486db0db42eb8f2286db13dc798436786ce0db42e98e4886db179472b43678bba39921b2c36506ce174c72343678bca39521b2c5dd1cc50d561aa83650ba639121b2c5e51ca50d562ee8e6086a30d441aa85d31c850d562f28e5086a3177472f4305860a0d443028e0e86a317c470e434586e20d143028e0c868b17c470d432b86de0cac3028e0a865717c470c432786da0c9c3028e08864f17c470b4325864a0d9c0638d1f06a90c960dc8d4a85c70b8c1b28351068a3472171c1b91a910a9e19585cd054e0c9c17183250be519fe7ca85391f2d16c650f8b368b43193c1f586470b410aee2b4857b0aee0aea0c3c283014216c20afc285037a061c0af460d88862cd4568860c81030a0c044808088c311844e984308cf70a0c05f80a1010106ee14281bb0312057a2cecb2b0cea1672250c2830941169e5698a2d15710b7616e8b3a8a7714ec00484590b4d00c6018802702650b2e59586c1179e0e92163cb33058e2e4c16541a383462cba293c527026107f60fe8b3688a7114c59940bd851202f233bc78b165d0fbe1f78b348ce700044504671851e2a5a336c29515ed168e15085a28207040c595466b8d7e2caa334c6bd1655199e3608b2a8ccb212c5994663908e2cca330c2890cd1197e4cc8b348cbb26c459b465b93562cda32cc9b3166d195e4ca8b348647063c191432d80020cb232ac9971669184600186108ca70a345154651850a057a1f6c3ed16690fc61f88b3487e70fcc59a43f787ee2cd21fac3f5166909f61418080820f041c59540ff81fe2caa080c101165504160828b2a805b09f4016421184222cc2106c20d166101ce001807283d307a459741ef83de2cba0f8c1f1165d14262848b3a8a07140c59d45078a0e2cea282c505167519061428738863f001c18f450b8a162cea31fc787165d18f63c08b2e8c771e2459746398f062cba31bc2a1161918764d78b368c2b26a459b45e9909a2cca166c2cd16651396141861c89bf213c599434b90922cca198c84516650b0e00485a68547137c2728b448087010c2f48b2e818f0d2c0638cfd19ea33cc15180c719fa))) (q (q (ReplayFast.packedGroup 6 0x1e403a83ba907727f45028b468f970cfc35b86728caf2cd44608656857f179c6b38b31165e354c44482bf1ade360a19ac33510911bd619a87ca8be70cd42f9467f90761bd21b6c67f10760db22e6c3350b9913de41d84f68d63179c35845dd907217721aac83906a91a262f382a70d1237a21b2c83906c91b1641c86c4864b179c19249138bce0afa0dcc2a70bce06e2063c5e7018d0dae15388390bce0dac76943278bce20e415383268d47179c15386a28d0b179c15386848ba70a9c41c85e70ba50d4615385e710720d447554693854e179c349468b8bce0a9c345490f854e179c3448de286c7179c1538362869f179c153834e8687179c1538342823b179c153811c8bef179c15385f71b791ae600586b88e2b179c41c82a70e291c3619a870c88db0cd423646ad866a1ab22ebc3350bad1be633f86f88def19fc37b436f90760dba1b8c83b1e160dc2485c67f1e85242633f8f44916719d433c82688a67281431b433f91660cfc59a430f8b1214cc22f830f0585062e0c5865091e709ac2d7833b097123be59a826911de22942d648f1820a2d6408146558cae2fc432a48ef92ae256413448ed8a6e062417748eb818a04ba474cb2f0cee2f842de4215841a2e5410a48e7967614fc0e2854680732cac222803901fd0e1e6e382b11b910d761ae865887030e041c3826691cb2cd404a857707d9238e3db8aeb156d2386323857e858f2ccc16c82c691a72cd422184828e0f33d43838cf2908b2ccc3db8b330b2a21e45f2884491a32ccc0e082fd0599233e4348638919b0a9c2f38d6706c5232e50a89ea9193025404b85ac82032cac0808b610209220e4418b36918b2cc417e8893831a084a43ac57710e90efe1df8e831cce39ba432c4650d5213b446246b791aa2364134400b8bce1adc4498d65108e21940054893864a002a423c8891aa119fe59d8f3909163cea2f3cd1702e2346219ac67f16750a9e15388931656179c19a48399072211c59a483b9e1e3c3441d88c7940e2caa462cfd30665219615f80c6904b14d426441eb82da07aa3c5c0d10fc1112e225844f168905e667a813f19e5049e0bc812704d1080e4128b3483db27bc4324037840607b432c402d806e00b2321c6430f15230e59a88b30c6616b2460cbcf0aa522fe29b850c8943192425042c99666070418082c891770cdc45a420191f2080447b48b586b60cb20f9c20503e615fa457c0b3081209aa385c59b0c211c263858709168d1f7e1d987df04f5208e1d9882282a3054447f484d92662132450c5831689227e2c3855e813b0274041489d8a1e2d123ffc18f09a10b1659982fd0589064630a87ff0cb2064413d489b966e2bac3278614913311c47bc4875812a21d244bcf651ee922566bc822f1af5170e6e388011b9115d66b3860485c73b5c77642af8766170c2ba411d855e047417144a7894e134218fc0430bc603fa0a7c229029e0c7a449c33500860a9a448c3b30f39223e7378e82911b35e43c98d7a911721a418c4029820600a407f48899af208846bd419d833a2cda443c3a90adf15bc59b44cd899a2e9c2684885965e1d143c9863a910726f4322861c91033d4c7b24805900a09ea1a3cb3511662c8c1a3487f869a0da243bcd9f1b4d21d60b6826e90e315a42af486f9b8e20146e4486b82da12f20d9c7e903661f8a0cbc553032e16b2433c8a50ce52196459816e90c708f411f826690af027c05e484f8bda2492426c5e1150a1e72425ceb91d8121267af84710df63da47bc87ca908f38b419f8e2e8ff31fe459b483b9e1a114478748399c5a22cc717419d8c8e18740ce87e88f83135c3e048378cb2064430a48359162297a413c2df05aa2d12408caeb0c9e0adc0d987e88fe31fc44084825915623fc1028552904709ec1a088ab02a32f2447e414d829a0544135481f8c8209a240ec27b075222dc4da481583862cba408c7f7168d203e76d8ef08107020c13e480d9de23c12405cb3b071e1dda404cb3306020b160e082c4900f14d4285480380aa1d323ffcb37116e1964102892a8ff31fe41d4861c8ff70ecc13d88b712551fe659b8bd70c8e1e1a3f0c44308591f7e45688fa82d318e40b4863a8fbb29f41d847db9eae3da47bc47d988b617fa3eac10d04d51f2e38685d708ca1aa41a684ed06d11f0626a8b448f7f1fd413d430386062d123d8c431175610b23d7cda71b751e863cd863c8a07140c59d479d91f22fc447d47978c5213923c6cb3b0a6e1de23c5c7f50fd11e263fa86470fd11e1e59b83a904f622dc32c4399916e0e623c2c62509c91e0e0688443086105be47b816f11fd14a659a837f075218c429442b58a320ad23bbc77716751e062f18a7d11ed1dfe32584e48efb2cac50085e3165618cc434866a8ef32cec0e085468eef070429f85468eeb143c2854773927e24f45a340cf8196033c133425190b21d94428424f84a2093c398454d835a1532395c3b30ffe1caa3b6c33117ca19923b5c247048a1cc2073c5d901cd1da617e82ce8ecf154459847658ee21dbc13447638bb6039a3aec2670b721d723b0c1630ebf0624328475d82c6069c328475b838206b459788590386137a3acc5170a051d560e081ad165e070c2c94751847e08f4398409981322caa30dc385019e1cd2281c503172a142a23fc47f0c3516a659582e50b510be617c830d1689) (ReplayFast.packedGroup 6 0x5940af491993ea281c21a434395820d0c48c4ac1996232cc0694a5789ee3a1a3edca0b0fb521ae28c886a8f57110c06284308f5305b452b47078f521eac1344343868604743838cde95632cd4217842b140625942a94a3d837a07141d5445588aa10f4217483984d60cec1e445e7865637446f345e593aa3d4a1b7cab1156d0b3611982cc809f0fbc02783f6868b2cd43198ac0854f298c1b785e710720a9c2f28f028657298c195430594c61af46e083051baa1b146f586db068a13e427b86eb1d0e06ac74e86fb1d6228f437a45dd94c6177256dca6306891b0e53186c295b3298c182432794c60c9a1a8ca6306a112d62bb816d096a2ed425b4ad58ace11dc25f4ac1966a2b5c2d64ab197d22b024b3c95d12cd141e28c85068403146c28c82011557178c5974a9b965628042f1866a952f2b5c4a78aba952b1adc3ce46dd871e14fc2a4421d9cde3a2410786c71d621b7476286eb1db606ac77886fb1416087437a4a939606257455b4a9182d6136c25e4a8f8c123b3a43bcdd50c06182c43b4a8d8f6e2c045748abc95130ecc1a085e10f3923462bb826e8917122c59d42c5966623445b782c4950b35e43cd8d7a95032cdc45b89b90919250674789411d21215e0b488570c7529fe59d88071722157253dc677179218ea53ac8830f0d29ce42a8861168d0dfe1bf8b3494e3001413d499580ca134a1bfc99506fd0a6e047829a94df0fac3f3429d831a264a14bc29d052e2d12536c965156d29ae59882fd03820f1a533c7f70fcd298e6fa82e91be5031e0638d671add298633c80e6903f1cb440f4a5d879e1f8252dc17304f501de137807704e1296611a84890315295e04a82e504de2e6413643f5814a029c1fa40b3816602bc1fa497193de27dc4b880ad07dd0dee5958267019e0dea1abc35706590f062c383c0900f12144034a558d021a0c1344a538c4e1392521cb370c2a2fec32d49e593ca236c2164a3f83820b3a51ecec51ef228ee76d8f691de2282c4cb4a398cde21424e1ceed1dde1824767871088cf270c23348bd917a2cda518c09504dd25964b28b3694272ccc06e82c88d83371c1568dc8866321e419846bd8d821af46e38dc91b7e2e7c6d9495593de25544f541938cce064c335490985b2090416746f981a2034c33146f782ca06ea33fc67f0df10dc61b886f886ab0dc437b432b86560d52192c3251b0d031e0638d888df3242437c490b92123d621b3c36f1dd23c0a1b2c36510720d9c73c486d86ca39d227bc3651ce50dbe27b890a81c73c1c1b740e181c2038a176caef166d0ba61748b2f05da21b4595475185b21d4413749a781de269a4fccb2b02722664082476985b203440e0876891770e2c1e688ba926f253c4fc4739966a15dc39c458b8b0e162a476c301126d1db60de88ec8ec3070c3b3454d8a9a2cea39dc73b16651ca64b087288e9f1eac3148732834f069c3b047358e9e2cca1c4c3890e691d6659d83850eb117462c385d085a70034169438d871a284a016c05100591d7e244875e8cab195459a4215842a2cc2392c76d166519063d4873f0ede190218bc31716751a5e3588696825f1c94595409f813e04ba4f9c7a513e528ae2d88a1501ba10c2514cad71579289e5758abc944b121c24482669447177c47e4a1f89220cb2246c48d166d284e24388b494173c141b74a098bc623da4fdcb37129e2bac30e40e381c6099a4fccad70f4e259a4f9c62912bd10de22d843681bf08ac5a240d381a6037c595478191621e024f0c12f16be04c20d5c67f0ded00b606081ab005926ce4d98b370c122cd22eac5d51519277677689d592163c0427b49d390be0d2a4e8cd790b2e35ea118cd79046235ea3d9c7b50f6609a242bc1cb04f50a6e010801f00320a6c42b49b39dc6102477249b199ea33cc0a0451d966614741a5c34b17d6198a406cedb101a0dba4d7ce8f126a3a424d6c4c307651c767478baf1d210db638e836c935710fc59a49a996660cc45ed85e88f0b1e94326878491e323c459549a7873a1e5a4d2cee3115e3b924d1cdb30c1636ec6e848cf965e178c46749199656332448c47db8bae087648487da83eb00ec10e81f490af0e8442b429b85320a6a4d0c3cf0ad6157a054c4c9015213424afc95f0c9a13924cfc5770676173a151c13b027a0a8c1d0489d8a2a2272301cdd70c0636cc6dd499b8b8621bc13d441d83661fa420e857e8e5f025c1ea89ef0e5d266605f80c104cd265e4848f56932b18bc13d49938a6e13224c8c53709a12626347868d04d125fe59a833b12ad04ae0948b6d025525ee1f586148ebf06f43af497193ee27bc1f9494596661a3c4a2496f87d615fa4b4c7b712cf2bac5614957966a0fdc5b183f08b272ccc3b28592928b03b407489451665252643c87e28133216c319866a812f025c04c494590b21d94331403d807a04024a1cb3104222d7c10946918d222494478493f85ca09ba49ec2ed04dd24ee1f58130926f2ccc15587b70ed9249e4fb89ef07dd0f5659585e307a9249633e81391655012609680490251248e3008e98923f110c1e987b0840b23fc0b7820504f5162e2c58b3712ba2af22ddc6ff0b750ede1db833c80d309bc0348272923b04ec09e8b4482ff05840bf865085b7145c16d4919868605e248bc569113d23061be87e08bdf1a0c3b885ef0ec521262b583ee80eb)) (q (ReplayFast.packedGroup 6 0x28041a2457395f621742f4435f8ae62cf2199c35f06652f4e30e8bf70afd2f461f589e088530e5421482a5147d2f3e0aa88fc979b08e44d04147828e33d25e2cae1165b18c45964197832e08142a942fd9dda038a166cb3305fa0b325e1c5c30b952f060628436977f21b47434bbd9dde038a5d2c1c904f515962b28ba48fdb2f5c3f64bb999ea167c67943698f461efc3e8434d869a0da24b3cb0315a2259a5dace6f1347268c5a54099965628042ec809897672fdc4704bb1823a18125d7ce87175b3a7458e4bab9d9a1c425d4c3cf174f10fc21a4329854a0ca25d2c56312392dc66cf8da70d322dc258ccedd1de117162e28652961317c43008b6889db3dd427645dd9b3e1a143538b110bb9197e5e8865e94a726f432e490f822a03dc1bf46f78cea294a159cdc71b920acc58445e58bca3dd2361c90f1ea511ee1ec88b4847b11ec11e86f686cb1b0c1b24ad995b20d92362c6c30d89119656c86c486bf11941af434d88ca0d32373cb190dcd2db658c8ec6963b2c647624325864a2c72063c0c716392b6e6f68ada9637361458d4ab189fa2ac2198c33116652c560698b1495f327bc2d88a03140210c459580c48b6b0ba42da494d96da2cca0b1c23502c517f62fe8b32877325341dc4a338cfa2be2403c8071675080628b82008dbb1b7459d49a781d2269a348c67d0d222caa4cfc021003a267a3e5c0f101e61f2a45fc475035a146445f476984661da245dc48b14650bc617482f0874b0e94595447988f222ea2f7c8d90bdd1db63b68b30863722f418d432182e20c823edcedb0fb52e861e787aa973f27bc4654b49923a2d245a248eb923a23aa5cec247011209ba33dc0890cf52e6e044893c9293193c4a44b959de23b3476d4b93874204b25c7c0a10251061e04681868f2f19343cb4b8381ae021604d8084921f2e0c4ea45dd921e1772279c4f31ee11a2e0d58ef10d152e266ee8b4a970f1e8c4284b859ba21a925c1ceed16b33b3476b4689879e0c22195c6890655026604c8b2a859b2ccc16b82cc8c4f15e434c42e38bae173431341f185c6038a0f7c1f116b207ba15fc2bf16352e060d281d914a92c7e74d8b1e96ff0e844f04a63932e298a5bec60b1ba1185e67a814519e513b623685cd08ca185c1af84ed06652dee25f8b8109712de606484b8866329541984149915624b447e414799e6051c0a445fd90f217f25bac90b1ed10c7602c831c92a73a3c748894112a50ebe1d7866a9247248c58f4b739d062da217bc2f710c60b3a2b6c56d09ae12e25b8cb0f053e37425b7cdeb15b52db63d1885b0cc92dae6c18b1a82c7058c0c54b699d322c7a5b3c245048e099a020c043008223da5b2cec11dad177e50085de89e713cc7b94b638af236a25b0c5790d3d2d7e2e68b5d8c2e13b25adce711d052d5e4ea8e6f1dda3a0c5aaced716a73a6458f8ec096a30ac4002899a961f36a45874b4f800a172a587cdb3134636ec5874b4d9dae27725a5cde7065521962bc8da91b750216042827c8d17282c37d89971ed23de42eb8864829305245a240e181c20b3a27ac68b0bb913ce27984f504d5177e1d985de87130144060838896930bec0964b43923a14aa5a0c5b10ff52cfe134874f8c961d3a59ec4470b452ce62238b44935f26bc387c6b30e1d2cb64de8654965313f432a4b2782e219da592c1650ca11dce74787731d2129d659b8a1d14e92c8e59980dd10112c862dd82ca91c32cdc4de88e094a71ed452943af82ba0eba21dc457087610ba454c8a909fa0d12529c64d14a52c5633e8b1493e3252c3fc48a9940e27c421743b991520ee243fca01116223da313c46d0c2e21fa250c62709410ac66e382b11b91177e3ce85df06812c16144827a8f7305b43dc4ac1940223ba196c8bd0659254e49c827a90ff1194276887e8d531aa427647b98af62b4425b421d92a62c1410e4335960a242c19a42a792a61ee456082a6860b254c5828304919b1ee456088cc94c72c1419a46f5960a1bd2387c9530e1d1a2656087b90d111b9e4a986e689f3254c27c41b9958206e21b5c95315821ee4531836a8d472b043dc86a28d0b2b043dc86848ba7254c3dc8ac114c6174a349cac10d251a2e56087b90d15243e56087b9121d0d8e56087b906c50d3e560834e823b2b0408e45798f7215e22fbc7b9158217da35cc7b90d71002e3dc800b1b3a36c238ac9530f722b04531871488cb2c1423244ed960a13b258fc9531d5d2c763dc8d9a96371ee46cc4b1992a63ac258bc57b0ad22ae258ac45b085510d62168b7708691efe3f987be962705b42b484b686a3188c21543278f72254c56083270e1e1c741a84865960a1ab44324b11853e36ca587cdd31b3e1a7a586cad1012a2cd2585c7b915821a4c2bc884706c52c261548b448d4b1a9419548d182ca2342583c4ab095e0fba38ec71d1cf52c167dd82ed1f79254e7528b051d4a2cdc4a98ea6960b2cd41e98ea695ff37043014afd8b5e012422b845f0f810e961d78bc707492be6069845b09f90ac615882ad04d51ee66c78d910487090c3dc8b3295ef12fc5c284ba8bcb3d9477685e48fb73bc43ed4af5932e3da2085c33d02151a9e35385dc95e711f42b4886a95e3116c062842e95df116c062843295db2b0466f8179069d2ba659b857f17fe196a56fcb3b08fa1d624d5c96512ba253c4d5843295bb) (ReplayFast.packedGroup 6 0xe3c25483d907b615622c4ca010f0114ee2fc8a3689ab146c28544a9871e116c21580d7007e0e2c2ac44978f6625221efcb2b0cde217c26183de892b19bc66443e5904e0b3a1efcb2b10be2c8201fc38f007d0f7611a8adc817b023c05e439f84ce16e456e43619402178c23442f190be0bc21a9c85f14710d2653e85db12122a5201fc4750a7e302401f43478f6e289a186c18d13210be6143828104e90bce0e0850c80ab301c1338055078d0bc64598662852f089c135403f88ea00fc3ac407d93fe01f2138c9b7075217845f5426f93063ada107c7ad145107ce1b08346829f39bc1078e89163a1b1c76d86e70de61a2a07ac4d709aa136c3e0829705f209b4047814f04d5036605780a500fd00fe23a803f165628042f1833f0a7e30a4234407d95f62b3431b403f807e2cdc03e81f304de14fc285849d0a1e145429f8547037a015c03f818d00f626442ac89990b0616240508b4280fb00fc1cf8b37129e14fc06c805706161f6422d8c03025601f41f28347014203d2137c39f1606253c24588e283e72c0c59b8687142e255446f88dd08ba11d429f85470eee142c47385b70cc6127425684a903e601ec03f41f38ab216e45cd40d988ea00fc29f850b093a03620f6c589061a14ea06ccb37129e14fc06c8a1d113505be035826c81b322f403fc18d099d00fe1cf803f166e2bac3db8a93091614fc03f8ba30a1501fe59b839f15d61edc01f8a9309162c0c29f816f0a7e2cdc1cf8aeb0f6e00fc549848b185227bc03f894f16060cfc22d890311c203620b7cb2b10be19f43bc866281b3015c601833f13de240c06281ed11da04a460683eb05162ba452189db040901fe59b8aeb0f6e2a4c2458b030f1a17f201fcb37073e2bac3db807f152e122c01f839f166e01fc57587b7152e122c29f894f15ae151c0de850b0a361ddc43c88111292309c61b81a514aa2cac3ac849d03c630d442e403f8eb2116c1cf8b3715d61edc4a78a9709160cfc0b7853f08b6015c6018547037a142c28d88e7166e0cfc06287d90c3e230403e8559007e278406c83a111ea0a2c2f0865e82df2cac3be80d3115101fe0b7807e81eb303c1ee40d9818a14fc22d80571806242445e88e107660a2c48383a11276290a03fc07f08ea1d6203fc53f08b6015c601839f03e601fc2408495092e188c1a880f509fa10bc2a48347038206b46038353006a011c179826f00ee036417841f3873e0cfc29f8c2903e603d459585e3140211a207ac53f08b6015c6018b37129e1f640628af100fa0f941a3834907be0f74044803f008e27841d080f500d107ce254850a82df14fc2a481c110f230dc59584750a7e30a415a816f166e2bac3db88791022253c285849d095a12a461a85ff00fa15641418089008e24f435b8b371292063c0cf84cf02d222f4443416f862e21e429f8549038230dc59584750a7e15240de8b3715d61edc43c864f0fd220444a7850b093a12b42548c350a7e30a419f85ff00fa033c2ac861f0112011c0a8816f04e207cc4024c3790be19bc2294c35966e1edc5758949031e253c2d8889b117a133a619c94711e9217619f85ff00fa0f94067885c97b707045ed875a98630c2c1e349f38d1a27ca283c1ad0a0d225e7af8471112d30be3368b46985b070c2a44c2b83861b72614c51b0a15197e29483a90cbd309e3d188790eb52cfe1ce8b3e980f0714603406580ca01bc4a14c25831e0bba083c2e1020d308e3c882bc98430b8444e4c1f8ec218e20d3c245034d30762ba8c1b908e2daa60cc8730bd1305e7c085d6982b060c4c84beb8b3616f23f2c7e517d61f9a5bfc247010107b659b894b018a279c4ef81ed0cb2290c1d483eb05162dfa3ecc38f0fb10d861a4836088b311642174c1385d2217c07f4c11919a2c3a607c34907bd1c1e42c87070cc515d634b857516352e4e0308b92981b300c5c9479981861e62592c1bd048a06245924c0b917a1852601c0a501560ed213cc2e104f1259e3db872d12cd0a6614c8c029813070c2a345598a7e239c6038546873f12142ac8b2b073e19f4581838f0a7e151c3db8754971f07140de82670c462e3a1cfc4850ab22cac1c7833f0a7e151c2858a3d0a3610d4503839f0bc611a21a8c45b06a1301e0de8266980705ac13a4bff80aa186a2acc38f0a7e11f42ac8a3d0a8d15662b4847d0f6e15644f78b03071e0cfc29f87770a8e142c4738adf037a070c28d85150a1e03142fe845b1782015c21e88d711fe242403d8267048e157c2c085851691242602b845b126a0ed23ccc1c1060224222acc38f0a7e1e642ac8a3d0a8d1e661c785ff08b505de3cc859b02e605dc15e85c497fb1eb442c89389283253c59b409f826e027a49cc66317ba17a2366ce7b0db61b347478e9112823a1c49c84f713362fee6e88ada975f13dc5d7473d8ea61cf440f474981fa1d241b44099965619e404c4135923a2d1417d813497eb21cc3f54bf38c9e1fa25f8c863147d14e629c8b3a95db2cac6648aec97db3a743734be98d4e182c2ee4be78bba1a8c30586a697c722c447b490391ae240c47f4be19cf618043874bdb97be17a25ecc44508692e9e21e84570861176650085d908d10dfe5ec837e88f70df45d3438b871611ea5ecc8ab0cad2f5e3d38a9683d70b940f544c18a3205b42bb84c097ab266c59ec0030561217630f8196868b)))) (q (q (ReplayFast.packedGroup 6 0x3340698941006a2cdc1a38ad10af62bac4058ddd0a7e141c7c084711ebe116c02b8fa9007e07140de861f026222f41ac800913be18541f58047025500260e181bd038a033401a8b37068e2b447a58acd15d63ea4004413181a6116c30f81c315a23d2c5668b3715d63d7c02b800913ce277c42682770ff20fac145812b02620c4410382a3099d078e595850b019a1edc01a851b0a2e053c2df8aeb166d053e50085e303c622940a741e38cea217c3b288b3034218e20a7c1e311ed02f64c0898b130a054448889150919011e18880bc8013399c59b86091d9a05e466f811d1aa215d477c88c108aa2bc475b814f1696374458785c310de0acc4668a8900123324488885f008d09de59b8aeb121205444bc857f123627ea051c6dd0f6e033401f866f16560adc59b894f006a07040e1893905d20714069853f068e2bac327857b031a028c29f85b1113622f403f829d05f2127c28540a384ee09fc2dc82870146132213fc29900ae1b9444d861d117a26fc4b98979076a242414d891106ea054213bc1c5071a301c2dc8089010209fc13b42b7806a07040e1893910aa21845ee80cd12822cdc471834710220adc5758ac7034a0cc40ec856f113626dc1d48a210dc21b3c5a385e1128e1c2a1c5cb371d9a18240a74353834a0cc2066c7b7006a14fc1a9838b1656217c33e8c2d08fa1ddc33140c98956099a05ec12b13c20bec09e8139074205ac25b84b9113a13c406680c909de0e8405e826a89572d9c4cc8084888f22141dd443d8e8a0da21c5c53f0a9212ac01f847d037a071451e8bc1088e10f42b480c508b6015c29f838b16ce171c2c285810eea2d22156c16b055a09b2255c53f095607042a444ab806a0d4c61585fc86a714fc1a9854886530c041944353806a0d4a1ecc2ab18490d4e51e83530fb22caa1a9ca3d162a1d521a4c879170d0c8643c87b706a50c5e1708b44860713e437542938026005c14942f586220b0a149c4930ab101f6430807c8503033c2164271911a2a1413d421d90b21d2c31d41ed85ea0c0a09ac63106d1049e43982bc806b00d4595885f198e0f642fc89651f022c0c77c8bef16022bec1c7803f0a7e3d7c61586dd08ea0c5c45f81c5038206f426a8e671aa20df46ee85e314023adc59b8ecd098618e42548171024e337c57581351532068452386550aa618cc4528320826b0d0c35880c7001615d46d686bd08ca18242388fa915762a5c2bd8ad11b3e12e47a58da71b82180c5b784f7043a2d2c5b888cd19ea33cc4d881450b5d049e5958a010bc630dc27583df0db21b4c27483fc81f3244c5b58d671add00d601a847481eb1d9442b4047966e178c07c84c313c212a44b7403587b20e3c29f8547035a354448980c70016239c2fc81bd166e18241be8eb71d9a202c6ee850b09aa30244b28f8116063be45f78b0115f63ea47af803519be015c22d80c515e205e408e8455088a111c2ba8e671b5a1af423280f5154a2a642878471026a0e3c1ec8b0315f62c042fc89650a7e302426a8547035a239c0de8b37006a2bc45f780f515320df44058a470c1a184c5178a2d1376011c4108126808f07b41ec8b03071e00d45788afb16022fbc2fc853f09aa03d454c844511ce151c0de837d12ca184c04b8a2f0a162cdc22d80c5096212ac5228aa505d2216442a881904da24f432f8b99008e06cc2ac864d01460d2439641ed88a609c431d81cd184504d67a581ed018a116c02b853f026907b66d98dbf10ee2dbc27b821d16962c3c4668cc910be03e409682ab08a6354448980c7001604742ba8dad0d7a11943048ef91b6636fc43b8b6f09ee08745a58b0f119a332434d85e3165206fc2544127824e18e207ac38f15e2031422a88e70a7e151c0de837d1d6e3b3459b880b1bba142c7c08ef9088a399c22380c508b6015c7af81ad1aa2259429f850f08e203d409ac1ed06162d245c784d7014601fa07ac913018e002c66f811d0aea36b435e846502f218247d48db315d62f5c6df8abb1b3e21dc5688da716de3d2c6dd84f7043a2d2c5b88dd1119a0acc664831101f204b201ac759071e14fc2a385f9037a142c26a8b0317de2c0457d803505022a9454c852f01ea033c051807f053a126c24f8c2705f103d629f838f0a16151c40584550a1e07b428a818d0a7e0e3c6048c2710f2114c174805708b603d44c88583052604d2297cb371016252443c81a510221a2c45888a5117628d42978322864322ec29d832081eb136424d849f01e91a2e29f838f18121cd459b88791022116c062865f8c3e2ac415e83a90bc230ca140c3d9101614fc1c78c09006a1cd42fc8965166e2fbc5808afb15d6193c55d8ac7143a104c30a89fb122209e64b9868a806b0f641c785f90a7e151c0d6850b09aa30244b28b0317de2c0457d80d3105e208422a8281154a00d459b853f071e30244b28001014629540d281a1056e05a403f829d0936127c59b864f05f21fbc3f98a74806b156402380350cbe07b459b8a1d04f1197e59b82b71702197a140c38f0a7e259422d86e50dbe187c14088bd11350a0659b8aeb12122aec521861d12221a2a13ccb370c9e145452188bd00fe0a7424d849f0f820a0413c468b92f2054232fcb3710222bac254856e8bf311d41c7853f0a8e06f4581803f116a0d42294cad70a510f6658183d8895326ec13843d988fa) (q (ReplayFast.packedGroup 6 0x168a508cb37116e290a501cbd3166d27fe31a80030eed187e59b83a9116e252c30f4803870e1b0426047fb8e5a2b4c401409b8f121fea043c087013609f24edc57b0ace0d1a016c3970059270628d84aa933b12144d049998a320d2229ec5310a7a2d124cac457087210c24bcc3970651213e499884e92e70cec08683ec90cf2cec1c78a7e8deb1adc433469b9d823b7437981ab0df61a6c37a496f818a04024aac9d5128f2eac777446790e6119a3b1c38f11b10c6e19b835e83e71dc43b1407b80f607cc18d4941966e191c4de8aeb129e2ecc4fd493f831e06343f1493d87061b3a473cb2f0eca18e2165c2cb0326296a1c9cb3b0726239a49dcb3b0a6e1214284493980122cba48dcb3b0912151a48bca3d0aa123661e784e89127286429d4875966214dc44947358e6a23fa3cac2e510e91c2e5488ba30065039e46c80e68bef10fc2fb4325864a35e406389131aa635445cb8d7a832f11140cb44a989522cba0bbc79502ed10a6068870a87bf0f7c597437f966a28041bf42f7872e10a2168c2d105ed1e0611c891689df12143c0406f80de2cc21b1c36309dd053e0a78b2e85e30bc459945598ab22cea3a4c11b0e911ece46b88db08550d6650a87b2849b09341ac491598622cc214ec24705390a4e1498b3a92232ff459940a39296028a487cc37166524262478b248f2f25443cb4907965a2cd22b9c57316650d161a28b3492072f1459a48e18232243a46fc539150d200e55f8c011571020e05f80828fdb1fb43f54129855604a203eca8300f90f7624083dc86970d2c59943918722200a46ec939166519ee11b867a8def254437b474f92a21d3a230c2f308c11dde3bb8ee2918f0e145d44019803a006414b48bb8046007c14b42fb85f6174245acf4b14c503fe02180fe91530b9c55e48959676151c5c8850a910f038c7768eef10ef182475c871090c3301c2a847078e0e2cca42ec9c301c521561458634904f1d943834821867e11a2146c9c114220a3240cc4d31716133a402c73114b91ff61c786e88fb311f415a47d5926618423cdc79b0b7917de597885905e6110c59583f50bc622cc2fb88f88f6716c40628430898311d413585af067613023c0c58717991dde77289b30fa91dd60d68b2e8e7b2cd419e873887eb2cbc39f88ce83b7010c31c41d783b6075c07f412f826e04ba059c0b307ea133a1abcb350886022c1f7432f865e0d5a39acbc711f51c2e16c8bf084272cd42b583cf07dd07ae109802705dd07a659782e502da07ac5c681e88dd3110c57746e5827e1bf2370cb0312ba1b7e1a38c0511c51b663d68ad315751b4e59d81bd09260b72367cb3b0a2e1a9623e85028d47287c133469b9ef23da44cb8a0b0d172d6477944c98af615ac55f426d85560c0459987b71351018e4ca84c880bf017c136806d00c60852018c061077600c4135465f938a27345a3463b97ce2f0c353462f8c123ae2277c4ef1695187e59b8a15091909ce17082a904e5184e13585af182918364bd81328c073bbc4ea45f98086041202fc05f00ce08522fbc1930765173e1728a3084332cc410c826b0306250a2c1c8370765020e04d80828af32b4c3968ac28aeb022c478453b91ae2552297c8d71511149e3588b311ace35bc60e45079b4e370443b41ef965e14640b68219035a07ba278c633140226721fcc33d07f103ae075873c80df060c4a1806f099d07e66bc829703f20122277c3430d6235bc5b58da90bee2df409544eb8c46061a274c4431781135e43c8810896333d435141979406110c0cb44ab967614dc242861887731adc1dc447f9266288a22acb2f16622cec0d68519069107be0f78b2e88930224023441199be05e4349439f965628042ce438b88ea16bc4354375967611d411e87310f190d7e23f839e86b31ff43954349967611d429b85088663399c5f0432b965618bc02a42fb890a2cea179c449118d0ade2428992853b00341bb808d04f90a5e6bc8d7b1662225414b412987d61ba409442998f6e2ada143cb33047e0b1a0f5c1eb165d09fe1e78a6c84ef0b9c61741438b5e1f0402682fb028604b2103c38f1465078e4a78b36826333245958cdf02f21772095c3430d6235bc5b586050af22dc46cf868506562c4435240cd917a132205ec687069100fe53e8be280130e3c00440358eca2ff2004c0cd001200d401f8b3680ab2cac50085e30cd100fe56b894f068d00ce0b584db0971002629f8c2d00662cac42f80091536178c31782cb1402178c42f80350a7e11d401f851b0a2e146426185bd076605cc208403f85e60d2a019cd9f0d72015466f811d0d62031c6d586bd0012015c01a80cd11da116c062812d02720124279813b02f201fc59b894f19be04747d4803f0a7e3d7c23a8afd006636cc3db834715d636fc15d8ad10b9e12e47a58b7b0a2e05ac6a88e6704d615d41ac887712121b1405e8eb701463be44058ddd0cc62dbc42f84f7199230447c0880b17120e2a051c8d7173d01fe28a82eb06bd015623a8009006a202c422400988ea0022023c16d127d002606980a3001200ce22d8057061604a405080490a4e0f7429f803306b60152019c07f076a00cc2d740099b3e028c66f811d0d62031c6d58db31b7e1ae435e853f0a0e202c6a88ddd0aea369c43b8dbb16de0d940f1853f0a16145c73384f70dba145c28a850f0a36) (ReplayFast.packedGroup 6 0x23025f1cbb116c12f7e5d68aab17bb1c74741402796620704462802714d50f663f483d90fc9042e0b8874b0ace042a5edcb2f14fa1f425ebcb3b0e6215422d4cb2b088616a258dc47515ed0d0e1a18b1b1ace18125e9cb370c9e2e8a5e6cd671761288604a8a208f3717843cd4bc78d4e0a5c5b04bc58c4e179c4ac8bc3853e2d2a529c4430e7128c65b588470239283650689ed13d520965b088470d3d0b360d482cc86b7121c1ad88248c8b2cdc3228a52906b29f441a46d3967614dc36949d393a62cca4e5cb2f14fa28c21ebc3d71765087610e8b2e938f19b44e589c704f52ece2c382390d652e8e59b8a1d14852db66038a3d01ae10aa4e9c76513a528c62ed8a30969736cc5b04b1f96661a1c2ca4b1d9b762fea585c2ed0b0e1b621dcc3b904d12b065608b349497292c5288468823b047458d8d6717612bc66a88bb095b72ec45b148558d2e2d8c58f8d508d731ae442a4abf8d62233435e8b9f176506660e4819883732eac0dc4aab9d3e2c7254ace9f16d91b9e74f86e690db3a745b646c790da1b1a514c86d1d1113de27b86c692e713dc744495b9ba62b6a4accdd316950c961928dac80170c9400540c7818e36aa466c0c71b591ac6063800a8d33233434c469f919a1a7a34bc8cd1b510d0e1a1869684cb0d0c358411d823a1a5a12bc1c717b5092e12b824b04ca104c46b81508aeb00542ba493d92e62cd23ddc93d16751bd607986f481d71eec075419b83362cda4a3c517155505f60de817c923f251c59d40e184aa03823daca2916751e964ad8abe8f032b4454a412f825e2caa30fc11b0c3d1cce4ae891e8c9311dc3c0418781ae061a318c6470c6112864ac84a08433086459840a58c921ed4399407b814a01ea3cbc7a50f2d149e6ee83430d62031c2938af115b22dbc5858ba29197235c4654495892a337a5e0cb3b166211d43ac4a31965e21645184b0b9ace2cc466f817916152ede4b1878490ab1af442a4bb396de2b6242ac85515b12eae08e86b097532cd41be873c974736b46d48afe973f36cc3058aba95e3002c6d686bc94f7337c0bc81b88c7f18fc597477580121dd245ac94f166d1a163428be8901b3d2c37781ab101a22d252dc3eb05da280a0c3c3d1030d26f653d8b2e88a32cac2288102833301540cc8a5a8cd30e3c578419b937a0604501417b91f224cc1d9819b0afe06040bd8668853b004c14e49398b622782217c24f113d0ad62228385085d064615a893882b7056c0c8460d825a16c430643ad870a0eb25cdc6c113fd112600a800d16ce11225ccc07104e906560bd81950fd12aae28d8519155611a2493c8fb11f20cfc493471b8e3e1c6c4114b9790f62ca24e1c71313852e464468a85104514ae026852a971f02bc25b4b8d847221c25c5c00916692e264a78aeb0a49224e3438b03112505f60b0817d092619425bccbb716f2227222cc38f08b12e1e06e80d308a52e062de81710a3612da5bec5e917be137a4a3c519035a1862490c6610c123bb247fc51b0a2e23fa330ceb90e26251a164cb3301860b222bacb2b019e15d20adc15b124118c631887f5137a19825bdcb330cde21120c9cb2b0bc6064a5b9c1c3078d25be4b78b2a963f22245984a298a6e28a2184c013001a0df418446b38ad61506242855e88c72da458f871d0d650b0e231854105852dc63538b4f80322a145a8473d966a113439e4a33966628cc42d86628f7b258c36f40e1802a004c07044a18f7a12825a1ca0108fd25ee06b897b04f91f8e59c8003115d163e59a808d0b1d18fe3f1863e9673164459b4b2d967606b449d4b29849a2fd420944eb872a13ac398450d870a1432592c8b9166d08660d68023003e006c29b821893a72ccc33e89d281d32cbc07680e914fa176c473420f929e083a590c3a90cad00ee09c803b02112c565758bf29623122c2a64a93860210a250fcac7168d21562838b6e8f630bcc3d8412790f6049a368c8550eed123e5498ee2834f123c0d3428188860a02363c6c70da21c74743472b967614fc50f46058686181237ec64f143a1bf22c6c85b0c662b843a4424d926224bc126858d0e552c3e1ca839716cd0a461768290961b1cc42ff4b059ade2daa18dcb3506361ce257ec08b04f92bbe15189e08dcb2cac372810295d30a842094add88622e9c59c4abf942a22e430a4abb9b7e3752558c61716a12a9673d860116e50c863b2832094332a1450c46c98c661b224a4c5bb12912a663db8abe952b15ec58683ee9293216c5434291831e0a444a447d18fa22cba0adc15b1255157659d838f0ab9212e43c864f03651e4e304884a844308843c98b2e915b22b413d453980b214e41774a938cbe3b921f0ca0107c12a1e31683a494c72cbc3b28a4794fa1d2c4674a39936222345a78296845308a45a24a378c4a19aa3bfc9630efd28d63db894887eb2cbc3b783f48fa3178c31c43df877a308a1cfcb2b165e217c2f1839f14020d841f388ab0eca0f7a151c2a309c2139c48e41b7836e07243e84815912a20542a34a318e96239a01ac035166528a623a86188fc72f9431e421f9242087c4944051966207140288914830b1fac0c287e2944f2cec0e086dc8e6f0f3c39b4a23929e2cda510c443063d00fe2ed803e923f253c48f8b34936b191c4de89b4943f2cec31585469433223458282968b470a942af42df85be))) (q (q (ReplayFast.packedGroup 6 0x28040bd4973946e1ada4abcb3b0a6e1db4490c7310a911a6e75c869a8b93056459787650b912326261857c917f2cbc3a58bda91472cec3b68bd69093055c0aa817a90132d747c085cc8fc72cd419e856707dd12c666384b08a57007400d83a1018a14aa3e7c8d50e511f2e4ae89f487f315dc1fc46f58b5e2c6a364c8b515850efe5d683bf15550a7e14f85e68d6b367c5e246738b0a16045a246378c123b3c76b45c7952220e22e1c0951091154e1fb895707e22cac04b8a0710b619aa294c529166913c64d88296893f2e7c6cf850688a32cec29f8894874739bc4b9417b90b61b22078c2e502da14640d681f481db025c35a845081c7120c46982f314122caa057c731117d011e59b84f10cb22cac2d88a1515f21eac2a9403181c600c45fe8b371172258400080f1093e229437a817b008e0f6c2338b30808f2ff4071849f12820ecc59b8961117203c437a8a9f155222942b488d50e52121400080ed01e603142e185c70b622854230842b02a2232447f88fd11de1dac5978b131522010c57982e5008e02bc1d145c78c2a0fac5988b7f08cd05ee54f8b3712c22354595817b1455170e59b844306b212343fc892912ee2f3a24fc0e300622cdc45c896117fa000459a83cf15d6170c24f817b018a110c1ac861507d62dfc2338b30893f2ff401880e30b862cdc4b088b9166a13bc6078cdf17561ac46d983cf1d7215a46ee8b3311aa1ca47a58ecd0c02399c23884851ebe39ec33987cb12d2228c0198bbb0cc22c0c4ff8d511656331c77c8f81023a172c46686970d7a2bfc6dd846516de1b3452b84f9175a1bac76d81ab1de21bec50589971ed23de42eb846d069a2d742e688971ea627547768ed71d822da47418e6f134625646cf869e88cf24241ea417b83aa171c5958b3712c222e42778b330f6e2bac1e788d50002178c42f8b311212188c1ea849f048e02341f5897b0afe286c2308151088211fc0bd892d0766107454184668b8f2cbc28c8b2d1661170e59b896111722cd45998aeb079e15a446a8729090a000454f87cb00662eec3308b2f1656178c42f8b311212188c1ea858f053a023417983eb07e205ec2bf87e30a362b521eac73110c1038e0188bfd11aa2cdc3948f4b11722584766848501e2171c54f8aa30dea1f2c59a83cf09de19845dd8f81198e3ae43008e7b1bba399c2e18db31666135c66f8bab0d621afc23286db09f20a2c2388f5f165e354444680f9119a2aec5b78a57175a3b6c37980e30c0239ec7338db30b862eac4668abb16de295c5d686b10d7e119436d84f91db61bcc4468cc7051611c47af87cf1ace2ec45b189a31cde3a0c5b48ec11dae1a2c1aa86fb07aa3be450589971ed23de42eb846d069a2d742e688971ea6275477689c30eee0cc430b8be681c7367c6d38d671b762ec42f38b611cde1a9c1988b091d861a2c52980e28b8f00c45998bfd0b8e0cfc0ea88a5166e25844b48b0115f62cc459b896111722cd427787b715d6159c1e788d5090a000429b89091012247c311876b0e622cbc24f858f06ae02341f582f3165625ec1f8857f0366178c50789cd10e625e22e3c0311bba2ccc5fe88d5166e1ca47a588b912c23b343008e6708e212147af8e7b000219cc5548ab5155a3e045988d670a6e002c48f8b2f1aa2223448980f9119a1af423286db0ad224244908b31090a14dc48f8b2f0e8a21645608b31090a14dc48f8b2f10b21d1448485690516046c07e8b37072e1dac39885c70756161c3f98369012e188c5c1897b04fa286c23083eb02a215fc0d987e512620aac439818f036226f45f88509181a07ac4a3863704d62cac32f82bd12fd2b0648b855110c2205461486490b6e091c46789bd01a62cac0d881c914de0202490cd9f1b4e141c5b78a5717da20241cb876b0e620eac44f8db309ae170c6dd8cdf0bce188c5d88e6f093e2d8474183eb0d4e2da43d2833110da3be47618edb1dae1bcc77981ab14161bec4cb8f691ef2175c23689210699294e1aa86fa8cc3294c59a40e397623ae43008e6708e23d7c73d8b610d4e0cc4388866101c6265c7b48f790bae11b41a68b5d0b9a225c7a98367054e185c3bb497988822d1a490cb5d0b9a225c7a9892113a920264848b371172258400089170aa22184311849f07d618543d285b116d9127e12380ed01e203cc404418b849e126c24f818b0b8d202614e8b7f04fa2cac04b8ac0806300c4242800105b2202459889790f1928ae59a8b43164120260e08b308063121459885370ad21de41cb8b3103822cac59b8aeb17fa2354242800101ba0c0440483290f6e0ba45158b2f0bc6303401883e109862cd441683cf085e06fa607cb37143a226a515cb310a322cb2018cb31038214dc5958b3715d622e44b08bfd11aa178c60683e102f62cd417983cf1456226c2468615106e0fac1d9873512520cfc02c804f07ee04340184c0d8a360d22600c3eb05392ff656f8b3082bf003c3a1815e92932524595480996660374404457d832615f2404cb33054a20224fac9f5119517c673885f097eb21ec4a64bbb8a322c4a4e1c9c30cc1132e2658bbb099d2fce141872c8ac716042b185408ecf0d2c5f88766914f122c16e8537167505be038816e81ab035411f80848e53229c3944bf1838e2cc25f5c38517b11486290850c97d30e3c29a850a97cb258447140cb8196) (ReplayFast.packedGroup 6 0xe3c228400b9676002c0d685190691056e1078eb909f23ea4107880d02173ae45d64049802e00541c0847a806f170413d400b966e0aac02c8b2f0bc62cec0058b35140200dc415882902a61dbc2fd877d02f60e740e786d7018a04fc099812d07d616c423a89a70eb21d9435b84411172290c32e8249057900de59b800b166a28043198b2f0bc6216c56b894f0b5a229401b852902b221244de873f116500de5978745036e19da005cb3b06a239ec6b386ed1aa22ec459786011d9a2cdc0058bab1ade28c4192885b006e3ea43e58ef902163d2c024882f106220a46ee822f000605645428a53137a2d8c28d81711f023d7c23a84710eb2103473384db134a182c1828aeb02b508be59b8b3b006e042c02488311bba20a441787cb1df23ea41a88e7b1ace1bb46a88bb11d9a002c5d58d6f14620c94155805904763e0429b876d08ea30a43ac87311cce0a5459785e310b61d1433b81cd10f608ba14ac63515d6056c18a423b966e2cec01b8049105220bc33a8679165e178c42d83f50b7a085c45984150d6e073423a8aeb157a2adc56481d510f6104c3ac873482b7083c75c415796d22a52085cb2f10b622fc569882b02a61dbc57584151579012659b80370f963be459d83511cf6359c3768b2f0bc63b340058bab1ade28c419286bd0556216c02c80491056054c4168bf10ede37745758415041e2af455b8eb915a6122c3ac8e6708ca0eec08581590f9a303431e410b8c6a3e047d48b730475012659b80370f963be47d48b3b06a239ec6b386ed165e178c7668bab1ade28c4192800b0556216c02c88bf0a6e1db423a80490006055c0ac8a5302f626f428d8c0d18523ae40b88f810eb20704398840d1cce377426d89a50629012659d8475055601643b6853710b622fc59b80370f963be47d483511cf6359c3768d5117622cbc7668bab1ade28c4192800b10e621ec117863500920f341e88c0712ad01260858c0d18523e043ac804903821cc47338ddd062a3ae450089411045042e01b8b37176e0fd435b821710b62cbc2f185bd00b21bb46b38bab1ade28c47668d5117620d4473d8b3b10e621ec11784750f960aac14a88cf02e200dc59b8bb707ea1adc10b86ed1ace2eac6b78a311d9a35445d883511cf62cec439887b045e18d4575860b08e211d47af885b117e3d2c3e58ef91f522cbc2f18601064a002c0e08ddd0eb23e04733810b0302056c21a8eb909fe0c142068b6309ba27443e687c7138d0a5620c822b0eb20d244ab810b0302035c218859708be115c14a889c87772cbc2f18c0d15f10c5635e8465030e08ee5cf8aaa845f11d442d88bf0f963be47d48b2f0bc6359c00583250d7a1d1444684c30fe63e043ac867716c62a0c606888b1cce28ac57f81c11d721b146ee8aaa842f216c57d8acf0a6506064fe892f11f1056e59b879d129e2414480410b940e110c2be4049965e178c42d88db11ae140c21a851b140e110c1fa8972806f0f3c59d8351165e178c59b82ab10b60164352810b0a3629e453e847d0ace00c4281803701a619bc33c8675105222cc142873f0e6219dc2e4842f039a0c7443d8aeb0bea166418a8a8b11be01243a981c90fce0fac14e40498f3e089c117883905122d04024403796762cbc1a88031166e00dc5db8764806f2cec597835100622cdc42d803702b217ac4de873f176e09a201bc10b181a2cec085851b165e29f423e8503072a06f442d85e3166e1a943e58181155e2a74553823b02b62b7c2b38a8314f2188c01b8171096e103419f8217166e27f426e88730fe2271c41d42178776240447e403790b62cbc2f18b3b166e1a943e5810b03022abc54e8aa70476146c23e8503072a056c56f8a8314f20f3c33b81cd006e2cdc4fe846110761fc42e089c704f622dc10b40378776240447e803704f618b41b443bb80b216c44828ba1025223f43358405140506062db8c0c82b72cbc3a286770362072460681bd0b6e301c55383d70fca188c600410b96760d441fa810b116600c2085c10b00b20aac5978b3b17e20d4401887650506255a085cb3716761a9459785e310b6294c46784c30216056c50083a90f3a177c4a7817b08d624140c0415b965e178c59d86a506a2216c45f8031098617dc2b388cf021605c42de83cf00b22c245538aaf02b62cec59b87cb086a0e5423e8b2f0bc60aac02c83bb0eda188a1ddc43505560164218846108be115c48088fb067e12dc2a984ff09f62de411583ba82b7138c23588f9120a056a584c56708fa2cdc3e583cf0556216c55d85b70cc610b42188395072e168c15282cf01ca115c49d85370b0201d444e4af9965e1d1431e8221083106060c0865c920324042c147cb8cfa1f2a352c3cf165e178c46d8af907ea146c3524af991ae235446d885b0d6e22cc3128435140e110c3354af3966a253c2944351966e2cbc59d8009166a081c3e5838f0dba06f40e2837d08f20d423e5cb030f952b061c781909577034c06e8662945728ac31a42f58b0a117c17a47e3966a113404587e2877f2efc1df4ab5911a172a504ce6f141128e65b18a390d2d2aae5b784f714ae13e44068bad1d1e24d47484aa38ff22a0421e4a5382b205542de42299dc63b94368840707fe08a251bcb630c4d28ae3c8848e945305640aa863c8ddb337c3764a0994522f7a4fac745137925e61fa826882f7)) (q (ReplayFast.packedGroup 6 0x9ec0d88529103d03d659b8bc1155e240c5978a7d11620d840238ae10e9621641d883cb0a52046c556872901ea20d2061cb2f14fa1d2c0628b37166a0f3c22189e50186233c41e8aaf0f0a1ca453140c39606031459a8a5d072a0f3c22189e5166e011c5758aaf012a030c2c68647139e280a2c6cb35079e1e8c31e858c826b046409a41b5965e29f44588361008e2b843a58859018a2c0c3d18b37079e110c52e89e5072a0ec4575894f16022bec55689410ff220d431e843d14d206d43da8987165223fa31ecb370e522cbc42c874b01d229f40e38c07043a05a414183cb0362207a316c3850d9d186e7378aa51d8117d63b285ef0e0d17ae4a2882686231a1c43c87248587161418882c28bab2b94533431d95d625742bc4223925224ac18e85d50446237a2e4cb2f0bc21e820f2cd51165e0794542870f0b5b05e466f8be70f323772113c183044e250a2d3c64d0c2916862f687010df915c66d9860b163914c628d8508889f143c298850885bf14542b8844f05bd166628d8519119d14be19f84b887cb145c28d852e83db07b41f2458d960e1ed22bece671cf618045d7452f93de14ba2a9ccc90821152e0bc8cdf08222092299c7e3180d14867378aa48a3f16342ef43c780b20f1a289c87b0825143628b87b48a03301c280429596022fd20acc88d150a056208acb2b0cde045414a44fb90da2f7454a44a799ea1c7c67941e79cf62efc0f344998932129a1fece711d06248a1eac56915210e0e4298c1886f337244008dc683cb03dc07e895281872cd404a88d2808f011c59580c3167606b45978a23166a0794221809517e221643a581bd12ca031421a87ab0e6229f431c8043063e0414088825b15f907964ae8b3682ab2cd41d48520824b20d426e84750619011e0238b3701860cd459d81ad165e1d2c42c81c517e206f45958aeb0db20314092837d0fc21cc40748bf2824b2cbc42c81550e962b4c59a8a410c7204940f2433596762b4c3d68b030b6e2ae42d38a2f1311030e0618b3b00b224520f3c6011759030e0f080c310f2011c3d68b2b0bda2f2c59b84d715d6193c0f3878904f6025445b81fd14220ff44b2859111a508a6583834884231cb45c441dd81160e0a061c0471656030c0ee8b2b018a011c0bd8b3683bb2cbc59b8b3b0dc22e2c062845b071e13f20bdcaeb0e662cec0bd848b0db1030e6648265165629ec0ee88cd173e05e466f86b11b66182c35f804703c2354434b8dbb17f60d9459b86e1018a079c7668b2f012a110c77c8aeb0c1636cc6dd8bfb16761d2c42c8e7b1f52016429b80c315d62cbc3a5885915a6253c5c4820f151a122c57d86190a3603a439687970c52193415c40c39d720de4733860114fa03a43668a57145213e45d68edb0de60dec0618ddd134639bc7418b691d821a2c76b8a0b06e214dc7c083490a922c1c2878515066a0e5c1e8837d13aa255c0c48eed062208a4108437b8f5a1ef43fd43798c3614041bc42b9907a10f42548a0283cf2cbc59d874b10b22b4c59a8b890916229c29b85470c32236c074884d03cb14a439641e1967614dc23a891e83bb306c1a1415994e20a5a023cb2b008e07740628b3b0a6e05640238b3b090a1dac2a64159965e21643a58a7d01d228a40ac8b350ed629720acc485018a2cdc0ac8b3711622b8453e874b0aae1cb41dc8a5f0a9613743ff41dd87aa011c59581e114fa2cd43a5885916760ae459d8537090a0f5459a81e100b206b4596854d03ce07740f2894303120dea15cc0c504b61dac5108c1e81c32cec12982b903820c040708bd686f72cac22184fb072a0dea1eacb3703c227cc1ea80470da6091c3dd43d591ae27bc01f896683c32cbc59d8047035a1dac2a8415995c21d2c42c82830a520914402409b9096026a0aac15902aa23a20efcb031221054e29b84850a19052e3d186470fea0f62067c15302962142061c537165e21643d1883301860704180884105de018422385a1127d011e59b81e11676033c597874b14fa21640748a2903be22c457084850a6e14a402380cf15c2077c0f08b2f10b21d2c53e8a290a5203a4396404794be0ee426e8641031e1d4c2678991075222f417688b50aaa011a13ec3db0e62245a0f0cb3b0a6e121448f41df819e2cec59581df165e216453e874b001228a40748b3710b2110c1e78ae106b22bac018894f0ff21d240f0862907721d9407541e195d62b844a7872d0ff218a43a440cf9676121429b8b2b166a0f3c22187a3123e159c5978b3710b229f43a58095145203a41ea88d3160e0fbc018893b094a0cdc1ac81bd17e2301c067828304fa09a440f83eb01d6063c2678591117a0ff20efc1df03c10f5659d83cf09d107864ce8b3a83bf2cec29b8485112a0e54596851f0a2606b459584430b021614062891d11e2022c1ea81890ca2077c0f087268a5318a429089b906d1148631489510ca913a61c784e88a1b06b429044fb872e1d3221ec0fd023610f2271c477147a12de29b85170a1912c61d5864888f72cbc6a8888d17c511ae59d88db11aa1adc28187650e7e146c28c88ce880b2cec3ba86dc87af0f7427543bb871e13f21c0cbf1035a22fa1a8c6a10d2a12c2192c4631d810c566b78a30860b359c56d429582322522124cb63176900de3df803684770cfc2e1400b8f46002a117c38f0fb1073e0c3835e82f7) (ReplayFast.packedGroup 6 0x61c3988549038a2302110cb2f08ea3b8c77289b30da21ddc4e285af01fa05a42de816b0a36103206fc475161e268c39b8b630b0235e46bd823100fe037a061c0c309a108760ac8362841f19ec18d420d882a0d1a0e3c8790cde16820dcc139009a18320dbc7e7031e08320dac8590bc618cc1b0879d12da262c4998aa2834f031459a81370122278402588d282ff2cd40488a030812234a04dc84f013505a67718ee50c6a27342cd402d805a2cea0b1c1b916d5057e27c86ee82ab22e4020403f85e6111401f41538b6228545d041258c6a1e3c51541179cce148207acb0110fa1992067c9bd02d22e9203cc65f1405010650e8928805b07840168041165e03d4245802d019e2cbc3a5885901d2010459b87ad01ea1cb4314853714fa2b8403c8b2f0e962164074804101ea1cb41418397072a0d7a03ccc090a8e26f40b48079036e055207acb37129e1d2c5708b0b0249033e23e804101ea245c11c80ce81eb14dc2c3818d049e0e5c1ca80cf0756057c24c40cf8a6e0bec2c3855f0945030e1768c0b103101e622180c5008207140de837d00f213ac2164079966e257419a402d818600b40d68b37166a01e437080c50a6e03d402080c3166a06340168395019e0f44512875c819f010459a80cf091213aa067cb350082030c0d680ce81eb246c46040cf82c613aa061cb37166a01e457586e1088614dc07a8b37166a01e457580c501862cbc3a5885901d20dec56984430a6e0da4020818d072e033c1cb8041037a0df427540cf822e0f4c1be86d90e5a033c020818d0a6e2cbc53e874b018a250c52c82630442288431f40cf85fe2cbc53e874b018a29641318a21019e1f7a08bc395072e2cdc57580c5165e1d2c42c80e906f62b4c59a84430a6e0da43948041031a025453e818709d616e4512828514b205fc20a826904c602cc51083a10c72040c41e878481eb10d41e883d3079a301c18f86d8819f17244a140c3966e01e457586e1018a0e141c48beb00920c241e98c07114e1b6203cc3cf1766010659b807900820e3c3ba80c30aa2011a020cb37018601e4020804795d6083a020c041090a14dc48f4041965e21643a58a7d008e236c3b081690081011e03c862d165e29f445883b100832cdc5758079165e1d2c59b8ae10082216429480e901861e8c4a785788083110c1e780bd166e01e406180471162054c0d689c100822e840d380f4808303144f780a3008219f42d44047966e110c1e7835900f22b8406187a3165e21643a588b114fa03a40238b2f0e96216459b80e913e6259a023c8c70b120ec40238135079610f4575894f0c5215e203ccb37166a01e41c784430cd2236437040bd91b6235c21a40b790b21e8c60480bd0df2297203ccb350886030c3d18b37018a087411488db070a01e4023885b0702002c067837b079e270411d8799129901e659b80c3166a110c062821d0452236c08b8b3701862cd422180c5043a08a403c838511b60f3c05b81ad138208ec05b8b35043a03d45d0411786f61ef439489cb03c102de59b8b3508860f3c1ac821d016e030c062822911b61e6459788590e9629f429b87a3166e17a40e38aeb0e521e243b2864d036624fc0da40b7966e030c59a8443018a087411488db05722cdc0618b350886031410e8229070a01e440b88290556236c1e78117035a270411d80b6822f2cd410e8ba1165e29f43a58639008622fc1e780c508860254082811702221db45bf880485730dec3de87291396078211dcb350d3a1a8411d88f6845310d452e83d30dbd01e603c88db03c21e8c0618b37165e07cc392879906f501e603c81e0816f2cd410e80f5174101e659b80c311b62cbc0f9837b0f322cdc06188db165e21641a580790e522edc3b24079965e2164061834b0ede2cdc46d81f306f61e8c2db84ab166a110c1e78359018a08745d38ba1055614dc5758415012a15e4141864d100a228c30a8189022e22f44a18103056e02dc03c82eb0ce508760f08b2f10b21d2c07487a301862cdc10e868d0639087659a8b370dc20f3c22180c30f4616dc04a822882f704fc32940c39606030c1c78b37018a116c27e8b3500122cbc53f817a81871e8c59b80c315d6087454b8a2f145a2cdc4a78afb16022b4c57582b903c1087659b80c315a62bac0628537166a110c1b4821d03c10ae659788590e9629f407482690c9a1e5c31482b886d3236c4f2896507a20f342928c07063f122c2a3421d965e29f43a58b370e5208744678a63107a2eda10ecbc1165e21643a580e914fa2cd42218b3701862b4c5758537063e25941e883cd0a4a301c245872d0a8e142432687310312087459788590f4606cc4a1882b110908765018b2f14fa291425783b104390c7e59a8b2f012a29f43a588591606110c06287ab0fc20e54101822885ff03dc08c862106d108762c888e484072cbc0e38c070c72010c18f810504b6044404041b5879617244a141a78a3e21fc35586308187030c2428537123d03d622183cf018a069c402857502222dfa061c0c5018616c407a88db122e1eca07acbc11606030c2d88ba1166a22c45708b2f10b21d2c0748a7d090a031459b83b10a5204d45578aad0e5220d41dc86410eca137442b818f040626442aa82fe81872f0459788590e9603a453e87a3166e030c57081b5155e240c07a88db11aa1d84540821d02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x49639f87c5041900d642c85950d0200d2042c0c519be3ae401681e11aa211c459d84751ebe3e0477c8f4b0eb23b340ad8003003600640268085012a39ec0168b3b08ea1d6430081e11aa2244c66f811d119a2e7c6d9860b077e399c36286db09f23b340628b3715d6013c3d18443165e216423885371ebe3e0477c8f4b079e00c411d8ba105ea29744848ba71bba0e543b5880516de359c14182d30afa2ec43b283eb085e037c2f481ab1cde21ec37d8aa51d823b5c2068a0b15ea3de42eb846d069a2d7c44b8f5313ba27fc09287450fe62a0c10b820307b1056e73d802d167611d43ac860103c235444898cdf023a23345cf8db30c160efc73386c50db63b340628b3715d6013c2218b2f1f023be40ad802d0aee031459d84430a6e11d41e78ba114ba242417f8395072e1dac40280c906760b4c2e3826b0242047c27f806082b7056c2bb8ee313661ddc36885c700661784499851b067e0f8c05e88fa82b7056c52b824916dd0f4e733861a84c710bc76b81ab081a1bec50583ab15ea054e1998f7907a5013e5808afb009e054c12d84a284532cec29b822884b72b5c59b894f00062cec23a87590f46110c0f08b2f10b214dc0bf8aeb018a04e428f87450fe60c1404a83191306261c4c6896f0052280c021825b04c60fac234875f04161cc4614451f8ff20ea42d88bf717a215fa0a9cb3b0a6e054c114450d8356282c272c6fb15ea13461d58f7909570d341e9c5d70701054e59b8153143a013c00187a30886135c43c8aeb0c9e190c13d88b7012a196c0fe89c907a6120a0a9cb3b0a6e08a476680c519be3ae40278019000600b459d84750eb207846a884711ebe3e0477c8f4b010a15dc04a8b3715d6031459d87a3088607845978859079e00c4557815314ba24241f9876b100a16ac105828312f60fac52d8765116e16443df87450fce06c44de4125965e18d409289f4810b0214124cddd06ea0b64180823f147d021673d86011cce244c08e88cd07722e7c36286db09f22dbc2be842f03561bec1d5834d0702175c7bc8af51416103476b8ec11ace2a945d88248809f2cec23a875915f62c040f08b37009e02140bf84a3967614dc11442a78ba63bbc15343679dda0d9a24cc90b0e05125e4858f6a8913265c381447f932e3daa21ecedd1de510be76d86f0881b3b6c77943bf8d621afa1dcc6b10d790eae7d4870c87073ea435643819f521aa21bdc09709c90da617989d7086104d607b813486c71d9422a40cb90c22cea009c01301950cd6242842e844f089c59840f581ea2cca18fc7a307050a5614a8b32863b143459d431b835a2662184c11d14710c1642c843c83bf077c59942ff8b862cd217dc79b165d09865f48b3a8497098412540f3922e2cea075c0f301d50b365be8b32848b0b34599417d848a05f215cc1a30d31093e3d28b368443044c30f41e5877e079a0d1c3430d2d05fe3a78a1d129e1eb4597885909ae2bac43c864f055e28d432187e90fee20742f685e102ee18441838a790f3a068c35b4085967614dc1148b3b08ea02146ee878d06020e5c1ca8428810b39ec0168b3b08ea1d6430081e11aa2244c3588cdf023a233435e8e67173e1b1436d804f018a250459b8aeb1d9a05e456b860908862cbc29b8f811df22dbc52b8bed02fe013c0628941166e2bac56b8443005a2cec23a875903c22cbc42c83cf0ace054c5d08a5d13ca2e9c1cb8395010a18cc50081b5087a208c23f851b181a0cfc0de80c9079105fe7d48369101a21b45528e6f13461a5c6648a0117222d8c6b38bb0810b2cec1ca853705ea159c1e78475018a110c233829d012a1dac04281110e6e171c08185811841013e59d804f0ed22cec0f0804f166e2cbc42c88410382303441980dd03ca1eb4575864f0fd22cbc16c87c7144218e2027c04f167614dc114404f9bba2cdc01681e5009e3ea475c8afb16021eb459d84750eb218047338e7b03c2354448986b1165e216429b8f811df236cc26b860b15d621e432786bf055e1fa449f84650fee1b6c27c8ecd02fe20342be8b6f173e233407c83430f8e1f2454289d119920a3401b417f943a2cec23a89b30da2093c2d785ed102a236c1e2404f83c22cbc59d84750bde110c29b8031154e2abc1e7856702fe174421785af0a161274027417f892e193c0c7817f0b5e303c45e84ca83cb2cec23a81e51bba1e341808397072a10a20f2cb3b0a6e08a475c8e7b005a2cec23a87590c0207846a889130d62337c08e88cd0d7a399c23286db09f23b3459784711ebe3e0477c8f4b166e2e7c5b7857d057200b42388f5f1e963be459d84750eb207846a8891319be04744668b9f16de15f473d86010d621af473384650db613e40628ecd1db61bcc0d586fb15f62c0459788590a6e3e0459b8031079e0bd452e8ba703ca33242f18221167607846a8811d01be359c5d842219cde2a947608ed70d16282c4cb8f691ef2175c236834d16ba173444b8f5313aa3bb4110883d176e1d920f2cdb31aa2337c08e81791cf611c47af8697134639bc5528ec11dae1a2c50589971ed23de42eb846d069a2d742e688971ea6275477689c30da2359c0f242b99f52203434d86d1154a2a1473783051345093e59786d10bc2088211dcb3b08ea0704227878d072a0e5c16f80c50a6e0f3c2b382f501c2168c5d3858103d908a60628b3b07ba) (q (ReplayFast.packedGroup 6 0x2cd43d6895d119616dc47689db15d62854221847503fa2cd416f853705ea0f3c46b80c50886113c2a480e108420bdc2d581a705aa1604339891d11d6062c09683eb117a0134501806f04d60ffc4bf41fd966a0f3c42c87ad006a2c0c59d85b711da2cdc4ae89db08ea1d9c2f5893b08420e541cb8283012a069c13388a312e20fbc0c4804d095a184c2ab865083b7211c58241b5826e0244144810511e206d402189ac82c70474423816283771a440ed89f883172cd432c88370c1a06e40dd818a83db11dc59a83cf0a6612da0ddcb350122102424141b5812204dc2fc89268317016449483b3051609ac201897e82ff1c14268415b965e12a43a283df137904967a9849908fe22641d584aa823719d45db40df9dc63b941ff84071691033e23680b788e2122204ecf5308fd00d601a809d01be2cd459b8b3b03c22cbc42c85370f5a02dc01a809d166a2cdc4a781e1165e1d3c0678765164a303a067cb3b03c22cbc01a8b3502b61ed423a87590a6e152446d884d181a027406f8b01166e2b5c4a7890700fa1eb450e8859024a1e1c08d8745110a26f406788570ed221d43c7879105560af426f861d0cda09dc36584130b8902de0bb87b50a9202dc02341778382070c46e415b9602056c59d8035013a037c23a8587147a2e320adc1e1165e070c59b8035166a027456b8b8915d6193c43c8b2f00fa253c3d685ef143a216460789fb150222e44dd8b3f0e7e06944de87ef02ee1efa092caeb166d037e59b864f0f462cec0f08b2f166a287429b84750eb2037c3da854911b621344a78ad709ae2bac483881c81bf2cec23a875910f21e8c0f08b2f10b22cdc0e081c311ba15cc580817e815339ec30086da813b2cec01681e1165e00d459a800908ea1d643008e670a6e037c7668d511226337c08e88cd077205e473d8b370c123adc2388f5f1f023be47a58125167600b40f08b2f006a2cd400484750eb2180473380df1d9a35444898cdf023a23341dc81791cf62cdc3048eb708e23d7c7c08ef91e9607046ee84650db613e437581ab0df6027428d84ff129e2b5c48380a9167611d42c380f3171902a61d5834d0702175c7bc8af51416203c2be80a916dd04963da8549181a253c56b8907016e049436286db09f21bac0d586fb07560d341c085d71ef22bd4505880f0afa2dbc3b48ddc824b244c08e88cd015102de1cb853708ea161c0c585d081532bfc05b8cc9034502767af802d08e23be47a58b37006a2cd43048b3b08ea037c7668eb703c22cbc0048e7b0eb218047338d511226337c08e88cd077207046ee84650db613e437581ab0df606f40628f810a060e5439880a10a5602744a78ad7075602a4050830f1226337c08e88cd02f2031459a847515fe068c03f867b1992106c50088c315de2bda054c34d16de0e042be87da813b07140c6853708ea161c3a18a3d0152027430940df967611d406f8ddd0f1a0c041ca83970851037e01a8eb7167600b40f08b2f166a002473d8d511226337c08e88cd173e0ee423a87591cce1b1430086db09f205e459b860908e23d7c7c08ef91e962dbc2be894f15ae1bbc48381ab0df6037c7af802d08e23be47a58b37006a2cd43048eb71676078459780091cf635444898cdf023a23345cf83b908ea1d6473386c50c021b6c27c8b6f0afa1bbc0d586fb1f02253c56b890702f2049428d80b719922bb442a89a31cde2a947608b1914162bd47bc85d708da0d345af86c3112d04967668b3b037a00b423a85030e620e540e28f5f08e23be47a58b37006a2cd43048eb703c22cbc0048e7b1aa2244c66f811d119a2e7c1dc87591cce1b1430086db09f22dbc2be86ef03561bec7c08ad7129e05e44078a0b15ea3de42eb846d069a0e045af8a3d112e3d4c4ee8ed71d822a9473789a316ce068c0418cc90c662804461830515e6000c37a40df981a02dc6648aed10aa268c7378aa51d822c645058af51ef2175c236834d16be225c7a989dd1d9a3b5a05bcb370c661bdc23583050bbd00d659d8475006a11e459d838f0726004c2ac409b83fa09ea027c2fb04f500d61148035009e2cec3d1844303c22cbc42c853708ea2cdc0238adf079e2bac1ac809b10f2193c05b884b0bde190c46d80df03c22cbc3b781c3073a1ed4426881c81bf237411d409b805a00d40278b37008e2b7c3008b3b08860f3c1ac8e6715d636cc3048e7b03c235444898b2f08e214dc7af8f811df23d2c66f80c505ea08ec21a80bd174e04747668ddd119a2afc6b38b9f0db62ec45b780df14ae39bc5f6894f154a1bac43681ab101e1bec5058af51ef2175c236834d16be225c7a989dd1dae3b0c5f08125006a013c59b8047167600b40f0823b079e110c21a8b2f0f460e5c1ca85fb0ace216423a81bd09fe070c2f4887b04b6026a092c7b5181a21340da87f9199222342d6409b8192171a042c567079e0cd43b040419172226a01acb3b006a110c02883dd06fa083a01ac7a3166e02143278aeb10f21fa402781e1165e17bc020844303c22cbc59d853708ea159c1e78031016e0e541cb80350382037416f85a30f060a941a4844f0b0a16040f680b509060fdc04584ad03762012020c12510f22cdc26b8aeb055e193c49f8643143a2cbc42c8b3b0a6e11d402081c10f1a0c0460688db013614e44a185c90795010642c8595006a1b8c45c88d50081) (ReplayFast.packedGroup 6 0x2e044de427781ba116c27e426789f6096a131c45b0c4613f212dc42f0a1a07743c9880e80df1bbc4ee81ab00dd044e6cf8cc70c0a2d840898b2a84af2fec5e1895a84232b44108424b9ebe04ca124c3fd1d8108ee19f865684631cb4364406f9ea601ba115c4a71561033e30180ce83bf0ea41bf41259e962cdc76686090dd6203c76b81ab1416277409241138c76044c0ef422988ea15dc30286931aa226c430b85190b8d088e4588a7d06c1087e6cf803517362772107c617094e1b420cec6730d6501be24b849900dd03de08c80f7166e2bac20a8647033a2fdc20e420d8b961a7a067cf4b1ea6125c44c85d70702033c1a64209870a1a22101cb3507a2163a0ffceb903ba3b043008b6883fb3ae408b8ec10afa2cdc23887cb1df23b340f541ed8c2e0ac20f5cf5f1e96367c2178ed7035610f437d8a0b15ea3de417188971ea6277401a83791735077e6cf86a715621a120eececd085e3b5c21e850c83972bac0e541db95d62a5a0e5c94f157906ee575841506dd06d60da8ec083733d7c7a5847109c906d64d18116834f337c0bc82b883171364070417b851223ca0bbcb3715d6169a0adc3eb1405020e6bc8d7b04620a5c1158082826b3b5c09a4153917a1a8a09ac2fd02672bd47bc85d70dde27740d58f5309323d942764129860e09ea07ac1db068503865b084f110490246300886c81070fec2008b44809b1c441b340359d722cd44ee86031dc63b944d9871108062f1c198402d805a01344498034809b00d459b802d01ea2cec29b8475009a00b40628035166e28544a585d1078222f41858aeb091a06e44df829b0b5d01360168035166e03d401a802d166e27cc59d81e1165e002442c87a3012204a459d804d0a3600d459b802d0122028c33e81e1165e27cc0048859018a04cc01681e1165e00d446b8adf009a213459d8b3708ea1e8c04880a30d1e17ec4f7800910b2031450a894b03822fc412b84ff147a0c7c43d80e115ae2bac4b4803113121cfc0d289bd026a0f943f9879103961f9413b83eb125e2dfc0a882230106119a099c551082e109401889890eca0a1439f8bd70c7202240218105021e2dfa094c129010a00c43b24129805a0784597803511ae2b7c026884d1676146c29b8b3713e6002442c8a15129604a4026802d03c22cbc04885fb166e00d459d87a3014627bc0048859018a28544a581c117e2095c18f887b01c22b5c57589690062262439f81a5137a04d41f287f30f22072c3f2827707d624bc0bd813282532bac0188765088e1fe207acb03008d020e19f832c809b2cdc0168b3b03c22cbc01a84750f46024442c85fb0a6e28544a585090a1607040de8bf104ae28f42108731063e21ec07080f5009a082423a8537091a22f415b84cf0aae020c2d740f5818a04a44fd40e1965e056c53c82bc81232c0c01a408585560c042f4402d805a11d459d402d805a2cbc59d81ad0a3214dc30c402d805a11d459d402d805a216401a8b03010a202c58f4085810a11d459d408581c21eb401a8b03005a2cec0c5808516761da40704085810a15ec24d858b0619021601a88d7166e2574581802d10b21eb40bb830b031a14dc0f583c7142e2cd4221868703be1cec07a808502a624c410f83c5164a12742d78aeb0bea024432583ed0812280a0c5c53710b21eb401a8b0302ee18620a9c95d0542283420788a881c300d459b802d142e2cd44ae84430f5a2c0c42c8b1f15d6276c43c864f01c22cec12b86430a6e186428b851b11ae1de42128153067e0ec42134153966a02541f740e1891611dc471404f910a013a016cb3b166a00b407086dd038a06f41be412d8e7e26f2070cb3b005a13a459a402d805a2cd459d8537006a0f3421283d1180e1522016c02d16762cd42218051041d00b60168035166a2cec1e6842507a2301c29b8548805b2cec016853708ea1de41ca83971525022e766826280df0eac0a9402d9d7237740bc8cdf006a2cdc3e58cc902c6359c208885513462cec0378537005a11d407082dd1cce39bc5528ec10a922eac4668b9f16de079c73d86010a4e1b6c27c8db30842069c096808a82971bbc58c850c825b00d459b895d166a2c0c4ed8aeb1af200640ac82970b5e052c4bf80a703fe133a070cb3b006a2cdc3d6806f160603844ae834715922cd4221847510b206f45f88257063e21ec574812d006a235c4ec8151067e1982096c517076e077428140e19d72337c5d58179006a2cdc3e58cc902c623345cf8ddd16de359c20888551346079c73d86011606149c36d84f912ba01bc1a38ac90f5a00b46d98b3b08ea0a84465872513da1d6443d89d11cce39bc5528ec101171d647c08d6702f2337c75c8f4b1ebe11c40f08d5117ce0cc4389843d1d9a10bc3888355177a1392037c0e1167601bc01a803113120a14045801517ad022e01a803113122cd442c8b3712ba2c0c4ed88d7018a30343e58443079e1a343b28475096e06d429b873f050a2cd41e78035166e25740168b0313b61f2c2218859127607845eb89bd01160d5c11381bb095a23ca070c06f167603140e28b35037a0ddc01a803113b2262407083370cc1038601a87ad10b2095c43d81c5166a06f41bb8b0317e2070418f8b3712ba276c57588d703da301c1ab833f02a2092c574892f05ce2b0c0d2824704160fac2ea406f967600d45818b370062))) (q (q (ReplayFast.packedGroup 6 0x262c4c68969029e2a6a0adc99f0f6a07045f887551bba26a41368abb16de359c43d887314ae2fb40cc87b5037a178c50084750a06236c3988441053a0af40ad419985320d1c0a78ac7131e3d7c53c8bb9168e01541838719022e02440a58ec30e1e1a14138839903f1051e5958b2f10be178c500851b128e0b2c4c5814f1711038643981b281ab2cac59785e31402217c2ce851b128e0b2c47385bd11562634459882f0332067c3f640cf96022cac59785e31402217c2ce807d0a6e11d42a38619181a236c4a383e111ce060447c8441067e262c4c6897d06c605c412682a10972015426e81d3185d005659881e1002a2cda037cd9f198e35441a18da7165e2f141db811902b100567a58471002a377406a8ecd1d72399c66382651b3e0abc0638d510686141c3628b6f09ee13e4598837708ea2cd459587cb00de033c77c80e1038a06f41be81471f0215f47af82aa828f2cac597885f040e1ec41b040e19f023ae47338cc704ca367c15780c70686141c3628b6f09ee13e459a8b310a6e337c2388f4b16561b742a4857d072a0e5c21781cf035636cc00281171d823b5c21e8a0b09120eac1a683810bae3de423f8f5313ba3b8c772820f139204341a78bd5006903560678f811d72399c66382651b3e0abc0638d510686141c36280151bba2dbc27b84f916560ddc59a8577166214dc23a8cdf12120f3c2778db30f6e001406a80e10a3630a43b587311706171c30b834f03f9038675c8d51002a377459a84ef1b6600145958b3106ee033c3db80d5022e3b0459785e310be0f3c3e5899500ee331c1328d9f018e0d0c2838b6f1cce28244848ecd1f020abc36284f709f23be42bb847519be11c40a3876b0e6213fc5c185c70c2e03820a3cb2b165e178c5988377166a217c1e787cb019e265403b8bf109863ae46a880151bba13bc6d980050f6e035408b8ec1198e09946cf80c70686141c5b78e67141201bc7668f81055e1b1427b84f91df211d466f84710a06102c10085cb01c30d3c0f540d5840e0adc16a4077921215dc29b84750c32303436e8549089e2f5c28a80310ed60a0c046819d00ee239a067c06f16560ddc597885f166a2cc429b847501a62ddc06d80d7019e06f45f8873106fa30a41bf40cf96620ddc59a806f1656034c5bb80d7019e2cac597885f0a6e11d448483cf17ae1cc448c8bf118520cd2067cecd1f023ae47338cc704ca367c15780c71aa20d0c28386c5002a37745b784f709f21f2c77c853719be11c47a586dd0a9215f421183d7085e36cc0d580051ace045c1148ec11dae10f4505848907560d341c085d71ef2087c23f406f9d9a3e0475c8e67198e09946cf82af018e35441a185070d8a00546ee8b6f09ee13e459583770f963be4597885f0bc62cd42bb8b310a6e11d466f84711e96236c5fc8503185a151c614850f0a2a130c31c81c5037a05c41be80bd140e23d419f80330ada27fc37581ab00de2cd475c8e67198e09946cf82af018e35441a185070d8a37745b784f709f211c47a5862308f215f47af835717660aaa037c39308b6117c2be8147101e0c1c505811709123b0476b89dd1ea6125c44c889705c50056598847507762cd459583770f9603740e08c0d04ee3be46a88eb90a6e3e0430c8375089e14540068015047e183c1e8818701aa0e6c1688db304561edc03783eb06022cac597885f108621044198335127e0da408f82ee80df26540ce8d671b3e331c6a883431b4e36ec66f8b3101c215f476686011cce331c1328d9f055e031c6a883430a0e1b1473d86db09f22cbc66f84711e962cac08b806f019e3b8c772820f0e1e273c4e4810d02b20f02070c0e1023221bc1068b8487832f5427a43bb91b61e32106cd51198e2cac23d820c876f367c6638d510686369c5978b2b060e2ad45e2437796620dda1d2c5ed0fa90e760e08bf1121d0e4e46d88d7085506560ca83a486ff246419a437794262cea165cb2b1402146c4a384c30b7a22ac165412b90e6144a070cd51198e18146cf83431b4e36ec5978cdf02560064542815916a200840708b848257331c3028d9f0686369c6dd812a86df0c1c1e942ab885e337c6638b2b04b6045c28682ab060d0d5e7338cc704ca367c15780c70686141c3628ddd16de13dc75c84f91b6600146b38a090c0a10bc0d586fb06ad0d8629f838f1852205419a4357822e3b0476b843d14162bd47bc82e31eea3d9410fcf53006a0de410f433596562cbc2f188c880df079403740d587a20352196c5170de90c1e6cf8d510686369c59782b9069e0bde2f383871b3e2f142f382df90de056216ec7b70bf90b5659d87550db9038e19f80e282572d84095422b9b3e337c08e8da71b6636ec6638265018e141c5958bfb12b608ac34f41ed84ca367c0638cdf023a141c6d382dd17f607b41a740059b3e337c08e8da71b76331c16a85e712b2001415886170d3d0b766cf862704ad0b5608e8da7198e2cac6dd85e712b20de410642d386fa0fe203bc17100ed04d67608134856f2c0c22d83ba826b2c6409a412b99be331c5958b85045604aa157c0c7077101be737880f1d06282c5b48b6500dd0aae107880e84ef0e3c13b40cf9e963b3421781ab1d863b5c092843d1d72282c38880ce854b3d7c7a58ec31dae10f45058af51ef20b8c44b8f5313ba21dc3014097867e025c4c683f08543) (ReplayFast.packedGroup 6 0x216c59a81eb0c66280404c8ad700aa23bc0b9812c84031f3c53141fd966e19d45db41f9966207820f6c15111f20cfc28d8ad5098e18620f5cb3514022bca0efc5610b0215020e9cb2b125a0ecc2dd8a8682332cc459d8b22806f21a45428159023200da0cfcb2b033e01dc0e98867165e1df459b8937029e2cec28d838f100d074e03b819f16662cdc49b848b10162cc20cfcb3b166a01dc3d38b2b16622c8c10382d48337291c59741998e2625520cacb5908790646766842e80ef01dc59881e08317035c105415b96561bfc0ca414b81d609a20a3c38705bd05060b988ac826b367c6a88db30d3e2cbc5b885dc80ef2cec59880e3142611f45978b2b028200c41118b35079e1cdc1768135166e05140e180e316622cac5978a1304462cd41e7885f0bc601da0a2c7b7165e217c53e85e309861f445278a5114921d0452588b305e2281c50284df160202f44398735076209344e3841280ef242403b893b17ae10e42578202826b038c5988b2b165e04d41118b35079e03744ca8b2f04462cd4509885f0bc607041e7807682832cac597885f08fa29f42f1853f071e116c0c88c09166a1f441e78a51123211a209acb2b1662284c3e58b36824b077c59a41238eb211d459d4113877a0af2020cb37143a258402040e3800a2cc407140f788ea0b6a071cb3b08ea1d62070c7c312c62ada06ac43f06fa10ca00accc70029033e5098b3a80df0c6c59d400580de00140678b3103c221e45958b2f073e2cec28d84750a6e0e7430c40cf819e2cc40f0409b95d6105407b809a819f331c1328d9f018e35441a185071662001403780911bba2dbc7338b3b1656033c75c8397072a0abc36284f709f22cbc6b386051b4e2cd40e78b3b071e3e046d98dbb05ee07f2067cb31000a01bc5958b2f167614dc23a854710f20e72048cb3b08ea2cbc59a85771656289c1ba81c10f1a0eec14183d1011a183c6068091019e2cd430783d101ba2cac597885f0cde210419a83690245033e59b83eb165e08f42758a1d10f21edc0e38aeb0642204459c865b006207645f2409181c60fc2037cb3114262cea002cb3b166207840028b36802b0c1c4d8806e800b3e0459880d5019e1ed40e08bf101c20ddc00a8b31165e00240488eb7198e09946cf80c71aa20d0c2838b2b1f02035406787b5038237745b7857d037a07143e58ef90c12180473d8e67055e1b1436d84f908e23d2c2588db3000a045c7668f5f026903861bb801516622cbc00480911d6e331c1328d9f018e35441a185071bba2dbc2be80cf16561f2c77c8609129e180473d8e67055e1b1436d84f900fa217c66f84711e961edc471834b1352053c43d8f5f14f203841b7814a819f2cac1bb87cb1df20054304894f0c022cc459780091cf6399c66382651b3e0abc0638d510686141c36286db01223adc27c85e31402217c2ce847519be11c47a5851b128e0f9c473833f11561d940b882cb098619e40a785cb08ba2c5c15c84b909b228640f6857d019e0eec6ee8307022e359c76085dd16320cc450587130495033e4a7807d1656217c06785df15ce066c19540d596560ddc3e58ef91f02180400a8b31165e002473d8e67198e09946cf82af018e35441a185070d8a1b6c0488eb709f201f42f18a010a6e11d466f84711602044c1bb8b0116561f2c77c8f810c0200545988b2f001239ec7338cc704ca367c15780c71aa20d0c28386c50db6024475b84f90bc6280442f859d00fa11d466f84710a36143c28a894707ce239c19f88ab06c605c416584c301a6210c2e58ddd069e2dbc183857d022e3b0406788db01aa03cc09240d588e23d2c30486ef03562c64505848919be18046cf839308ae117c766812505660a942b486490e1e12e46d980d482271ed428581c1037a236c3988ddd08822dbc2be80e1060e045c760811307b60492089c0911d6e0ddc00a8b31165e00246638cdf03823774595807d1602178c50088db0882038418381171d8209946cf80c71aa20d0c2838b6f0afa1f2c77c86011cf6399c15786c50db613e423881251e962cac1bb87cb1df2180400a8b31165e002473d8e67198e09946cf82af018e35441a185070d8a1b6c0488eb709f218246ee8b6f0afa1bbc0d588db129e280466f84710c922a746d988e1000a2e447668117101e3b045058ed7091227747a9849711320b8c7ba872306da1c446b381130e1d038667a8cf3129e05040a287210b3e1bd415e8ac7047503560c586a6819f253c59585e31402110442681810bbe077c1958717143d024659b8b2b165e178c1bb80151402217c2ce8b310a6e11d40ad8bef01220f341e88c070c321524606839707ce073c1b180d481230ddc59587cb1df23e042bb8601002a2cc459780091cf6399c66382651b3e0abc0638d510686141c36286db0bc6280423a8cdf08e22bac06781c117e237745b78a5717da02442bb8aeb019e2fc40de8bef1602253c597807d00122cac2f18a0108ea13bc01880d50a06236c1ca87310ed61104311829d17060fac2e38a0300060ea407082bc8123051c4cf850311b60f5c0a48db31432001408b8091024a3b0c3878d670225056e59583770f963be400a8609129e3e043008b31165e002473d8e67198e09946cf82af018e35441a185070d8a1b6c03e885f19be11c47a587b715d6056c4a78b2b165e217c500851b128e)) (q (ReplayFast.packedGroup 6 0x1814597866f19be0c2457f8f5f008e3ae459a80d71e963be40958679166214dc23a8b2f0bc62cdc42d81c1012e20fc01388c507ea18e42de84c305f622cc20a8171044e11cc4ed817a825737745b78ecd0c0239ec7338cc704ca03d446683b91aa218145978b2b06122bfc36286db09f211c42be81910a1a203c7718ee5041e273c0958132837715c42be81dd1d82045c4d18ddd10620eec04b8789037e0fd41d988b30376075447d412b9bba061c1ba409982e600dc046800516622cdc023853708ea2bac5958b2f0bc61eb442d8bb70eaa0264606896111aa2f940ea8217068e1cd45648547072e06bc0958789037e0eca0d7c001166a2cc40e74077885e01dc2868609101d055642d8b2f0bc630341fa826908e61fcc0d787ee81bb2cac59b8b2f01ba17bc2f1866f10b614dc23a854918521d6c1fa84c3001609a435b81d302a9037629b8c2c81af0804598817303fa2cd406e82b70dba035c23c8c0681bb05cc0468005165607f4598838f08b62cd406e8b2f0a7e1eb40ff420183c22cc20ffcc2d146507f6598800908a9037606e84fc83db22c40fc81ed0dee084206dc38f0a6a036c44a8b35091607e65688b8883e73b3459b8aa504cd07b624585310bb102360468b2f1662078206dc45b071e14d427e889501ae036c51241999dae0662046c08d16620782046cb37165605cc04682010cea2eda046cb2b04463ae401b8b371ace331c6a886051d9a099459880f5119a0ee4733808d1bba119477c8d9f0a0e2dbc27b84f903e62cac1118b31011a2cd40b98b370f9e14dc2f7845d03da01440c38a2510f20e742a3839506bd07ce66f8015141207cc1118b35166229f42f181b483e7045c7608ed71f0206647af817f9d72045c76081950322282c1b8817e83333ae46638b2b13ba06647718ee51366083c198810d052e1a120dac45b071e13f406b80db144a15641e681b5123220820f6cb37143a19bc42f84d7038e21e432784c5013507ae1ee8920811b2cc406e8301147e0b5c595817316622cdc3e781c104462cd453e885f0bc60dd43da828307a2023458381eb11cd046e08d820083d7281c52541df980a2af20dac3cd071905fe238817e836318045d6417f96ea05fa0cfc309036905ce5988b3b164501de75c8e6f141201da099ca57175a064412d850d16d2203c74189b3043a39ba08cc889165d021e4ee862f033101de74181fe80eb1df422a4037810e01dc08c8b3100ea2cac42d803702662cec29b8bef155a00c40fe891f165e178c3a28765098619dc04b84d50362236c1e182691166298400584de826701d403b8b2b0a8a2cec36e891f04c22fc459787450b31021e23e8b3a80eb01dc08c8b3b166e11f4595885b033e066c39b8587006e2cec23e80771656046442d8b37033e066c39b8585079e077c5db817300622c0c77c8aad17de2a740998b3103c22cbc0f58a0700ea20cc00588791bba039c66f82850e7e190421a87310fa6035c2e0808680eb2cc40f08b2f0eca14dc5f7847d10b6137c5c3875b0f1a025c1b487b5072a0e5c1fa8457113a0ca4073805900e907ae59d81730062046403b8037166e067c5958bb71662078459787650bc614dc23e885b03361cdc5818ef917de04cc0c983b303d620cc00588791bba039c66f828507ea13541ca8623010d07ae26f875b077607b20cfcb3b006e046403b8b3708fa2cac33a883d033e0f3c2b3889f006e046403b8b3b166e2fbc4178b2b0cea20f40b980311166067c3378cdf108637740698b031df22a9c0998789010f39ec3008e6700ee182c66382651b660efc23286db1d9a159c1e78471050a3d7c7c08f4b08fa04645958b311ace14dc0f080f5165e35441fa88cd0c0a146c26a8b9f06121cc45b789a3010e295c737811702b22fb427d819103561bec152833117ce185c2e3419f80aa07845984173967600dc08c8077166e2cac0cf8207176e05cc598419f967611f408c8b3515822cc20cdcb2b166a07ac3198a01075d05ce5958207071e2fbc581847d045e14fc36e8293165e13543ad83f50016098c00080e682672cc4595807702322cec099803103c207f453141339656219c2ae8bf10335046659d8b231661025e0e08c0c806f2cac0fc80770232067c598803716762cbc3a28b370bc61eb442d81fd090a14dc01880990eca239c45989bd181a30a414281b1039228f4398864106322aa45598b3513b6227c537818a806f01dc08c8b3703f22cbc0cf8b2b167612140fe80310eca015439b858700ee04643d68b2b166207f40fc8b2f033e2cec59b80310eca121404c88b307ea30340e089a90a6e30a446d885b0e7e26f453c80550ace0f3c2f18aeb006e2a7c5508acf1592190418f887b0fae0b9c209883b1406271447e821b012e169201bc19f0c0239ec7338cc704ca07e46a88343119a0ee403b8b9f0d8a1b6c5978d670c0a2cac08c8b3103fa2cec59b820100620c8466f83090ae2295c5f6860b1b661d9402a8ecd079e1eb442d8abb08e23d2c29b84850f963be44598f5f050a0fd439f8f81181a2a0c53c8c290382236c3988ddd13520c7c04389a310f6123c01b8e6f022e1bac27d81ab101e1bec50582a502660cc476b8be70d4e3b0467a8cf306a21c6c75c40e78eca039c134412d8eca09a435b8a6081332cbc2c982510b6e0eec0058c0d03e625e202acb2f1656) (ReplayFast.packedGroup 6 0x16400a885b000a11d403a88db009e152433a862500ba0714335837d004d01d659d8005001611d4598853700ea30a41cb83950b7101d659d805508ea2cc429b8b2b00b200541fa8b2f0bc62cec005885b000a097c12e8237046a1cc42a48c2d0a060714603837d00020cdc2fb88b305960fba02acb3103c1013e46d86b70a06146c1fa40458eca0152005c00b1675009e50380bc80172cac59b8059008a0014013855b002a2cc429b8031001622cc0278b3103c1013e1fa876b1851002e29b855b10b6090c5db800b058209541298bd680170c6c597876509be002c07383f50ed61352013cb3b1662009c597831a804f01143008e7b1cce00543058cc704ca36cc1df8b311ace03d4466849f0d8a1b6c59d8077011637745b78a5717da023402286011cf6399c00a860b198e09946d983bf1662359c07a88cd093e1b1436d808b1bba2dbc52b8bed1656016459b8b3b00ee046c7a58d510c0a1f2c77c8075052a3e0475c857d032206ac0278afb004e268c08b8ec1032a282c0dc408d802a2cdc02c8b2b02363d2c6a884711ebe011400a8cc70c0a2cac02c866f19be0c244d18e671cde2cdc7c087cb1df207ca013cb3700b200540028243198e2cac5b18309004e35e46bd8cdf051a165c43c87f71629013e6ee8b2b166e016402287cb1df200546638b7b009e337c0cf408b9662001459d84750a6e1de41cb839510c501de598831a80b3033c598404580b20114597807716760024598407780ee00141208b3280ef011459d81fd002a00141218045166e076c2458b3110162cca02cc04500b210145984059967601645988045002a0014121838f1622076c59b405996662cc40d4853f000a0954129862b0a0a1462022c0451675013e7af847101150116598845b009e0e3c59a800509fa011436e8479180d013e5958b370f962ccc5138b30802b005459b40378d6a22241834015965600dc3e58b3b1662001400a876b01c62cac242804f166214dc00a8485000a1dac123803701c62cac1e780cb112a140c40a8001165e146c2f1885f098623a43e88741116610d450384690cce064c0a0404f966a088c2a68b2e802b2cc40f0803701c62cbc0028b3b15d6013c46d8397072a16e402c8f5f0029013e01b8b311656013c5978b3b0a6e038c1118b350f9e00145758c2d0a92051402e81c506f9016653e8b2b10be178c00282430cde21e40e3815b10961f7a00ac04f1bba359c6638d510c0a337c00a8b2b01c601645978e671b3e2cc413280f51cf6031c2838b6f14ae088c75c81b11f023ae402c81171d82180473d8cc704ca367c1578e67009e377423286db018e2cc407a850716de295c5f68ef91d9a06640bf4059966200dc0718b2b0a8a01dc02c8b3a80ef2cd459d877503d901665988b2b01c600dc06d8b2f0bc629f459d81b4809f0014598823f06e9011e0ef8ab6806f2cc40028b33047e0dd2002cb3b165605cc00287cb166d0016598800503c1009e6638b2b06122d8c66f811504e10016046800502e62cc45958cc704ca359c07a88cd0772035c3008e7b1cce009c7c0804f0cea210c0238ddd15fe11945b786db14ae2fb403b8b3102e6013c013883d00a202447af8b3101ae18047338e7b198e09946b380f5119a2cac0b9804f0cea011c57f8027108637745b78a570772119436d8bed0cde337c01b8f81011a11c459b8f4b1df23ae42be8ecd00b101de4d18f5f1cce035c73d8a571cde045c27d808d08e22cdc01b8f4b1df23b3403b4091965605cc33a8537011a11d45978005166e00dc3d68ad70c66076c182814f00aa30a41ca81ce80b306442868d51165e331c595880f1dc63b9410789cf0265013e5978cc704ca2cc46b380f5119a02340028b3701ae2cac5db877d1d72013c24f804700b215c42be4059811a00145988b37165600dc5db8047165e1df475c80d70c0239ec7338cc704ca359c07a88cd0772013c24f86c50db613e40138f8108e22bac7a58ef9032206ac02c8b2f011a001401b81731f022bec58084751656178c59b87ad10b63be441988410776025c0df81810b7a05a4766880f141606e202ccddd1346045c7608f5f03b9011e046800502e62cc459b8aeb1ace331c6a88605165e099407a87ad16560c245b18cdf150a04542f788790c9e011a027cb2f011a00143be8b3502e62cdc5958bb701ae1eb402780591ace331c6a88605165e099459880f5119a2cac57f830919be0f740c3873101b901665b78ddd00a22cbc04680050efa05cc5988b3716562edc535809700b20fd40d7812c809f02340028b2f0efa3ae406b86011cf6024436d84f9009d02466b38cc71aa218145978265166203d446683b902e6399c595846506ca377457f83090122337a027cf5f1d9a3be401b808d1e9605cc0138f8108e22cbc002877d1d72035c2be81910a1a2cc459b8b2b176e2bac6a88d670c0239ec3d6885b1cce331c4078ee31dca083c4e7809916622cdc7718ee5139e272429b88410382025c02788c4813337740998cdf0bde21e432781c7008f0e740aa4027811a11d42388037000a05cc5988b3715d6359c6638d510c0a2cac59785e304ca03d446683b901ae180473d87ad10b63d2c77c8e67008e3ae404c866f0cf2337c1848f5f15fe1b1436d84f91f0206ec595803702e602340028b31166e02647c08cc704ca359c07a88cd1aa2)))) (q (q (ReplayFast.packedGroup 6 0x5e406581a7028e37741838eb9141218043b18e7b111e2d4c0ca893307460ee423286c7025a278c4ef80d31ebe2ecc6d9899b0d3e1a9c19881550e260dc40228443008604041d0828b04f62ce4323861c808b23dc53e8f4b08e22bd424480ef01ce359c7ba80451101013659b86090c02399c0df8d5100ce2ccc343867d15da2cbc6648cdf122607746cf80c702f2032c0d381471bba0c1c1d183b908ca1b1c347868d13ce27a44ec89df01a63d7c76680d7036a10941c786491cf600c4447898912ce055c1428f4b101e1cc4238835516fe1bec1f589fb009a26ec03e898112fa1b240a881a5172e0fa2026ceb716a63b5c17e8af501de039c7ba8881009a2f846b38134836b399c0df8d5100ce2ccc343867d15da2cbc6648cdf122607746cf80c702f2032c0d381471bba0c1c1d18b370c1218041dc84650d8e3b3406b8f5f090a1a3c34689e713b22cc40798503001219244268e7b1b66086c0da888f12ce1a7c353888d02ae11c47a58331101e0d540a086fb1dae0bf457a80ef01ce3dd444083671ace0daa026cb351d6e1824026417d811e02540dd817c837f0784598403b818a00ea0bec09111ed05be28c816d171e21aa0b3c2d90a39058607a81bf057d05261a0882304f6146c0a481e881a32cc4068816116750346180804f01a20b64167823f06e905860e08b30827707dc0fd84ce8233253c53a40d591122cbc1108a1881830b641678300817f2cdc4448b2f052e05644a08647166a280c04a84431279024e5ea85e680e32cd4049840907e501b66cf811880cf013c0338b3a80d7250444840678f322cc2032c13b0aca19cc2a040618c022eb202fc225153100160028b30805b0a442674005804a001459d4025805a013a002c04f0a7e001458180570f6e025402f856b004a05f429f8057017e0304069862b092201842288b2e804b01b4030867d0306121416180d505d20bac17080250aae019c0b04025890a060c2b5853f06b62644035807109ce1384151806504ea112c080802516cd03560b78229099901b60be856b165e0b940b385cf035a2e742ad872a80bf02540028b030f6e089406a805f0af62af44ae8b3680cf019c036827482c3250c10a81c30109017e581853f00ae1edc011801f03de23b402f40618f6e23b402fc05f00c2070c04b40d5844a1edc0028b030a7e007c00d828b13c6279c4ef89d9008e2adc55e848b0af605ac16d818309b6171c267808d0a3622f41ae88370409001659d845b000a034c1c784fc800b2cec11580570046007c29f838f000a2cdc11587b7044a03540274005800a1ba41e883cd180e07bc476806081ab231c1c7845b018a0e2437489ab01aa09fc023816109160b6a115cb3b056e031402742298a9e155c034422595d62cda08cc1470232095a10fcb35066e198210ecb030591086e1bc886f1045085e6648134828f367c5fd814704ad083e0f08d50841b39ec0c8408b96662c0c045420186861ebc4328d9f04021812105c3bf0772182c6cf80c68323399c36d8190811f023c09b8102840f03142218102840300b46b241ff8df60bf40c941fd8ad211220f9c06b1731066e59a844305fd0396116819a805b06a40168b32816b02ec07280b483db2d4c57a80ef1dae179407341df88e203ba0eec1a9166600b459841db83ca1c745d641d383522ccc0168b30839f2dd40e940e781ce073a043c087166d074e077888101ce3dd40e7c8090699064e0758af503260d320a4c043029106464478601060615f44078190837f088c66441bb8a2e0cf429683c8835306a459840b5816a2d12094c709025106e63278aeb103906d650a89f083632ec40b141af8bc20e920d4c02d01a20a1c1ba41a3963218dc21e40358c023ae45aa8034833f03740ca8ed714160dc40c089af010d066e112826a828b39ec5df8144833318045a9419194162d4c0c8418196ea1c1407581810665064676b89dd06e206420c9c0ef070106465ba870501d60d340c0c38102ff03bc238417b8bce2d3c0b14173947603ba0b8ca0b02d32bd40774163946e056e14f8b4b12b1055676681548267203c0ca86090265055604c81951dae221a0a2c60101ad02a673d8b5b028900561328015119a02a442380ca81bb17c419240cf819e2a3c06e414f9cf609220a2c60102ad0506300809882673ae45a9411797e2070408b412d9d9a0372095c265002a23340658b6f1412203c0ca8ee31dca26cc5a989cf02b217742f8411b84ca005446683b901961b145b784f70606036c7718ee5136628244e7821c822f2ccc58182dc8027003400940f584ca03d4598411596622eac18a40ff9ef20e0a077cf79182d03ae7c083aa81cf3e042f940e397da10ba06ec6e7085d036e27c842e81af2fb437540cf8dce1bba065c1a315fd02a65b18afe8137118c761409996d23b0a04bc2e905b2198a048c0ff165502362bd8a4d0a5d017604d8b36806f017401b408b86222cca024c011009101de2a182f480eb03bc075405d802a215202cc3650151015635c80a8809f00145988122808b3b341534027967611d43ac401582c62cc2005c4870f19001659d8b2b004e002c00a8005166214dc11b823508ea0c6c3988b2f0e8a142c40a8598804f2cac59b8059002a216c5988027166a066c4a78675068a07844528045165d009e5958055165e178c59d8b310a6e) (q (ReplayFast.packedGroup 6 0x30a421a82f308d100fe5988909166e018c0468031008a2cd445a8067009e03145998225116201bc597876504fa00fc03682f3085a10c405e87310fba02245bf87f902221d1c03a85b301d209a2036ca7d11620894234806d0bb6052c3fc403f8b6229f44588ad106b20e4c01f814b032d02360278063011e2cc2022c04f00c62cc402284e317d501160468f4b00c63be459b8b350c123b3475b86011cf6019c6ee803d1b662ccc37b8cc904ca082c73384650db60c0c0d58471166200946cf80c7050624240578d510686127c5b7857d101e282c244804f116a08943268a0313722504597827104021cc403b853700fe11f406280f30a162e9c28782b30bce3d7c022408d966a22d4027808c811f03141c486d3075901b653e806c811b11f41418b37166214dc484873117ae03cc28581c5010212bc0a9817680e3143c2e3406396622cdc4ae804f043a00044658b3712ba285411280990c2a22f4501806716661edc0278b31004a08740008077018a14dc24289f7011a0a0c4af837b12ea2cd42b583cf00e20fcc203810d07fe018c04b82eb05c22fc45a28bd701ca0c4c4a1406380c603b2046c9f7044a02641278b3712ba280c0df8b2f00ce013c0008b31043a2ccc3b289d302ce028459880250ad203140478485012a081c4bb8029127a0232050c9ef16690266598804f043a000459b8a1512ba193446b89eb13ee06fc59780c5000212145988025043a019c59980310eca274c0b3808f0a761cbc59a8213020600a419d808d8c2608a41d04063874208a403140818b6228542ff406d8bc211a2007c00f00220e5c140404596ae073a01ecb310472161c242887107ba28f41ed8bd68003000412180d30f6e0b1c5984001844a00045984015827200f2000c02713d2278c0228047156e2cc40608b3308e206fc6a8867d0d0e2bb40128d9f1992069c66f8179002a01b47af8ddd006e3d2c2458abd0af6034c040800103b2075404689e313d2011455b808103b22cc402380c1166614dc33e848b157a15ec4ec89df01a606fc5978009013205940de8189181a15241f384170086040449281370b5e196425c84cf130201ea04cce67037e35444898b31004a367c06383b9008a278c4f48ab7008e03046ee8465166619f43438aed1992069c66f8179002a01b427b8b2f0012180401b83a31cf6223c0ab80cf13b2279c04081d502a224cc10d81d90a6e11c47af8f4b157a277c0508e67037e35444898b31004a367c06383b9008a278c4f48ab7008e03046ee8465166619f43438aed1992069c66f8179002a01b427b8b2f0012180401b83a31cf6223c0ab80cf13b2279c04081d502a224cc10d8abd03b200042388f5f1e96277c60380990cf636cc0a483310282068c1aa86fb01d60d341c080ef15ea051c75b8981166e3b944da82fd1ace2e4438a40a18a921094398867b1b661a7c35383310282068c1aa86fb01d60d341c080ef15ea051c75b89810cb1023605081bd038a301c6b3808c81432cd422189e713b206fc59781510a6e19f44f189df01a60d24606854911ee10940218661020212b4492813711e60a2c2c1409987a23adc59b8ecd16a6182476b81a306aa07fa040ce67008a278c4f48ab7008e2cc40608b330cfa3324343817919be377401281bf1aa22bb401b8d9f034e005403683a31226031c1dc846509ee1a3434784711ebe3d2c2458abd13ce27640698b2f04d20a1404081c501962cc404081c513c627a40228ab7008e0304599868d0d1e09a40d08285037e2cbc3b284711bba3d2c2458abd05d20b8416689bd039a359c04c8e670cfa3324343817919be00940df8d5115da00dc6cf81a7002a01b41d18913018e0ee423284f708e23d7c03f89e713b2034c597808d001239ec300888f02ae033c087867b061e0284212841f13c22bbc281813d061a143c4504099980e04fc34386010e62399c33e8cc902f2337c01281bf1aa22bb401b8d9f034e005403683a31226031c1dc846509ee3d7c59780091cf6223c0ab80cf166e1824766880f06aa1bec075834d070203bc57a82fd1dae2d4c04c8eb717c20df419780d5026104fe0968b34819704fc59a8eb70012282473d8601111e2d4c06781a306aa1bec075834d070203bc0658af48293337c0128d670269032e0658b36827f15ec2218095025e0df401485c701ce146c0be412d86fa087a087cacd158e2cbc09a887b0662104c0a081510346262c1aa8eb70df6051c0c9408d9cce0e8c6a889131b3e031c1dc846509ee05e459a8eb908860df40c38a09026a17c406e812d032a0d5437d80eb069a0e040778af5166e02141c78436810b0cc430081548103278c4f48045156e2cc40608b330d1a1a3c13481a1034a0a140df8b2f0eca14dc33e848b157a279c4ec89df01a630342a48425072a105c39880890cf6052402180910202304c4fc8137059a02144de85af044e21ec1d08185027e19ec5638acd1652054413c8653011a165c12c8419021e02020c2c19b1669052647b88f90c7218fc19f8933102e1ce40c287eb039205220cdc33b0cc1030606981c1018208fc1ba41478e262172073c33f13161ce2065cecd0c1207c2026cad10461011659b81bf165e01340ee8b35079e066c221856b012a0fcc05689e713b20cfc0a8892d1432399c6a8806716661a1c33e8aed1992337c4898d9f018e) (ReplayFast.packedGroup 6 0x19c5bd8cde814f2cec0d68062811b2cbc6a8884515d9018e59a80250aee013c59d87a902da14641728db303ea018a033cd511799018e3d788030bcd00fe01f8b308097181424a8bb0807f2cec0e08537166a013c2218577012a0dd41a48549040612b401f4019966e3b340558f4b00c6399c59d8517166a0cf4027844d015611d42bb899f163612d4385873d11ca2cbc4b280d11bba058c00c8297143222bc029804b166222dc0338c0f12721232031ce7b14ae018c6d987af011a0e1c73d8a5700c636cc3d78b31014e05ec6ee80d08157013c02280af01563772057cb3b166a058c00c88bb015e2cd42bb8b3b08ea013c6d986df12ca198425984a516620be418640af8f5e179c43783870982056459740ab966a15dc04a8b3b0dc21b7c4b286610f1612cc01f40a7809e2cec59a8b2f03de007401184c080c7013c59d80630ed22cc2031c471009e3d7c75c8b351bba058c00c88bb0eee0c0c0d586fb008a02542bb87a9165e2234598818d014e0a244a98bad101e282c57a80ef00c5029e59d8537044a2cd4027844308ea0a5c05f89650165028e0128b3080f3354459783430c0a01e2050cb35079a087a04cc64f143a1bf435786e4811f181437b8cc8811b179c6ee80d081132cdc4dd8ae5140502065ff8ba880fb2b1c5718abc80ef06ac03b407b8df601ea03bc6fb00ed01ee0b4807080f31ebc0bd406182ae01844478eb9001239ea03bc17100e101d64a78a1d0371018e031800f01fd01c6031800f01d501be17486bb0205016e08c8b36807f016c3a84015802a2caa01bc037166100ce0998b36803f111404a82d280372cd4011801f03de002400d84f302d63d2c1458537030611d426d8613099e0bb445e87b7006615ec15d875916062c0457d806f00f63be425d8ecd166a253c01f8cdf174615bc53a86d5136e26ec2cd81ae807f05e46a88913004a367c06383b90c02399c7af8e7b166a253c3048eb7023a141c36286db060606ac01f88db072a0e5c4268a93024a3774664807080671c2c03d803280e704741a18cdf00ca332201fcf5f0f1a1bec6ee80eb16de0d342be8173007d01c65b78307032101b600080a280d3148c3dc402d805a134a033c04f01890196599887909421d944874063807e0d3202dc1a9009d01160e9804e807f003c1c0403d9ace06c2018c031166d003e0078b3a80633b343048b4c801f003c027402f81a23772007c00f16620b240178b3500122cbc0df402f8ec6003a015cc0308860fb405880a70769003e01e806716661edc5988225166e013c03180c5007e082422183cf14ba02f41ac876b00620114597800f116a25042428a8100fa26840158b31121100ae402828303161d941f58a5b12ee25f4036815100ea24c409381b2801f018c02780c5007e2cc40128a5d0ed60e541e7800f088602542b583f30056032402d81648057018c01f804f1662009404a80c514ba1dac01588d11662018c01f83cf009e110c04a856b07de0fcc056802b018a29743b58493134202ec0de899517420bac17080b50a7a03940c489428057018c01f83cf00ce013c2218b31004a02542b583ef07e602b419f8045165e2cdc062820914ba1dac1ac80bd132a2e84112880503160fac088811f024200ac17582e1090a14dc0ce80651662019c0278063007e031452e83cf132a110c1048031008a2cbc40282830ed6062c1f58ba10222047c090802b05c20bac04a856b07de0fcc056833f017a067414780e5005e0ba45998765166e1edc11280fb00e624d40a88a050d42164c2298b01155e21cc03c402f92de00bc237406584d601c4145818303e61f7459c84cb117a196a015c3cf08862cc401280950ad60fbc1f980ad0ed6031401e8b330f6e0894034810904d600ac017807f0a6e11bc0ce8273036d01165988025009e00fc03180c514ba1dac3ca403f966a019c027808d090a2cdc0318031008a00f44a088b5018a2ccc3db8b31044a01dc2b4807f121200fc04c8b2f00fa1d9404785b1143a283c50d80651662242413e4065974e02042308b0d0ed602245bf8b8307d6050c50189bb00ca146c53c8bc9097a044c5398b2680cb158c0628393174e2a240d9887308262d1c3ce828f0086178c56e8065020d023e598804f01322cbc484827d166a22d401e8a81128209c459b8063011a019c02780c5174e00fc7a584711662009403f856900ee12143008e670c123adc77c8ecd1bba39ec6cf8db31aa2244c07c80c7093e1ebc5b780550afa0c0c40781ab14161224047833f014200fc7a580631df22cdc59a86091d9a3adc03388b5007a2a044a082711aa203e46ee8b31004a367c48980c7093e015418181ab08e202345b7857d101e282c2448db30f5e18047338e7b06f2179c4478b531dae27747af81ce814309ec0018f5f039e277476b8b53111e179c1c382b30a1e0f2204cc025121207f4057408f807e3d2c0318ef9166e2cd43048ecd1d6e019c45a803d150225041388d5101f2377459880251b3e244c063849f00aa0c0c0d58471011a2dbc2be880f141612246d987af009e12143008e671cf6089403a83790bce223c7af81ec80eb03145d3890900fe01dc29b827b0766000c2f0807511b60e541cb876b0e622d0c1d8884d11fa03242b1808912f62dfc60683d50dea0bcc2d788bd04d610c409d80ab022211bc18b810280eb))) (q (q (ReplayFast.packedGroup 6 0x15dc59980011d9a2cdc77c8ddd044a023403d85e7070e21bc36089ff101e15f475c81e30f0e000c015838b1aa1009e0148027166100a6598804f001e2ccc00080c5056e39ec3008db319be2eac1058ddd1cce119436d8f5f008a367c0638ecd166e3be40f08d51023a127c3d78b6f14ae019c01480fd150a00ac447807b141602341b880711ace2ec401682231d7200d45cd80f28053013c6d9800f1666031415b80451b3e337c0f08d51023a1ebc04a84430052359c00b402d809e359c59980011df2031476682b71cf6399c52b807b14163d7c59b860119be2eac1058ddd08ca1b6c033837100e2223c0228131019500ae66f811d008a367c6ee817b1ace2ec2014cb371cf618046d9800f19be2eac1058ddd1cce119436d8ecd008a367c0638d51023a127c5b78a5700ce3d7c59980011df201ec505808d06e201c46b3804f1cf6399c4478ddd001e337c5d580451b3e031c6a8811d093e2dbc6d9820b08ca180476681791666000477c8bb1005201146cf8ecd166e2ccc0008ef91bba182431a8379006900a60798eb90446085c0654017809e04546ee85e702f62d445d88d5105ca00ea008c04f0022005c1ca88c0801f013c5998001005a2cec598800f00522cec1c2800e80532fac0248389002614041be400f809e2ccc59d8537001e00b406282b7044a3d7c0158cc904ca01146cf80c7012a2cdc51a818f0f6e212c7668029088637746d98d6701ea127c5b7802f00f206b40eb8942805f39ec132820b1bba399c23286010db63ae42be80db14ae359c0228d9f1666000477c888f01e601ec4ff8a0b04321b041b880711aa2181401a4029966e013c4a7864f16661edc112884b146a00b422188790082016c50185ed1306260404a80a501ae1d940d28a5509be03141748098801f2ccc3db88450d02003c46e80410ec9003e027822516661edc01688450d061a040518577005600bc01c809501a6110c59d82e90096040c0148091019a02a4007804d091611a459b851b0ef60ab42e3899f029a0a241d280748097013c0168b33108a206c025809508860fcc027884501a600b40518095088600ac174810300a600a401783ef015a09ac156404b96661edc112827f166e01041a98a3480730174027802b16662cec0168095108a1a0434180d308861edc11282e9182616d401c802900960134023872d12ca13241d383ee80bb2ccc59d87b711ba2cc45f8831c8097013c07b857708ea145c0b285c700a6007a017cb330f6e02f459b402d9662013c5998b3b166a00bc025884516022bec01287b7044a21e40008b3712822f4c51a80bd1096193c076894f00ea22f445b8537031e06941918a030112122c2f6802d13261d5c4db80c50dfa02e41b9859b02ba07440948175102629dc53282a90ce224340358385056a10ec281845f0a21012e341868101d22cda017ceb7166a00ac664826516662cec0008ef91bba08946d98b371d9a18240178b3516662cec0048b30805f01145e98d9f116e031c0178055093e1ebc1818b6f011a02ec2be81e70042024a017cb31041e0d0a015cb3310f2243c3b7877110f21edc1128b37143a212c32781c700b90006598804f16760004027808b1606040447682250f6e2cdc06e8025057625747668d9f19be2eac06381791e9603ec7338b3b037e354408e85071ace04146ee8b6f00da18043e588cb020e3ae4664872f012e046c017853717e228240958355009602140278b35018a2cec02b845b071e00ac5c940859cf6223c5a980851dae04c417e89b3017d041e02780251b3e022c66f8bab018e2cec0df8d51023a141c581810111da04146ee8b6f1ace031411287b7166e037415d895d1d9a05e47a580fb1cce01b430087cb11962cd475c8cc905e61cbc08d802f005204bc504812b017e0d5409880c10be23b5c025808505fa00143bb4105809e031459d82d9147e08fc1ba408b809e04043db8b0316761a1c08b808b0a6e15244768397072a10a206ec0dd166d00be0178306820306fc59740ff901e023401f8009028903ee59d84750eb10206027800901010086010801d06720cb2055c16509020b6a007c00f015502a600780a880fb003c03e401b801e006a00cc00f0031017e007805e81e7003c10640f1801e0602077c00f033d011e007804681db003c0fc40e1801e0382075c00f039503a6007821081cb003c5f240e3801e1ef206ec00f0dc1035e007852481ab003c1a340cf801e29b2066c00f0b7d032e3878086816b13dc1d180b480673b34019409b8aa62caa019c6010065021e04d808680e32dd4382817f00e101ee73d8e670c02223c03d40c9814e3542060ce670be2037404d8eb900120cc205dc0bb166d01e603c8025166101e66cf80788163220c0588644816f359c0b0408f92262c146ee8b33011e058a021c0430bc6041204ecf4b013a02dc0ef807080eb08943db884b00e902f643c8b14817718245ca40b5966e3b3403340b381b62a3c0af40b185da0332057cb2f03c102ae4b58985157902a64b6898b1579029e02780f0811b282c33f804a810f3b5c043407b82ae00ca033c0d701c6182408540639e9602a403380e300c5019e73d80a916b600ca031c1ab1416012e7a58f5f08e201ea01fceb91d9a036a00cc019007e2cc403181e11aa2359c02540639bba029c0468ddd0f6e2cec3aa8063165e) (ReplayFast.packedGroup 6 0x253c76680d7004a28bc396808f14aa192c3bf80f304de280a003ccdf02f2014401b80f31d6e0df4003400d802600740058b37129e0352005c00115a2004a000cb370002013c0018b310ed22cea000cb3b16620064009800f08e23d7c057800d00023adc6ee8f4b03c2354448980c70772002c283804100e5002e004800b00262dbc02c8016801f3d7c00680011d6e377466f80190016004c5d580c7077211c47a581e11aa2008c56c8bbf0d8e003a006cb31009e000c009801119be003414d89bf003d003600e80190006004c027853708ea004466f8a1d129e06340588001003602bc7af8471018a3adc6ee8f4b02b200846a8891301f2031c3278041001a030c0328445002a16ba012c013150a223402d401f8026287400f40218a32029c0104011802207845984021800614dc23a86f501b209aa006c019002600242838055001900460098003009e00646ee8b2f1aa22cc408e8941002216c450e80c50616027c0ac803c8023004c00c89411aa204746ee8b2f129e2a0413881631ace2ec2000c04f0002000c59d80c5030e00440108b3080272cc40018b3b166a061c009805106bd008e00c8bab018e04742838b6f1bba0342010c537180e07ac001400d96de15f4006401f8c9e27ea00ec04f00062ccc1198b31058a2cea00cc0451b3d002e73d80099662013c0018b3b0ed200645998b2f00120e3c29f800a80270284027400b8006000402783dd166a004c005854880332cec001824500322cd400480ae80332cec0278001071e0e44009853f144a225200bc1e50019003e0ed800d800a02cc05d8076801707140968c06800f013c0008003088613ac21a40059df2000659d804f0006000459987691661000e02780031676001c59880051525001e001800d06ea2cc2002c3950016000e0018b2f03c22cc2001c00f19be36cc59880251b3e000c3d78d670229000e0018b31004a367c6ee85e710de0e1c0ac815b001e337c6b38bb103c23542001c045166207846b38d51001e337c0018b351b3e2ccc59d80091bba2eac063811d00aa3adc24f8b6f03ce02cc73d800502462ccc0018eb7166a000477c8e670446223c0cc8195011900160278003166a367c5998b3b001237740078cdf1756031c6a8811d00aa3adc24f8b6f03ce02cc00081791df2332409a814f032a282c1b880011df23d7c018807080072cec0278b330002110c0078cdf175603143db8ddd044a2cdc76680270146367c04a80c70052127c5b7800301c6011c4b2894f12c21ff475c876500aa0014733857d14fa1804003801700be2b145658781067e0064027800f1666000476680270f6e0894001804712ca1ff46ee8cdf1756028c6cf80c70052127c5b78e7b000a399c52b8db30f5e1b042f3807b00aa2cdc4a78eb90afa00fc77c8a0b06e2223c7af8071006a359c10c8af080330e84021846900de17a41a5887310f61a8420988f111f6239c3a086b6802f013c5998001001e2cdc76680270146367c0148ddd19be2eac063849f16de000c3db8225008e25943fe8055000a399c4a78eb90afa1804003803f1cf6295c07189610eca36cc3d78ef9145e3d7c17886b7002e04e41d082b10516179c447807b16a6282c76b837101e229144ee87dd0c69005e0278cc9012a2ccc0008443018a05e466f8ef91bba23c41838d67026a03ba003c7b7044a011c4a7803f1cf63ae40008ef9003a008c3bb880f14163d7c1b880f113ba3b5c5a9888f003100160278027166600043db82250006011c4b2838517b1000e02780271666000406287b7044a15dc03f8003070a145c19e8b31071202ac3038ba908be033424584bf05460084027802701462ccc0078003166200040628443166e0e24055837d06b22ea40f18a8117aa28643db80eb070a265403f860708be145c19e8577044a033424584bf0f82001c00f89bf0cb222e4501864d0eca01a46a880811cf62b3403e8ddd19be2eac6cf80c700521ae424f8b6f1b661ebc04a8ecd1df216d46b380170d8e2efc5d885e916c221ec3b986a700c5000e0278db3001e337c5d5820b1bba399c23280270146367c0638029093e2dbc27b85770f5e025422186011ace0014015848b000602d40bd8017176205bc6a84003809e2cc45998001001e36cc0518d9f00521ebc6ee8cdf1756031c24f8b6f0416399c23284f700060f341e88c071ace180403f80c51d9a110c77c808d03c21ed46a8850f176205ec1d1806100f603fc22d805708b2037a00bcddd0bce2cf400b4003809e18047338b3300023b3459b84430ffa0d6473d8a5700ce399c73d8a57166600047668ef91bba0234001807b06f2179a015c04f0bc62ccc0008ecd166e110c77c87b7044a017c07080cf019a03943b285930ffa039c75c89a90d4215f4439887b08d200fc5418a79091e203c04640059ace2cc43008db3001e337c5d5820b1bba399c23280a31e96367c0638029093e2dbc3d78b3300023be4664809b02f60e8c05a80610356013c6b38b310146003c59980011d9a2cdc0bc8cdf1df2377400283790d8227fc4078a0b013a277476b80c103c204d2002c04f1ace003c0518d9f1b662cc42a58e671666000403f80c51d9a2cdc221817919be3be46ee86a70be203040198ed71416027404389dd06623b8c4d9800508b2020c3bb80c9064d00a666f8d670229000e73d8e6714ae)) (q (ReplayFast.packedGroup 2 0xc0228009000a2cc43b48ddd07ba2cdc23a8f5f0c123b345978d511226031c1dc8d670c021d6473380b7044611942838cc916de18140038225009e000c005800100320074004800500262cbc2f78b3716621da46ee8d511226031c23a800d0eb202dc2838b6f0772399c2328bef0f9e18046b38f5f0c12) (ReplayFast.packedGroup 0 0x167611d45988537123e00040098019009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400000a0000080400000000000040000a0084000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400000a0000080400000000000040000a0084000000020000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400000a0000080400000000000040000a0084000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 86, 91, 101, 103, 122, 174, 183, 205, 207, 230, 234, 243] 0x804400000a0000080400000000000040000a0084000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

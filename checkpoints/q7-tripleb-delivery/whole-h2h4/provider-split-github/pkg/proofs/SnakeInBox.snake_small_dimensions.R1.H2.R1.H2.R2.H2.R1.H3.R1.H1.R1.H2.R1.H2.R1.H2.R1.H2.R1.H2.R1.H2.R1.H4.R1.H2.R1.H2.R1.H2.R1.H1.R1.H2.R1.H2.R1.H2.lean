import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a16f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844f821) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220438841) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca19431845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b452825) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x6604c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc33863) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc31833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15587a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c175) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1a626c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1111c5)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10a177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f45688d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19231c62889)) (.fork (leaf 0x1da1c43684d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f636c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x79072)) (.fork (leaf 0x1ee2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219431845) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x10716d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023045f8bd)) (.fork (leaf 0xf21a433849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16629c51883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f636c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0xe618c29833) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762b45588b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x72064)) (.fork (leaf 0x1722dc53837) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x120810))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f81f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b432825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846e8d1)) (.fork (leaf 0x11318d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1816fb2a8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x124818))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xea1a432825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12689c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x610a212422843084)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c48821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x12781e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x10116f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10e195) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x20220430841) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d197) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d452825) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1558fa)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10f1dd)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122894))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1822844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846e8d9)) (.fork (leaf 0x11218d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10d19b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108153) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d2394718a5)) (.fork (leaf 0x13625c49883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x105177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6785f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea19422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b45288d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043f871) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x114a27)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x114195) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2d459895) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16625449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63b47586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d459893) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x73066)) (.fork (leaf 0x1722dc4b837) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0x120890))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456891) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b234464889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x87)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e75cc)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1d436865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a432829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1a433863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0x124898))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1518f2)) (leaf 0x10e1b9)) (.fork (leaf 0x1ca1d434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2cc51833) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b5)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xca18c22825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10615f) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1ca1d432825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43a839) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1101a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c39186cc860f230c4c142ff845a30bc11342fd931632544c442f996fa24ac4c142eb90aa215c5fa42e99212324c48642e796b22d741b542e5968a329c5a042e3943a287c0d142e18b3a070c0bf822285bf23a4579890485b30cf44c18b7c85a727544ee8bf48567264c15942c7939e27345fa42b987760e8415bc343068a068215acbe716e622f45408a6882c7058c4b782b3932e06b2158c2c703410abe03f87ce855b2f7c2ae809303bd0aae3c08c7b0ef50a862038be707f6105c5b482a0855303d407b81a8854322ac53b8a3c853f24a449681a2842b08541dd8bd8853b024c5c08bde82c72f8c4b5816312dd0a6e145829586760cdc0d0429397b20f14148c07d01890a2e1648218850b0d0419f81a084ff0c7c19281a884f341ac83d4205840a3b1213bc2051d8509d61028ec084e7081475f4271840a3af20e9c1d31bb909be0e98dda84db074c6ec426b83a6375a134c1d31ba9078e0f18dce84cf078c6e6426583c6372a131c1e31b9109860f18dc683d707ac6d8425b83d636ba126c1eb1b59092e0f58daa849307ac6d441fd83fa355a123c1fd1aa908fe0fe8d52847b07f46a841e983d234e20f7c1ef1a5108de0f78d2683e307c468d41dd83e234620eccd0b03b2077467e423183b233e2115cbd30bdd08865ea82a082632f44098408797a2021a10ac63f0429086e4628a6684330ecc1d042178f02319c3bf421597b2010406242138dda1dfa108c7850db21d4a107c6b90d762fd2106c0570341081e0758bda840b3ae40008eba840736cc3708db484032f7c12e86f70ffd07fe03e807683e7288451181a283db2ebc564402597c20bbc01282f683d736940d98da683c7370c6e2814d8df21bec5ef814d17cd076e6d98c1d1b6907566ef871f1bc1074e6e881c91ba5002e6ad800b03f607f46c681d31a92355c6b3800b1b1e35b46bb41d39afe35f469f8c171a81002e0ff820103fa35640fd8d4b03e634f40f78d2f03da07540ed81e303d6074c005907920ee32fa005c00b1999074e0e98cda83d707ac67241e383c633ca0edc1db1a0507560ea8d1283db07b469042019ab635aa0ffcd6d1af507660ec8ce7035e33a20ecc1d919d507f66a681b51a9d07ee0f481f31a7507a60fd81fd03d207740ec8d0d1a1e341c67d8cfd19ee33ac05a8ce883fb07c468e41fb83de34aa0f9c1f303e207b468f41f383de34b20f8cd150006345a0f7cd23036234920f6c1d503d234420eac1db03aa34020edc1e303b633c20f1c1eb03c6338a0f5c1eb03da41dc83a8cbc83db002c66541eb83a633620f4c1d503ba33fa0eac1db03aa33ba0edc1e303b633820f1c1e303d241d48398cba83d3002c66441e383a6335a0eec1d503b233b20eac1db03aa337a0edc1db03ba41cc8388cb883bb002c66341db83a633520ecc1d519ba07640ed906f20da32d20edc00b198507660e98cd083ab07540ec907120de32da0ecc00b1989075666981d397aa333a005cbd1198100260048c61001507460048c5f0015073e0048c5d001507360048c5b0015072e0048c510015001e0048c35001500160028c05000d07260028c03000d06d60028c01000d000e0028bff000d00060008bfd000506ce0008bfb000506c60008bf9000506be0008bf7000506b65eb8bd317e106a65ea8bd117dd068e5e98bd717d906865e88bd517d5067e5e1800a833b2c4c0054197961a002a0c8cb090015063e4fd800a831b27d4005418991b6001a0c3c8d9000d061646b800682db2354003416391a6001a0b0c8cf000d057e466800682bb232c003415b9142000a0acc89b0005055e44c800282ab22240054153910e002a0a8c8850015053e389800682831c44003413f8e1e001a09ec70d000d04ee385800682731c2400341378e0e001a099c705000d04b6381800682571c0400341298d92000a093c6c7000504963618002824319dc003411f8cea001a08ec673000d046e3378006823319b400341178cd6001a089c669000d043e3338006821b199400341098c5e000a083c6290005040e31280028203187c00340ff8c3a001a07cc61b000d03ce30c800681cf185c00340e58c2a001a070c613000d034e308800681a3183c00340cf8c1a001a061c5e9000502ee2f280028173178400140b78bbe000a05ac5dd000502ce00385db000902c600385d9000902be00385d7000902b600385d5000902ae00385d3000902a600385d10009029e00185cf0001029600185cd0001028e00185cb0001028600185c90001027e00185c70001027600185c50001026e00485c30015026600485c10015025e00485bf0015023600485bd0015022600485b9001501ee2da800880eb1414004407387d20022038c2b9000901be158800480db0abc002406b85560012034c2790001019e13b800080cb09cc000406384de0002030c26b0011017e0ac800480bb054c002405b82a2001202cc1210001015e08f800080ab02e40024053816a0012024c0b10009011e0578004808702b4002403b81560012017c0a9000900b60538004805701cc000402980de0002013c065000900960308004804700bc0004021805a000200fc02b000100760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f7a003c00711290dae1b58be28b070004451458194d22f9a2bfca7117cd15f65358be6839f073c5cc457b800a23722bcca6717cd15de0e885ae819303245ec4575836a19e22b9c97117c515c64b68be28adf000413d456b92de2f8a2b4c1b302450da61b48be286db0db45f1437386e62f8a2b3c1b100ed03360668bd88ac303145ec455f818e2f62065c0cb17b10bbe1778be08ab706bc018450985da2f8215dc005057511a62348be688e311c45f3446f88de2f9a236c46d17cd07360e685088aa306cc36641e583ca2f7a0f0c1e117bd079e0f38bde85ef0bdc5f042f585ea2f82178c2f117c1153e0e88bc68a9b00245e7454b8f9e2f72074c0e917b515163558bda8a6f06c431945358d5e2f6a299c6a517b514c63568bda8a5f1a9c5ed424d8d522f6a11fc0090b6d01060208be083e3093411f8d9b1b3a364c6c88d6d17b203f46be8d831ae2356c0f8423f847e35b46b88d5b03e114b6128822e8a4f3dec2048f7c8a4b2dfc3db844685f3231417c45219c221e3470940ed81da2f6a109c7850425147e155812d0f1206b2268c4d11a1112ee25d903e8a3712ec81e423f847e362225bc4b71a69127624e8d428a330b241668afb1591145e5ee863d0a2b2f7440787d28a270eec5f045119e560c9c796450f9cc6204c732450d97ba203436c87d68a173dec4cc8f7c80df2f84177806f05e1141e74f82551d3914167388e731cc6399472b8c311c9d140e3fe8bde8a0303145ec44ff829611ba179cbe105ee302417944fd97be079c0ef846f007610b227dcadd08e50ba648682e9118e11b2277c59f045d13b61d28c41073d139e57d842f159113964ca899117e9137e5ef865b062d13762788169095d097639187290345095612a825d17be21e45ed44d9846a089226bc1c5038606821eac3d307aa2f6c269c65b0d4911ae37b877683f70dfc4cc8be283d71cdc39c81a283d311ac5f341e3835e17aa0edc7330e5a068a036cbe708de119c03688c70441074e02c80670341002e0ed84d303a6078c0f78dc103d6002c6ad81e91ac635b46ba400b9ada07ec6bb8d8b0016368a269c1d51bd5076e6fe8dfb09a6076c6f644d383de36f4133826f04b707546f441ef84b6134c11f8d8b03de07ec6bc44d39b4208fc6c38d7d1afe367c6c98c191b2108fe0f78d6d1ae907c60ec8d5e83df07640f48d6483b308fc26984d703de07c426881d889af12dc69b44d3893a3512268cd050c16341a266ceab000e3ab2264cee5000a3b9a263cbe11de60b3477a43d9898e2f6c7d783d91f61131e7d789ef1f6112fe8088ae7202512ee81d843f2071091e82d81d120b907f6831800920c907ee0f48d6903fa12740fd8d4883d3091c25d84b703d112ee24e8d46896f34c45ee8d3301062f6225aced7118e3b620efc1df17bd12c65ee8b5709571b7c3e7449d9a7e02546a04497835a06d40d4449596ae1e845a244938dda1df223fc001058a11fa248c91d17e9123e482890f0bfe121c0d6891517e9121e489845e890b2e6c56f8aca89032bac56c8ace88ff0a0c13d447d97ba1b7c5ee8b5710b21f52239cad119322b2a232c7d517b9118636f87d488bf24640d6445d9412116e56e8ace88b3110422a4457829a02543fc81de88ab238c47483a082572f74099812b0fa1114e3bd812d020206b2228ca3f191e2902227cbdb022e047c353444d8f9a2f72096c777025a1dea225c331065606a2224c8730de21dda223cb3d19422d12222cbdb0d0621b43524443941628340d1444187762f8221fcb6b17b910f61e983a28877168c1d14439896612f45f94437918a263221ac1b702fe168c1288222886305240ef442f91c2239c0d1442d88f211ec0d44415882a104c0d0410f97b61aa408786a4884f25ac5f144259fea29ec7fb441f935626bc0d6441989a22f8220bc25702ca0bfa208c471183e11aa1a0c94b0681102e3bf8c630ef910264d2899f0359100653e8a8117e900ce0198bd887ff286450b81a287fb385c71643f9931a31ac4c340ef81de2f6a1f7c97317c50fb64c68c6d13150fae5358c9314dd03c65ed825701e10fa636a86cc87cf408c0e6902487cb30ac11243e3849e0d821f0cff51fee2a1454381ac872323145be839087b703c45ed43cf93be0bf2075cbdb182a03aa1e3c3a318960e7a1e0c71d159d025604a865d17b50efe7a78f62876b3eec0e58fbc875341141d443ad900e2f7a153c4ff054d0dc61b8904e87530dc4826439d8e2e1bcc18a439b90e621b443e836117bd0e665368be6872f1aac63186ac838f2f7c0e38bdd101a201a1cac72717622b421bccb7d06f10e4e36d81ac87230d744c1438f9172262a1c6c7870efd0e265678cb315990e1e3c3878b17e90e0e7fa847d1fed0dee4878c6712190de6462898286eb26845fa4371a092073c825435d928a0d721b7cba5179d0d9e09081ac86cb1eec3dc81a286c722fc0d143618376088a1afc71d15a90d764a181a286b3047409d81ac86af1ddc63f877886a7047c0d6435196de2de45fa434d917e24120b1c16317c50d064a481a2866b16a450a8ad08667073c2c24095812a197c5ef432f85860af40d04083810618fc5f142b1859e0ac2196c07d055e2d645f1431d9306057c4c4431797be2e043fe431583661eb436986cc8623052c233430f8f5a2d6459f430d8f221e5c15943098366)) (q (ReplayFast.packedGroup 6 0x2f8c1b58373010207ee0fd81a88cdf11d45f940ff81c203fc2974417846a105a0e3c1bb17be18dc63681c68cdb203c0d6466b829a119a334c25117b5199e16b82d109ad19961d28c450741198e40584e48cc3390472b465f8cba32443008afb121519763008afb1211193631c85368c9706244c5435397b6196c4c4831d06a6151231acbdf0c6a192640785868c8f203c32985868c872f6c4f486428c8b0acc0d688b91319190e5ed865b0c1214ca320c3b7074918fe51d813d148518ee1118c23045118de5ef86eb101a165229ac14f026e1652126c53518d6093231acbdf063a161c40681ac838f06ec0e38bde8c67195c29b46318466091411441c78dd6071a08dc54b02361192317c91f12362fd2316c6df15ce2902309c61317bd0a3e456828f17c5117e22f8825105218b222fc821105220ac412845f17e918b648e81ac8c572f84260803f05dd06463778594831b06340c88bf4832f06ec2e241918322065c5664629909e1c6442446278e5e1cac0d1462595de1e2c3bd43eb87d62f9a311c9051212057422946218e4a1c840d1461f87ee0fd40d0461d8e622bec564461b85e230e417a4619948205b451d46178dba163a30ac84f0e4e2122309c64f101e0eb463e85868b67280c2d9461194ee29e40d6460f96ae2cfa306c72715ba2b522fdc2c90b7d16ce45485b28bf300d40b3855a8beb07040df81a08be7103c20681a08bdf2f8414684cf05dd17ae2a185388b8b093c11a8165045d10462088be689f71c9c27d45c196aa282459f45bf806e05f42ad45bd8cf614da2ddc2db05ba06822dcca111426068a2dbc7a117b916d645f8582819b2f640668c130abd16ae7eb8fe884eb3f2c7d382748adb3e047c945079eae3dc2266cf571ed513267988f46898f3c1c78d44bf9e0e3c8225ac4cd098d125e7348e7c87bb38f472941d583aa3822197cdf11c1109c66f88e0284cb08f42838f32847b08f42648f1c847b0cbc11e826504e23b3a197c4b51e1108f6197823d0b7e3a52197c2690b7a39fa134c2690b7639aa134c2690b723952134c2690b6e38fa134c2690b6a38ba134c26104d23862130c1d504c238120ffc1b100260a140ff41d5849207546f94031801e00340d7804f065e00c2198c9eb07b901de0d8807d037201da195c331122e24841958496854b2ef44414279977620ba118c56d0549022e2b6808a826b16ac09a41d983b2360c11884bf1b3109260ec824904f2361225dc5c109750f9e1f385c48bd317042e245e79fe2400a2f2cff32001178e7f890008bc33f447f145df9fa23f822eecf9f07b1176e7bb8f8e8bb33de47c645d79eee3e322eacf4f1ec9174e7948f3c8ba33ca479f427384e63c4a102ce890409173e74582048b9b398473a45cb9cc239da005c00b1c4917260058e2283b317240ec8d608b9335746b941fda0a607f2137d05103f9099e829905684b7414482b41ef83de383211bc1ef1c15002e0f7800b1c1d07c611b8df483df172412d826f04ce07c40f78dbe8b9308dc6fc45c7846e37da0fed05503f90dc68238370897740dc25d45c5a06a12ea28dd0330a35170e818851a87cf403c1f345c1a01a0f9a268d00b09a112de80484d0893b401c25b43d99f5a127213bcfab04ed0ed67d483b507b23ed21dac3b51f81141e78c84c9896a3c12139ced504e509b6769826c84d73b4413544c79d9a099225ac271098e132476584b51db513262648ee8898f131c77b42059d360812131ce9904c5092e74b824a899b3a4c11e42718b7e09c42668e910a0e3a82266c4cd1d5d16fe73d85bd9cce16ee72885b99c7616de71585b59c2a09a6700826183aa37ba124cd970461075625f81d504d209846db8d95049107560ea8de2897f360413ccd5d1add077667b81dc848f33d40ee41fd84f207f4123906083fb07f4834427984f212fc123905e897f07f483343e787ce408425f901887cf0f9c81544d189a2407c25f901689a30f9c81444b7896e407425f9014896f0f9c813449d893a0f647dc449d876a3f1213bc27707b23eda13bc3b51f8509d613a83d91f6509d61da8fbe84e709cc13a84b51dc509d62648ef084e7131c77f426d84da09cc25a8ee084e71324777426d898e3bf2135c26b04da12d476f426d89923bb2135c4c71df50996132826b096a3b72135c4c91dd509962638ef8840b081413285071d5109962668eb684c709dc13185071d4d098e2668eb4849709d412585071d49092e2668eb2847b09cc11e85071d4508f62668eb0846f08dc13681f11b76099211bc1d51bcd08c6118826b04c6092c6dc423183aa37920eec23d093a12dc11b81dd04621342248c6e317b9121e50986d70f5a1542176cfa5077a3e8a063c80b101e2044406848f117606b42ff8909090e1242062cbe117b200fc06380c505da30442254123836605d40a281228b67000446f88c1114516c60b884d889271e1424945af8362024c03b43e983660fa213dc00105060fd413d436f93b627ac1d3400980120dba2d6cb7d17ce2e045c1831117bd071e0dd81c6866b168c19a459795b22ba4567420184a208022c5c25510fd12f61128c25045107465ee87d718d21f52077c3b903a212f42c585ae81d703ac077439d943e0e72233c46717cd16564028bde8b2720045ef45918fa62f722c7c7d117b916363eb8bdc8b0f200c5ef45858ffe) (q (ReplayFast.packedGroup 6 0x5c43a4c4e9095d1d1e11d82470a950d561ad83550ac11d0e54b8a9503591d060bc817b15951cfe5bf8a1516911cf60d181db0d02180c0f147399b2603f46c84103809a278c5ed40b7820602dc0d147238cfa1a040d14711830a05744c2470b83460ffc37a83088c8f191c5ef4701809e00d237ecbaf14122d2237cc18502ba2632366cafb12091b1e0d1825d0da6039a01ac0350ab51ace06980f90a5d02d605b80b50a6515162a280d10a65192e0b0864a8d3f2e0435d464997be193c324404595f618240ed8622806700cc022855a8c2f13ac25745eb97ba203430b45af97ba203436e84648adf2314539454795f61824482413b8a9604ec2c8453b853215ba01cc0390ab501c6038838503510d9e29d853886a31ad43598bf483971e143758216824328045a041198aba14e2047c09300ed01e6047807880ff093c34f407b8e220e941d0866506ce046437c807f17ba01ec57d824f044605e438f845c80f72d5c57d871d046608e411d89eb0d8e1c8c57d871d13d62f9c364807b15f62e0435d85eb17c618d42a3407b80f62bec38e8bdd029a05243bf87770c122f6c1288223095a008c1c48be10e7a0b142a581a1010616ba03dc12115f627ac36681cb118e01ec23341cb97ce2bec4f586cd118e07a4233866f0946072c1e6838917b62b7c56c870b0c121b3c1a8412197c617ac35d8b6f16f21bf203fc7110cca0e944f5807f0e3a2bec5ef8b8102421c043a0473382260474297472f8f0a06b2391c673118a2df4229871b93061a5c4c6811703591bf637e83d700f62f6c2338609118e241237ecafb13d61bf446389050c122f6c1288223095a117237ecbe715f607a4233866f0946072c1e683890cf22f6c3c386090ef51b3e3c3877a8d9b243c48284530c120acc5ed898b04a202540ef45478a8e1a2a338cb8105cf196c4c1407f82321be411d83670e2201fc57d8bdd16b22f8c1d289eb17be2e0409086650dfa2d3c5a983a10d2e2f8416582c5051a0b9c041807d0a1a06840d681730446095c5ed86cf0bfe2474484466385960b143734317914a160a08cc7110cca0e941d086f9097a089411484ad0e3a2bec1c4831704a2198a086c119021a14ba331cafb17b618244f58623089e242432889890a5e2dbc5bc818f0d6619e218bcafb13d62f7c18b8b8102421d022a3c6010c4513e626584f8866719bc2a383328c6b2f74407863d09bd15265ee88551016074227cc5490aed137e5ee858f18e616420eccd6d03b10d9e5048367047608d41238bdd16ae2b7423e811b0c3229040a781ad0e3a039a1b3c71107421be41128735095a2bec22e4317825a18245ed825117be2e0438042478dbe2f720eec247008207720d5cf0b1e3d064e70887951c2503fe70881ab1c2501fe5ef87110cca0e944f583a10df22e040908be105960b14164872f0e862f7c5c0872f0d7627ac1b3807f118a2bcc39f867280ff2f7c5c080ff0e462f9c27c89eb17be2e0435d872f06ce000c25e8233047208d411d873300fe196c0c98aeb17ce2f744f58bdf17021bf435d865b09be17fc4c18663029a23d456f82e90d9a1c6c2ac866f079a039431a852e8327262418b8be308f6150c146867080ff2f7c5c0872f097a08ec11a873309f227ac35d836717ba08cc11c86fd17b60f3412b83d7044605cc0d0866f062e02542b3807f017a16441ed88111016182c0c982e902022464079873881ff2f7c5c0872f13d6048434b81ad08ba05ec111825717b6196c2ff80ff0dc91d0e38e8afb0e83188c34b860103591cfe07089048e7319e43a7431797be2e0418b8983029a23fc47a82e88e672b7438d463581f21d3a1b3cbdd17be1a2c31a836717c602545ed81ff04ae06840b982228cc72f7c4c486630b0d1cbe5ef86cb097a1c7457d8700824304845ef472395662abc5a4471b97ba282423e86df101e186407381ac8e2b0acc1fc82fd117a19440d647138cae068a388c3bb17c11b26364855d0d751c3e5f381e9187a11ba085cbdd0476042c36c813f0ea51c3636c87950ea51c2e30489e90c461c264cb865113111c1e7ec8fea8ceb19d43a847059c723902381cb2d16522b22380cbdf0dd6165409f877e8dff095c113441f9ef6107c7be41338b0e04cc28146fd95ee002237dc2d705a2068237ccbe107761a6c1d082cb058a1b9c5ee8bdf17021aec5ab46e7836e06e40d046e59212324448546e3846a059411346cf97b617fc32d820f0a5d1b362ff84df121a053446384668d972f74406810a8d932df42b28be686cf2f7c32d89e9063a26241b385868d8f042c099813f0e3a1dfa090c653131204842c3466f88ee19ba362c98d022e260a361c23904662fca360c6cf0aa11afe5c0865b09be04cc2c346bb968632cc5a046af8dee2bd423580d30efd1a9e40586a68d5b18245ed419197be20340c84461847611845ee46ab81061582085cbdd04761b6423241059b263644082810b03511aa62a881a2827b04f423246a790222fd2352cf731f1101e603c856688a702b405480e108a51a8e763828f1d911a8612b869f82f2088a2fcc0510bf1039607280cf0a5d1a6e1dd83a105960b1426b4697917226340c2890e8d171a2c15989888d2b09441b0468b98da194c3224689876e0e82073c74d01ce1d4a33ccad915be2fd233bc25d159519d6639874e8ce72314579890e8ce3) (ReplayFast.packedGroup 6 0xa0c177431197ce157418848d38cf619fc0d148d1930632744c248cf938a0b341d0439f93d60e7a466cad319022b22465c5a302f208ba464c23507c922d612a82510d5a1dea1f2c3e5044d22ce2b583bd877a2f8209dc13b035922c60ed8776915f09541278586915b2bec1af437593360dd2453c7850db61d4a452cbe70dee2bd42bc4677856606b445e898c87730ee45f9446b90e611aa2e6cadd0ced172e2e685cb1cc6399472d8e4f18623932451cb57147522865ee8b570235227e0dd87788bc32cfc6468b468bbf19ec33f81f289fb13f45f343d987b21782135c3d90bbd092e125826a83e307c470f47cd83de38822f0c7cd0bc122763e68fde84db09b4788487f84da3c3a2b2cb910aca2f7a42cc85917b92176055885c90f7110c43f4835802a21ea3afc0a510691936051864c8977029c510842f0976160a085c2350215071e0de81c68c67249c31c86328437086c5f3400995f20022123c4c10ebd08ee11a823b048e1d4a41dc2350476091c3a646bf8d7e2f7a34dcc2f0d35065e2cf81968c5b12e431645bd8f4e18e42de45bf859e16fa27fcbe70aba13fa0ffc00d03fd1c2e053870a8b8f013441d433f881a0cfa27cc917089624842e343c3878613e230dc61b17c116ce49885b2810b020c5e88084810f020c043432f84060cba44dc25510d20bfa29bc79f0a6d16162c28bde913309445ef48978f621eb444ac8ed11d6068a449cb7d168d22464f589db0749223e26584c517e522365aa861891172d645a1488997022d0a443c7a9167d04864958b7d024109de7cd8276861f288c18748858c121dda105c20b0741220e028855a90ff068c0ed86f10f3a216a43ecbd9006e032a43dc5f30a7521e6303862290df24ac5ac886b8f421a7a431c6f110b5217e4958b811311210e495884290bb184436e8a3c90b71b5c2a8485386420bda022c547117e0112428c7890ef91e065b3854e81a303e40688780909b22f435781ac908707cc421484b83760462421cb5906e71e841b944058e16068a201c403080a068240fcbdd103e152a41fcbdd10b21b7c40f87468a6f18e429b483d87a60eaa385c0a3013e1e7438542ed85da177a41dc167006910962128be6870b0e142858be281db2f6c0768c0f07b520e64ff8af30c191f467c283b58fa23e5c1da472f8f121cba41bc14103590e167bd83851ef9006600d8019020a2f621f0c38307c22f9a41ac4431152160a2b6cf2b18923cb213ac56d04e920be4f1882b8c122422414c6870d0a0ffa413cbdb13c614ca16fc8c505bd164e2c38c790b2520965f3847b02861c3a10dcaf30435208e0b5816f0341208636f8add1475193614f864c903f321c22642cd859a2f8240dcbdf1c9a143c40cce571cd909265ec8d6d0491002643d8008902f1e14375877e902b2f7440684de82672f7c2a2813306a5201e49d893f034514de49f86590a6d0cfe19f8281057a14ea3c1cb570f0503060c0800d059e00dc40140bf806e0bba037c0bf018201bc15445059ce614147268e56900b2f745ac863d08990e5e1cb8bda9007156c0d048019cc61ef473247ff8f9a3f723fec7430c222f9c3fdc1490e1d122e2458a7b17cd1fce343868503451be637c837a8a0702544c14491892228e21b9cb8116910a3e1478be086db2f8c1b98c1306d903ae43485028097012c075408381062f623f7c7a916b22d223f3ca3d18ea290a3f2c7b716fe2d223f0c8c30b051f7e5f083c50c5510de4ed843686830d045a447d78fae2f723eec7190ea51f6e5008b7d16911f5e3d484b08fab3c5c79b8f03098d1dbe1db833d0cc918ce33e8632837b1dbc0de8bde8fa71584023855e8d9f2194367476597c20a3425c82ee8ebf1b7c573874c8d471b7c56e874c8c5321b4314424983b2092439c8d7c8bbb0a54344450997c2142462182f48b8f07240d644bb851e2f8225ac75f09750bb617685dc84eb1d941768274893b1d7c24e43b585da0ed2101c2030b8d09ce35184b484d71a8c135426d8d4609b211bc6a304e507c6101823683bb080c0f841d583ba080c0ea41ef840607ba11ec2030d46077411e426583ba080c35182651e8d09a60ee820304d239f2130c20303ba0982124c20303ba09220ecc20303ba07622f4c75f0bd10f9e3af83e689a31d7c26844b78ebe12da2f0c7650bc1177e3b285de84ef0bb413b43d985da3e841ec47d18eca3f323e6c7651f9d1f1e0a485688833128420c83888f8b05cc0bb81a08f8305fc0c081a08f7f141471b8e408f7b20a441281ac87332f9c0d6861111760e623ddcb7f02432d5409047b59e560cac79647b397c200dc30d47af8c122c0448247ab97c20c9401e82f48107020c5ee47a38b522ec425e4799858a0b2c0d047978f6e2e0459e47958ca6261a3c8c16b09b11e3e2d1828a8f0728043088a408ebb16e43ae81a28ef30944114477383ba080c130852107f90c86190832317e51dc647289db139517b62fb85ed03c508b63d087a917be06f4127822c8b0b161464385028edf1e8c5ee448d94f612345f3476b909e2f723aecb55115228ea2e4c9eb13b60f1a005c2030b921dac6ff80ff0eba002a3b5c237001503fe07f8dec8ecb3f1c5128fc88407080c5ee475f95f6406a0eec1dd17b11a8e3518be085db0bb45f0475d83e207ba3adc67d0caa14da3acc2570dc51c060b787008eaf)))) (q (q (ReplayFast.packedGroup 6 0x29be13f82f4872f195c1cb4a6d917a22ac2bd4a6b918a275a534cbdf1716196c43985858dee16124f9cf3713e5299e5ec803f046a157a0f9c1f314b52996411852c90931cc442447c783421b9c3e34a638f3200e2530c9e30a8d028e43980a28f3f364c6c8879f0209297e47688eb10f5297612b822e94b72ec44434a598c2606440d64497892e09ca002c0050d6d2686411822488bf398c22f8e6483eb07d44d04399816602b4058839894af2edc528c8e31469293644e8fec92373cac48d8f2c892f127424b45bf8f3a16fa23fc40308fd292e7958f2d126626b23eac7b5103d15b64f9856d0fa9028e37880a28e030b5c3804a479d0a098a51ecff509163fda51bce1b13dd28d65668cab15911d6e31c875a94670b345034a319e6a27ca442cb590f622cfa3cfc1c90d6d1d6e3cf875a85770c7c15d43fd87fa390a28dc86d110912761fe83dc8753127428d83a88993131c27c84c8945f3c3478f4a2d9e6a27cc7ad4a2b96aa2d22125ce81049528a61fe8e431cad126e24d8be090a72f8415f885289370bdc60582f48933126424d81a8944f3fd44ea8ff68da32ec4504860c8b7f1bd442d404d809a16fa2a8c6d10dd2154250fc6d903a11cfe5ac873e806300dc0184a1d806e156a50dc1a30b7b195c2de410f97b6043c30489e912011fbe50a8bb116fa1fba40fc4c7099102de3a680b7103d284e067877c94231e743cf81a2941f02a41598651079d281e5f083bb05dd27f64558a44910f2d6444349e5885e2792255cbdd16d212aa0fcce6303f2399244cc1bd0f42226411141e59762079245bc251044518be795862f1e590c5e45b8316914f1c7456e88a6923b27a448e451f842606b42fe851e8f2b265c3ca4849976e219c42449fb97ba2da436f881e87d731f41f5445388a6197210dc21b17cd141639686f10a09229646288a493f3181c43d49f7848a08ba2dac8a90b6926860fc81a8917727b42a643eb815a02c41f546ef915626822bfc8a9084d0fae5f386110afe0fac45d86ef0359043e217810e84372e2c10d49f5957a2b0c59f410f8c1227a408780448aab1e845bf86ba86cf15541b349af8c0e1dda1cfc9db073d26b648b81ac935723144d54915901e20343538915035926ae4f485c38cb62e2c46843b98b860ea203ac07507722fcc03983a28ee726ac6ad8772899326b426445d5935a17521dfc9ad077d07566ad81d484d3356c4d5826884c3356c13041d99ab607621fec9ab07f9002e4d5800b1c6a392a1b8c9af06e10ea64d783a893e726b47a549f1935638ca4f7c9ab1c61279e4d68f4c93cb27a4302890493c323142bf48538772214a336c80d0cd922965c588a493af27a42a3462b97c20eec315426590b20f9211ec9ab135a356c11e84c9136a09924eac48b036a1d0a4e9cadd0e4e2b2a234c48b08d12746304810f0c4527163048afb0ef5270e5ab888684fb2f840d4827f04fa0bd24e0cadd12ad26fe434879b0c2926f613f861a9283043c4a049b58ada3c5a4d7c9af17ce41045c69042935f41042b29042935b3d044d68f41125e3d0a4d6cbe3067a3d0a409c3d70cdd16460a6856514c61c3a09ec14f027907e640981f917bd0d662a583590b2126ae71381bd1c511efe5ef8e4f1cb61efa4d3c3bb0741268e04f860712c916c62d185b089ab13544d148e58b52167c5a347ff8ffe3fb246fc8df11ca068a4d2c2c707dd02fe1e280be9347133c4d0ca771485267638e89569337125c13949999cc607d4732497b82ca08d4116497584a218ea4b9c25102e208d42ce822e92e3061c483496f874e311c1d2496d8b4601fa4b5c3d3074525a62cf868892cf261c65189848b07068c403858292cb10bc37242499ab609224b1c87f1e4525861db83a492bf1e943d381a292bb06c40d1495b856625dc4be854492af2b4464d8ace8aa31cdc2a8417582ea05f415b495587960ec41d143b9875e0ee2225cf2b08963cb24a9c24b1cda3a0227ccf2b09f23cb24a8c52b0a4608923e6c9511679145637b8a728617182c18589048277145409d424b8f9a092a139c7cd04e5098e3e682628b9f1f342e742058f9a081211ec7cd047909963e6826492a332245a34327864e0bc24a7c3c517c5253625c84ae88ab2f8419c83b308a9252e1278222929301342ad494193c6188a49fc59d00fd22c65ac892b16811c165da893d1679028e05380a30c1222c2282ca0d10b5123673885050a1e1c12245c48b091a06a2428c60110a11ef63de8bdc92732e2c32c88d090f3239443c49379172264c1f649339e562484796483781ce20dc3a946438c8624c64398bda924b256c4ac8a388987130c5f0457997ce15e465485808dc31b845ee492397ba18e43d8854a923b1c2432249198c021e243bd42d38f0e1e2c1694911976a07963d4862880b72f7c12881e500b6077a02ec05d08e1240e15986770ca60bf2480c6570a6511ae301846a91ff1e143a848fd813e028c38b86d50de2237247dc01700220ada47cc17b07c503b604880ec91ef2d2447ac7ad0f62068a478c4530cbd1cfe3d0873e91df251c59e483f96d220fa3e6ce8f10b23a320f7c7cd03de23a470341ef83de387a474ce111c2630a46ff48dd8b721aa246dc59b11b30ce434448d7947232a451d46b78d6e1af40d641298b460f1a084c1090252068a148cbd90522068246acbe10972) (ReplayFast.packedGroup 6 0x8c6198823107bd2c5e49e90050592251c2d189a717b12c56140836a8bff20342ff447d97ba1b7c3d0885908fa039c3364b1397c60edc03e836a961f0944373822293cb2bcc4f24afd942a2c3a3dbcafd15991e5e36f8b570c31090e3db8cad0f2d0906120808b04852c465ab8b408fd32f743d48bdd0dbe213c45042998dbe2d5c52041a583421f1402881a484f732343f48464830b0a6413d415f82be061448344ab89562f72587cbaf15e6238c4664b0d8a4228da02ec05d08cd183634386850b7231c444a860c8ff72f9c2ae87fa95d327fc5744b0b8f422dfc1724b098a163d4a14bcbe7052e06a2306cafb0c192c1e5ec803d01ee157a581c9db07d9140e28183da8ed73e1c1da454b81061dac2a5430793be0c1a451c6df11452bfe5ab85b916911f6e5ab893d0fb5269627289a4827b046c09e81ac95fb32bc56546d591da225422186d495e32f641e287d295df1cd4574caf512ad2b863e28882891b39043df8e5d09190fae5f38b0107d52b6e4ed88e3118a24124e0c71f13812b4e4f589df07492afe4b9804715212ae61db883c92472b74565488d93d219444c7488797ba18e44fd482793be209a3b2cbe107661d92382cb7d0e0916de0de894b0b6e2f7a3f2c6e712951f5e46289e912091d765f3861f08211d5e19c88ee8e4b2dfc32788088b1f2f745ab858e8e430944373863a89e313043ab42a185aa2ec43908bdd054228944958886852f10b414b847085430a842788be109722a82390c2a109e20fec2cd8179095e12e45f04529863a19b2150cbdd17620a8449587a90b810a865ee884f16d21b7c49182a10e4a1c8456e875c85432f7442787d717b218f45b486df1762167456e892b111a28942038529054211445f388370fca17145ef488d941222342288be109ba20da4dfc683137d2ade0738392956b277c1a9429d853a077a557c2990b591b6e56e89ff0db515161df85d6896712cc191c32305e514d61dd82b710790d4e2a28352875b053c1d68534895718e42554a83909e1b7c3a946db8db629e422849e18c7a2782501ca0315052ab65ee89fb0dbe2da431e84510c3220da555c29703511bbe32d8bde827f2f7436c8753027e07421c9c61114821bbc1c94aa5906e2902444c53118de14ba3dbc7b711112a860bc85a3095d28ee56e8489941228ea241c48909062fca445c7a9111514de34285368af307443a980e70af1286e14f8a1a84bf2f7c12f8a9890732edc41c4a9f8cb60acc45e8b8b131d2a7607286b30ea12a6e2f681a29073238c41c462d8c2218b254ccbdf0aba052c0ef4a979c82206640c824a89bb130426e46e9865e148451b46d58daa28ea269c86909a503b65ed80f501d91b0637486c08a9f2b942a745fb80a217ea075cbdf171603aa0f5c1eb0442068a1cccbe713fe0e62549c845108e2b2252bc1eb14ad2a4601f83bb0abd2a2659c8b3315911ebe16e87ae922b3ce42ea4913922624521e6c3bb07410ec61d883cd07492776054841e9347095431d4875917e275a413c65b13111ab614a89a28a9b27745c488750a9914ee168853a84cf1ab441341fd84ce07f232ec65d0c022a22546c4e513c7262464889869203135c50c47af85b61eba313cbdf10ce1e6c540444997b618244f486270c86112446947af89ae1362395c8c513d21eba313c86d0e56189c469890092832f6c43689e312812a2e1368f2295032f7c375880d15011aa631386a8875b31b41d64a8982021df2543c4d7046a08ba2d7c79b0cda0742280c5af0bd621640418500950b180449086e4950722a43f0462b97c20b2431549e18f3619b43ec4579827e0aca137cbe716fa278212dc25b04dd0fae5f386f70af10e665f383eb07312a061d68c6d0c6d206e40d824a94cb364c35b8d908f2b32443ca4a5d8c7a194c2ba4a0b857e20f22daca0b0b69286611a816514b928160ec827093e33ce448849ef9ece13324f3c33913470ecc1d049a186860d144d04973807e0eec2b045ff97b61adc33685ff0a5d24ce15b83aa91fb28c44f98933098e20044cd457997ce2e2c46285788f732e2445d42ad83820ab23bdc99713150ab65ef825f05591bf65c086fc8b9f0cfc14981a08aa317f43bd453b868614ea1b8ca190f4a1542053c0a70f7223f2060c011001e030211bc5cf046d0816102823684cf0dc4133425b86e2096a2eac9e70ba924d64f38f609223279c7af41f183e227c20f7c1ef13e1098e7438262916b38744f7473d912a1cf244cc7a9113116d649485b4817f02fc5f0485d837625ca41ac09d13451d7e34189108eb702bc42e464d81421d7a2dfc09d0c99141600888348977093c45a40a5814a12ea120c859048109ce49a875a844328142df41038f3a1412010c9eb0042040c1e341318dc204c2084c8c7044102ee05d810884d309a413948718672258237ac1bb14c9012e5ed80f70095041611a8a6481d71bd407540059b26364400281048d270ce41db866481d72f7c32d80ea8d231a4c43886910b0b139417e41e797be2e2c43385848077077c01d81e6935b26b453648a5914a2f9a53fcf671edd29b6159861114da06b24ecc1bb04a213ba200c9d9080119ce4ed867293cb23144f246f3876e0a5433244878de6121a53ec2bf0879283e0578a0e94f709440dd863a84d338dc1344a7397362d445a34a7191ea22c2535c42f14d5)) (q (ReplayFast.packedGroup 6 0x1e6c4348612843715b45184145829a051c0a2821b17bd04e609c814108a10866009800d052a08623ddc7a112561eea4f9c443129f257c41445398b36101c29c44c7946227cc4da84c68cfb0eec41e4655929e2c52133cbdb0cfa1954133445b93fe116a4c2c65b130912be164859b095d0e5e1cb8bda95432f9c0a1847b03d10d965c0836516792a3e48c8c7910a1298642c884f0451169e1e98339075507f612d85a703f91ef605987bc94bb2c142758a34911724ac445443197be1574218429d8aca2e0414e4a5187760afc4b54a4382e20f924e1c8e3138528fe6ff85210ac126363e2894a8ba70a3c50340c38172030c3a841fb931a07ea2e8c5d10ba626d47914271849209c2500c347126d0d362de842f0699270e5308afb02ba20ba2b0ce07146d0fbe3cc83bb07410ef61f783bd0ac126a65be892b16910916122825317e523565f083bb11a9056e4f48a1b117e056c4824581962e2f821a6c9e9069a286a2becbe70afa32bc2c0474993b622fc4c1473d85821d2205ac0a117b621cc39e89df0169268657d8a50932f396c738498f8886248a28acaf50a2908861398221112918b65008bdd0fd22d5c316494195ba039a487c0e1121d23f65ed88690cb62ad2461c65b13be0c72431c1ad0cda194c404427d807e09f242ecaed15ae255a30ec8e30c391cde5218c77147d088639b8220849b09345ed485b969e2dbc35d48498c1225023a4c4b90e91185e25c8616908b2f841e2803f0bdd13f65ef814b09f90e1e1c3877e90532f7442784aa8fe7237c4ed89048fbf136c4cd4675946223f479644db83f219d223acbe709b611d416e44d397b627a4269470597b6182422744a597ce0fc425282dc8ceb143c4008bdf000626640d442ab8bfa1e24155460d92561dbc5f145c78cda0acc52e81ac8b8b095412b86ae8b83194c4cb898e8b77213c4148848878300dc4d043078cb62e2c18341e189722bd41e0405383761a6c5ef833913562f8a017c02f00a607822dccbdb0c1227a4439865b0a5d15de11c857687832b741e0458382de23220c5ca090315073e5b4881113522a3c0e745259172234228ccafb1231119638e872f0ce9111e36f8add15de0974552437384aa219c11342e3856622e44938b02834f0b8c42088471412069c2c942e38b3a0b8c1b98845108e2f6442e8bdb0d06236428c8be085c70b8c343877d17c10b8e223868505c5111e5ef83730b3a2104422884717b2111c0d188bf08ca14645f0446591b21f7c471828f0b05111e4318bdc86e70b8c342868708850b8e3be8be083172d5c2c940eb95d62bdc3534055831603ac5ef8847048601545f3840709d62f8426082c91541087e16489a68317062c5f1892a8317062c49e833d0f1e2f820d3cb5717b9062e0758bdf108e062c2ce82428317062c0d38339043e0b8c0758bdf108e16e45ee8b5706e50b8e0d7867f17b62f644b482db1201087e0d8867b17b62f6450c81c30091069e0758bdf108220c442288470d0a1a1c30685b917ba2d5c57f885b0dae1f8c232418b81d62f7c423824281d7210442380eb03762f740c581a701d606ec4238841125617020d3cbe3034e28244e141a7837206dc2dd821f128e1a245ec418b8d0e1a145ee85b916ae164a075c5a30b8a2f6202ac0550b3a03ac0dd85c517b103ae07582c917c103ae0c5805517be1a0c33f867b108203ac5ec89e90346230c2ce88d90b862f8a0c5cbd917be211402a859d17b62f74110818b038a070c2dd85c7120200043f982b917c1062e02a859d17b628645ec4055942a062c0d38841108e2df422388ef17c601545ec41a79082062c4238bdf16fe23bc2928be30f1e2f820c5c8410d0a1a1c1718704825f069c097818a8c3b2edc30e4aef8dbe2b7430c45618ae2020c2b040c997b20324065804110752ba65f3855d07e62092570cadd047527be41184d884df2f9c579826e8ddf2f6c12a824f0dde14ca449cb7d1126322459e48fd946223f448b8f2a876b0ed44f78f86911b06f4111453197b62234328811f0a6102d632d80b48f2b194c4cb8b8112561e5442f4495941212522dac8e10b6928ae4958a0914552a4638e8ae893cf18843a640398c1600e24f2c33915710086305802112091d965f082c90ec915962b28b8d17cd22ce459828f05dd269605880af0e7229945ed4117823e045c2fc46698c16182433480e883e307c470881ef03ba37b46138e1286932f8c497834884572f64020822a8d2326945f1415582aa1a4229ac2bf0a6926860088ae08b5f16bc5ee499d989e268237ec93d0df925be4ed896e92e702744f2492d95f626721d6c17115dd04de09b83ac89670b04259488995222f62269c4d317b5137616084dc8fdf25cc5ec47b992561fba2c9cb45194a2cfa15ec59317bd061615e81848bf322245ed42d785ae17e229dc8770f711036206853a8b7b24b42de41fb83f63dea3bec59b0592279a0cac14d032a1df2106c0410ac1008e033802304192c6650489c2962f12e40124b15962a2f8a068c0d103590b9e5c582e6931b0724293439395ba0e4a46dcb7d1319232e58b8be088e3039c09e42dd97ce11c4610846c80ab093c198823511960b6c16e86e6809316ec46d402d809200b40f0404380aa010c0f0496f93d625ba1efc28f06d507ee7be838503f50bde45c8907122e0bda198c5a30d11) (q (ReplayFast.packedGroup 6 0xa842d2867317be1c945db8be10ec323143cd812100a60eec164804d05720dbc0d9893915e610bc482472581c22edc2d28be3076e1f84339833911b2014c4b782de89a7059c26941378dba04dc51c46738ce62f82366c0b113c119ce5f38bb70b4a2f7c4da891913d603843be84af068e05d45538be3158a2aec5b48937109e1b7c07389e10fb90bf61ba82fc855b2f7c0a582ac8c3b2f9c20384eb0622098e4ed88c70dbe213c56e82630d990f7e1ef8a40820304043a545f781ce1e0a2b6c2cd078d150e07389008a6f19b4392432994aa243a18fc0410d45098618f899a839b0ca40e640ff84c203fa280c73115f628d21ccc39904d11236162848c89ab0a3c24d448d807e133c1418a068897167c2a143eb859a211210dcf0d1e3e086a1ccc23700361e7a00ece65091a398a00dc01d0036112a19fc0a90156292a11bc0b10166292a110c0650b5907ae210841d16250646781826c82cf014c070c7a90ec1014e029884f0dbe2b741314053943206ec5f08bd901c2059c1108a1900a62f8c34989bf02cd014e0de805307760afc5ef88690ada00fc4ff81eb171606420b3c0e114322f645ed8167038614d2070ca1903762f845ec80e117c608dc19c869b143108de5f0822117be0fac4ff84af0c3903865f08bdf044226ac5ec80e1046e2f6a070c22117b22f845ef833f15e6238c01f83bb07320384339433f95e616cc257853714ad08865f08bd9067e2f8c11083390d36286219fca19037628642da81bd17be20a44fc422197c22edc5f384af04410c9e19f824082cf059c01842218ece26820c8c19116d22f8452c8a6d1156135419341eb8bee07ac11085ca83d709cc0f5439996d21e6c28083990cda06b431e8ada937f26fc5ef4a1994862f643048a1917b5290e4278add0dbe098a257c4eb080e12ba3d7c2d5157112be0b487ae82eb0fcc0ba84ae8be7298c2f944af89d612e4257482d92920e823eec72715ba1b7c5778aa48a870fcc2a147db96fa22c23dec4c71eb506465ef8b8b03211d865d8818a81a7393c069403d97c20afc192803c872727fc1c943fd8f522ed43ed42638ec21f720fac3fd04c5054e5ef815303ea20b22a1c3390a86212a356c017002a1e64356473794621dca1efc737087e0f7a131ce4f1cae2c04131428996ae1bf2125c521049509b6785826c8327393c5ef8f0312c61ef4144819304963c2a494c94905711266494849881a70ff452140cf81a6033c3a54a1b8b6a286a136c26d05112c0671b849c95d72bac56c8acc87b72f8c146854306d502465ed809101ea0f6a56dcbdd16d2137a24fca25093e2b742394a53899e2f82505c3390766282a0fcc81f133207e42254a439cae092a51bc5590aa62fca50bcaf315b50f7678583dc8a1f167c2874a03838a1f02091c8c1128612fa007c00f0bea048a25fc9e905cd0b3e290826882fb3c3425f4051859e05f402849fd85920eec2cd83a08fdf1fbc5ec49b585920f323d7c4c1095d112e2258be08ebf2f840d4827f007907a623c81e8807b0eec01e42cb851a0b2c05f431f8a421272144c9f10f5e26d478f404b97b60f4c025424185860682042c75f17b501865f0831f0511011e023806104820212474c859109e089245ac25510da088a234ca5308d109261248a37116a23a4138436f93d60dbc62783a2930b196c424450f84ae088a125ce3717ba254c125850f1c9e12724b9cb350279252616482cd15f61c7422e49358e3a116a489c9db0e352446384851e920304fc08d81ad0c2227f246ac1bd0b2521fe13f803d807a186a197c35d112503fe24e80ff065d21465f384e905b91dee328877a88632f8c5b48570837f06fc218484993d22342423c85105652066489866c8f7b3c0c5f089f10f5e1ed478f852113323c2c1fe88188d9b238c366443b97b61a0c21d41d983b228fa27ec4fd17cd1ebe79d89108ee73cec49a45d59e761752136c26d1e49174643f85d087bb21fc79242639cde098a125ce6f049507c60f88e4683df07bc722432f8ee60f72124c249065d16ee3cd85ba8c2f27ac4c245a78b3e169a028c3f10c2d00e61658038804301440104749988e1eba24cca17093119f615f867c85b70b6c46a46ef92761d22171c0b305c5183649e860c8783095c37742c385860f02251c2cd09451ba604f8972826f04dc5ef44b389662f822e5c9291405123605587bc887721245ed423783aa167c50c890106861a6a102cbb11631080e781800a83cb08d45214055859210ea005c00b03de0924101400b801638dc72285cb040a08dc73c80550919075601b81770596252202acd6d0492080c3748b0d147e07546f68055108e2f740f240559ada092410181d517ba01520ecc1d9040501563d4862900aa13ee5d88a0909f5265e5ef8e4d0a1e265a4dfcbb7137d0a2614482f283ab2f6c6bf873903a90f561ea83a291b7231446d496b800628f2148c2cb05211fbe11a87ee85230edc162803f0521128e58284a307111f8616a896a893323843f0426f885a1264137491987760b241d1471b921e1c6a281cb011232084c0d64207840e27ac28145238b3e1a4a1d3c3a70a460e8a581c2c905712bfe44782f295af02bc0548902847f158c11f4ab591ea18ca076cbdb04a203b2315c28f0c551d36020803f0e9927ee5ee87b8921f243c482461397ba18f44fd456d97be) (ReplayFast.packedGroup 6 0x135c56e86df0092196c42c80e7050210fc23089c30cd90ac627582b112990aee0bc807d05750db6079846485032f8c140865506da2e0404180e70b1a1434204866d1172259a03ecbe300f90ee60b981c304450e464e788570f010df65ac8a1511ea26a21bbc4e510aa0c343a940498b3e01221b8c993071d02ee2da83330f3a02ec36f8b6915ba16d405b436f8b6a0cce36f8b6909560732170c8c513b6170216fc80d143d03c60e1869b03aa0ada023c239118a13b41e689eb05be1e64468860b012a159c02380f0809301245ac800f17b6095c1708361044622645ef852b17c21a6c37e42e182e605dc15b845902ee05cc5f08a0915ba1d045d78928839b097456e804c81ab2f9c21684110ab2154c51b888f09c60732024c00f17b6095c5f180d505c205e42ce86a106c207145ef804901690406079810081ab03545d78332857728245d78add02f611ca0ffc1ff05750cce38e89a083ff0ddc1be8bf281ab2f6c5f18be100fb003c56e86df0b3e23641db8339074a095c34d82c50a1e29840bd87c50e9a07fc03e80d501950cae3fa87f713050bc646284be85c701043a742d99ede0cfc51642d793d21c4c1c842918bce0a42161c16904b50abe23385630cdd0a8e78185d0854322fc3384291832e3ff412d84b702d10a2e2d58ffa851322742f24263913a3fba121cf751f1507067b985da837f3dcc7c54197a05a17a20bad02d07cd05a681683b881130224199415382a62f720b3c56508d1055600985dc817b0a445ec40b58f420a22023c0bd008d027604e809f016904fe1f8873c826b06fc5ef4131815a0b8a097c00d058504862d488ce823b2b743a6404380860da2047c33b011d03fe5188675046e1e7c07f4117877e176207ccbdb0cb617e2007c00f09f5014e3f18524801f003c2cd80e0801f04bc02980f90542003a07cc3fb07e22f9c3d48120801f03840078bdb00a62da40978a25080e2f9c0b380f90c561d6c08b812f080e2f9c0b38a16822f045c1648be0822f23144f48be1077600fc260882d05e22bcc49789070ef6045a07cc12f080e2f9c462800f17b627a40298b69144a213c5f083bb02621b7c427812f080e2f9c4628167001e2f6c4f480530b7a2da451289270b661a0c310813f001e2f6c02985bd025e101c5f385b30c421a0c4938be105920eec36f884f02ce27a45b48a250486130c5718ae5023a18845ed8683118a1e944af87f311be17b409a81e301f21f9a08ec11d02d20d140e082af17b6159c04a85f902aa14ca0b4cbe1080e2f9c4628a25082a06bc01b8af303460bc448386c1022d04fe22880e7156e04d408e87a50fe504c6416892f0ef61f7208bc921135903e602085d280a7038409f8be3076e04bc0078bdb0486014c20983390d262b4c07c82d7082a17d40ff8095088903e60078bdb025e104c5f183b706722b4c098805302d204fc34986df109e28941218be10bf610542fa81b100fa07fc04a85f915ba0f7c53b8a790d6e032c020874b13ce03e449d8611022e0f3a0b4c12f07f6038209fc16701c204c45f1833917c2285c4fe4135918a2f6c4f48a490a621842098c12f17ce101c070412f801e2f6c5f083bb059204c45b482a113d204d40b4862b007e130416c82f117ce059c3748af3118a286c3eb89070dae0dc4554832b11ae08d4097413581c204c4150800f17b604d409f87a50dd2286a09fc131026a2b7436f884f16d227fc3938542823b2f6c31e86510fb204742fc413597c20b2456e86df109e003c5ed8131054227a42de8b690776090c5f384eb0e4e0c4427f874d118e04fc09a87a512561dec21787dd1562059c482413582622da436f8be105922b741218be709d613fc1dd884f0e4e1d3409f8135009904fe5f084b908660bba09ac8ab152a28e2098cbe105922f8c09882d909ba2f9c0b380e1142e2362098c0e117c21b7c5ab813505922b74427813111ae0a3c398874d01ce281c316413597c60ce41dd87a90a960f6a098c24317c62d5c19c86df109e2f841dd8be709d61ea439384ff15ba152c073811b07b61d0c1ef8a0880bf27a4486400f832e003c5f082d917ce27ea007c00f01c10136073811b027e06b2007cbe1009a0b241dd81970542003c02988c500be0adc57981b302621e9c3f9836f085e2412098c2c915ba065c1508af3118a014c1dd86df109e2da441c836f120a2b1c4ff854280bf2f8400788391369003e5f0804d032e0a841218be709d6052c203855d09fe098c1a18175056e01b400782a300be04d4098426384862f9c20384eb06222f840cb82a104c626d20cbc0e10516065c12142d9895e0382145c0e117c60ce43d7824317c21df441c861c8487090c2cd80e08487090c1508bdf0516090c2d282d90ece2f7c14582430b4a2f9c26984af17c1134e5ef828b0486169416c8bdb0b7a134c341867f17c21b7c4278b6907760b243938add0742039c0ba86cd08861f722d2cb8111150b6616c8bdf04862f8441c876085b32f9c16c84af17c10b6636f884f04862da45ef8be107760b243938add1506039c36682d917be213c36f82e30b5d0b664da836f125e24dc397424397c60edc16c8bdf0516090c1648be084870e8446c833d04850b665ef879b05110a2e5ef86730e4a1e0c5ef86730e4a2f6c32d8bb70b4a23144f482d905162f823c1cbe30ecf26ac5ed47258e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c5f0829514122b7423983c5024205020d4c47315b905965f382af05b9051e6598add02832bec5674137837a1b9c55786ba826712f40de86630dce1aec11083a0823b136c24b40bb924e02ea07fc53f0aed028678b800f1cf2028207bcb9f072103d64ef8927153d02ee5c582e0813f2b74548406190b208d40264053841e06b2028c859046a11c2024d005096d00062cf800f01ee02ec5f0805300022df402488eb0b950126030805117c20eec15f800f025e03dc12783b9056e0eac1e583d10376088c530863102f602ec02989270092000450786db0db2047403c87c50266100c14182fb06ce2bfa030c049000202ec5f080f7001e06ec029824f04460594530817b124e277c03087150cae04dc04f86c715b901860288be1001e04bc07b824f07720adc0dd822314c202ec02989270092000450789df11a2231c09981b100c2027c1be8bae80c302ec024800f17c203dc02989df11a2231c4938001079e014415f816502f606ec49f812f112a03d438a81c90db600f407f8ae700c206a403c847f0f8904de44a80f4823b2f8415f83bb03921b6c13f861b023904ce0b2817b16b21f1423f83930dbe250207fc6d90f6e1d4c5cf8ba90f260dda07bc0bb000201244d58bde81e3225412e80f481d73ff426840e38ac22a5a05dc0bb001e06ec49f805117c6148c0008afc81ab24ec18340bb809229a4000c59f000102de35c867880fb2a743364001800202dc00784bd00fa2f7c49f83e311f228245708763138101f605b80b480032f8405b8be7038607140288327048204bc05d81bb037a01245f18b69124e00045ef865b13be0adc206853507760614147807d046a00fc44d83bd0d56109c2f589b712b60d4a03ecb6917be09cc493865b13be097456e86df0c6a208436a8a39141a192c41b80f510b201f40d640bb97ce01440e281c3016e02ec4938be3064e2f8205dcbe102ca1b7c56e8be700a207143e2840d051e070c0bb82b7000208240bd804903762f7c32d81bd016e277c193818517c609cc5b486350daa208451c8a0d0c9603d40d685eb028208543a840b780a2167c05b83470cca0eec5f040b797c20124007859f01760f8c5ef865b016e088c12c84bd046608e4028852317c62f9c27b812f057e0eec4aa82b90746103c0a3856906261b8423684670cde120c2b289e315ba249441f40bb8b3e01440b98177056e19941dd8be0816f01445f086670386167c09782b880fb226c09b405197c202dc007804900a226ac5ef8053037624fc57e4051801e01445ef824f037602ec05b804913d2003c0288bdf03762f9c1278a99012a014c49f817b02ca01f4007805117be014c5d740bb8b3e088a050ca31003603fa03ec8e315d62f9c06a89270dbe2b7452e8a3507220c4457b88c706ee262a029c24f0b3e25241f183b902ee0ae2028c0a100fa012405b805100a6003c139859f044603ac42140a1816e014403e8c2502ca01242cf8a610f422e0407b407b924e2fd4272807a80fb06ec0de8051016e0124098865b00fa27a405080bb046a226c44485ff0b0e2e0205dc0a1037601f40de805100a602dc02482731702210c3408132814306f402480b700a2014c0bc817b02ca238c57580f104e6249c36f8add01c615241c886810ee20b1c1bb807b96ea209a028c05317ce02dc007859f017612f442c823500a2003c2cf80b700a601240bc817b02e605dc15c82b7059a035449587a110e601ea028c2230b3e012436f8b6915ba16d444380a104ba110c0d18473155a06cc0288b028267249c32d89e901ee04cc42c889a81771a6c295405380a601f44e4864280a702dc2da8add16d21b7c2d080490cb601f44f4800f00a602dc0078add0b42012432d89e902f605940b98177056e1a6c25e8b810a4a11f2029c0bb044a088c26c88e90142221c508825d0346110c23081cd00a60fa205dc3bb16d2196c4f481bd03861a6c1a382b7126e00dc05d8859046a0dba05dc89b0abe1aac2ff84de816f2b7400780bb17be06ec49f80b7141224b20e8c6b301ca1d2a07dc529115d03c65d48af70a7503ae4f486810c0a0f0205dc0b5016f2f8c2cf88d9129102864f4809f0142181439480b7078101f6024800f017601f44d58bdf037624fc57e82570b3e07541dc892880fb012405d86e9001e01f40758bdf037624fc57e40eb85e21c2c40340bb8b3e02ea071c5b504ba263a038c07101020da206aca25124502ee5f3800f04ae01241dc80d50092003c20b8257050202ec17f8859044603c40ea81bd0c66135c000825d01d62e0206acbdf055a06ec1f187c504be038c47d80d481ef18cc32d86ef04ba03ae16f827311c6249c32d86ef104e24744ca899101ea027c36986c70a92074456f867901d62ea443b88ba81eb1c8c54d40d587760aea05dc281050a04c4493800f02f6012432d825717ce105c4f486df15ba16d405d800f082e0a0412b8285026205dc1dc8049037a071410482b716d218d456e83bb0f320eac06f855f0082119205dc22914c208e4119883f0c2602ec1b780e7010620dc1dd8a11035a032430281c90e1a03d407e80f701f61ac415487ed130a209c463892507e6035215dc79907550a1600781770092095c1dc80f105720adc114879909da038c2b38083107d0a060ea82bb0e3a003c20b8257044603c41dc8be3050a06f417f836117be) (ReplayFast.packedGroup 6 0x183435d40719216230452781070d7501ae0008a0916ae1b7c00787a10aaa2dfc58587bb128e056424a8be30b522e945cd83b70c821dbc083812113d60954127825715e62f6c0638a5906521652019c01516ae1b7c51d806b02b200cc56e8a09014a003c0388bdf00ea06f43d888f5045a25b4039407580022d5c0198a090b2501ce12e85cd017220ea038c001006628245ab87a10b2501ae01980011412183c0de800f16ae17845ef87ad0f6225b4038403397ce01ac000892b17c2003c2d48b57014a21bc0398bdf0066252a035c5a9175e2f8c1db806b128e0e944f5801516ae1b7c51d8159164a003c2d480a50b6e2b7450486191482251412e807517b602841278bdf0cb601f2035c001175e2f8c1db800f0b5202945f38b5715ba21ac0398bdf0cca252c0dc833700d5041e56e822701421d1c083825c81430144113407d84aa01f4457407580a21bfa039c00f000216a405285b7002a2d5c56e8a090dbe1864520886b17be0f9442c8051027a2b0455980cf02021b92036d0050521010e2d185a91199005600a8a0880132de4004402d89b60982010cf7b1efa0dfc4cf8521023900560108015000200b45ef800f037225b45ab85930f5a06c42178afb119900b63d0859316ad00560008021002a0294006800f0b521f945ef886f17c60edc19d8121175e2f843c781b116ae21ac4a1825d028d0086000802d042a2df40398001005a2df410a800f014a16a42db87db17c60edc021894b07ca017c42c8be1002e198c373824107de0e8c0d7803703aa0cf44f58add0ab62f6c57988c506f2236c30580210d8a195c0af88e1158210bc363806c80e71f344958947128a250c12e8be317c21e3c0d4406d8d8206b2021cbdf114a029400780010b5200b410a85b70fb62f8c5ef870b005e2f6c12b83b717c2005c0ea8a7d03420514021833d128a250c58d889104ba04e2021c0010aaa2d5a017c8c5024612fc16b876f0dd100b6000800f005a2d64437892b17be02845f08be7000200b45ac892b10de2f7c00780a50b52252c019805f07762ebc33183a1005e0f9411982390b6e1b24458804300220a0c03285ad0eba13d423b807505e610a2021c3bb07460e845f3814b00020d240d0834b03aa1ecc15380730086096403640a18b26221418781bd12da01c62178afb119900ce000812f09ee04da017cbe1076e003c0528001005a21bc5ef85a907ca08cc11c8b5917ce24ac2db86c900be252c5d7814b049e005c331824107de06841d1835b006607543d98043085a00bc43e402d805a2f82035c4f7049e052c4a583e500be069437388590df61c743c682e31105017e0db894a805b0294007805f005a2ebc03581b712da01c2035cbe700d601c2016c05f000200b400780a1036e25b457d88cd11c2239c47a818a814300b456e80a10b461c7423940a197ce0294158871d08e501c64718afb119901ae2d182b0805b003c052805f049e2f9c0a58be302260edc2d4894b07ca16dc00b8663036e08e4119820b0dce0e8c120833d006607544f58bdb00e22d5c36480bf0f66010c21684230059010e0398be702960284237806b021213d4118402d805a010a050cbe7029610440b285630aae01d2038c0011702075c43586710cb610fc46389e3154201c4208405f80022f7c5c081cd00022f7c5c087a117c607447818bdf17021e845f183b70b522e945cd80170336078c32d89e9067a232c4a2894316361dbc3c783ef024209740d9814509020d743028d6d0142095412b88af0a5e2044353820f031e017c33640a19e2e003c73c8e371bda0924720881b1e163c7c7b38f530002080c0ee81ef132e291c2e883bf032207044f485a91f222f7c3d08e4d17c62f9c1c18fe7014a089c42c86cb027235f40508f5b1ede090c13b83d9052229343e886df15ba039c29341e397be00044358b5683a31f34477894512861e3c12e81a8839b2ebc49e87cc80bf22e402f4139801e02942d48227046608e41db812107421e3c0e6813880e32f8c038826e839b0ec440989608337000400785a917be2f8c1db8be7014a2f6c0ea8a7d0dfe068411c8233028a2d5c435833d128a250c4da83b112c222441d0812104ba0f5c337813990b22e6c5d287a10dbe2b7422e846101ce128c3ba881905d1005e0088017058a177207dcbdb0cb61e845c088af04aa21ac07d87cb0f920742099c72906b9044e147828d0dbe2d5c51d40a5814a0734030800f00022b740bc817b141211cc2d481cd10de2f7c5d78be107762d6449581770412066c0994061984a2b740bc817b141211cc2d48b590dbe1864520892b0f46298411d806101ce20dc09c8b270566201408989e2814b073412f892b141200045d7830f02f605e444284e6800f24ac242848108320bcc27280a5061a29c43aa860503c61f0c3468699000d097e50481cd04be00043ed87ad0f6210bc0bc8af31269011e4628af316fa0eec495804711220fe43eb88490d3a1a3c38d84e5103a0c34003407785f2025403b425f80020734495817b02f20a040078001039a21bc5ef85a917ce052c5f083bb12562d642da8285059a239c47a86c9033611bc12f843308520092142c17902f62bec22e4281861e2214273425f97be05dc6128133041213f212cc4f50cdd0886504818b112e248a10ac93d175e285444941cd82e605dc0bd81790283)) (q (ReplayFast.packedGroup 6 0x10bc456414792ee25e448241458b6a29c20a0c43503020a6a09ccafb0c1227a445c82f7059a151a015cf1704d207e40154137850e07fa038c2bf075e01c2099cf0304d904be3e0813e82471e845884121916615c208fc947127a1e3a053cafb0e3a029c217845c823b0b04278410b94f22bcc4ff856e821326644a9410196fa2d5c080835d0d75041e5d7818a81a3047c37880d082031cb424340b98fa22c2405240b181621e8405c40fb867e149a074cbdf0ca6203c15e40cf8a7a154c29c40c797161bdc433886281731bdc4398536802b00547e940a58a0e0ed2050ca7f048501fe4f583d30e3501f614a83b3075501de4f48943054101d649e8b81104d01ce1e983c680e30f2c1d1406f951e1a2a035cf17148e258c0c889f112a600743da406984363d6a033cafb0e3a2a3a030c66906ad017e34b81ac80b33f6c131404795f628244718baf00672b741af402f95ba1c74568402b9e0608f2011c9d117b500561c18424801f1f443b5838509921332003c1f10f7d00060008a0916ae003c003897b0b25003e0078015049e001c2d486e2802b00045ef886f17be000400a87a1031500565f1801500022f7c3d085a9175e1dbc34f8b56802b00540008bdf0f42062a00acbdf0002008c00780070b521b8c12a875917b62ebc00a8bdf0f4208d434483c7128e27ac3388b810cb622e445785ff11122f82011c86f17c5005600a800117be1e840c5401797020d743e6401597c22f7c00780070b521d645ed87a10dc6095435f8b810c8e196c4578811101627a45cd8ba5059a08d457d848f117217fc44440078002005c5ac8033002a2894007886f16fa1f6c4958bdf037a1ec43d688e5049e01fc1118023000e008c15f8be0800f10bc5be892b042a2f845288bdb07760e8c4f58709144a1f6c0de8a610f622d640158be1042a294451287db07760e8c5ed81bd0e3a29844f58be1077624ac4498ba50fb62df457988c5060a0de446d861b0082001a015c5cb088d008e0078001002a00cc00b821510de2f7c5128b5916fa24ac47287db037a093c111817302ee008c4498ba50e3a298403f87a314e61eb43d88af3118a10bc030841909022f8402380690f8a00ac02c88c515e624ac5be8b590dd227a416b83f90e3612644ac84e50db200ba02ccbdb00b227ac1c589050e36182c0e4806f040d016600781bd17be093c111819901d100be40e844c80470edc2ee82950046224403b4017800200cc00b8015144a239c017801711c2000447388f500662f8c1db8b7d002a2894090833d16822d5a017c39d065d005e00b8be3006600545128001001e2bcc46684a7095200bc5ef807f037a08545be88ef066100be25484a7144a1e845bf88ef042a1a2200bcbe3002a003c2d48baf076e005c332806906761f1402c805f04822f8200bcbaf001e00bc2d48be317c2005c03380330e562f6a02ccbe3175e16a45ef8be115ba003c1db86650676005403487c50ede000452882bf04820f1c02c89eb01f6088a033c08f03aa1b9c4c6402f80662f7c385800f175e16a45f18015005e2f6c5f081d500ce1a8402c829a80cf00040198af317be1c2c5ab845d02661552028c3d10b3208fa019cadd000200cc00a8a2503161ec43d6842f115900ce00780150b5200cc2db817b15ba28940bc87b10f5a10bc57d8ace80672b7436f8baf0b5200cc028824f04ae2f7c5ed8067128e24ac5928be3076e19044a2865b1286224412e807d0312058430b406780a2093c5ef800116ae21aa028c03316ae1b7c0078baf0b522f9c00a8a2500a2251c4958be30d12019c0398be3076e0fdc20e842100e201aa039caef10420564039871f020d01ce00a8a2516ae2bbc00785a9175e251c4958be30d1212a456e86df014205cc0bb814080a31c740198add16ae1b7c0078baf0b522f9c00a8a2500ea2f841dd8051000201cc5f0800f0b522d5c00a8a2516820fd4210841b014a052c2b28add0dbe05dc3e286e7053a2984437836f17b615e40ef89e9012a0e3a052c2230fca198c01b8a0680a32bbc050805102ee1e8c373866300d20e8203ac00116ae21ac5ef407395ba2d5c36f800f175e16a400a8a2517c601cc00785a9002a289456e83f107ee10741fa8421083601c4113883b008228cc57d8ace80e72bbc050805102e605dc3d185dd0372074a038cbe302ee1f1414a8b1280672b745d785a917ce0054512829907ee00cc1278071128e24ac0f583ef17c101c65ef800116ae21aa019c01515ba289414c842117ce0fd420e8b57001e16a4019894712562c4c5f187c5076e01aa019cbe7002a2b7451282990836108420e83f716ae1b7c522800f0b5201c40008b57002a28945a0856515ba0a642108be707ea107436f8a450b5205ec0bb87c50066052c37387a314c2042c08d827b01ce0cb40ef81ad0a2600ac455836a80e3089c42c811b0e3a1d1c0418859021620ec0738041035a22ac2898be317c20bbc1b5833b0f3101ae113836b01061d1a021c2cb17c100ce5ab886b17bd005600780a5002a00045048add16ae1b7c5208619147600cc0358bdf00e201d40de87b1045a16dc4b6804314921f340ac807311e9010e021833502ae097203aca090b2501c605280150002282456e8b570dbe290430c8a3b006601ac5ef800f049e16a42db8227014221645608ab3027a033c080807116fa) (q (ReplayFast.packedGroup 6 0x60401284ad0572011a012cbe1004a21bc5f180d0804b12b42508fe701a200940238f911232087c032802901c101960688be312562f6c0ba8bdf01a22f8c2858f511ece12b40008fe7094200947818ded03ba28fc78b8dff000e080c6be8a0501d6151472781d91cf201ac35280471f2209dc1ec824b035624644f5892b16b214842da8d6d055a3dbc3e88a4d021209d4266806511ce00b2032ca09000237fc6f68d7d140a2f6c0048be715f63c5c29080330a8e20ac5cd88c71172117c252825908f61f5202fc0e900bd00a639c8f0317c6142c7a880011bda077451f8dff000e393c5ef82031ece3f9c73c8179148e01ac71b82a3022e1a9413b83d90396037c1dd84ad09422f9c38e8add019200a43e0828305b601942c081390082129421681b508c9072e6bf8a0500363dbc3e88a4d021209d46b681a9099905d63d48bb10c52177c52d402d91ea27d2012cbe30a162d640008ded03ba28fc6ff80071c9e080c1dd8f671e2e14847e98a0901c22b74023882115de39e47c88f03051e291c12b8249140e0094151806904d609dc02087ff08ca179c0548271144e20040f7825903fa05d401640d182fe060414d8046812f2e043d0865b012d01be48c8afb13d601ba03bcbdb0c1221cc3d0880f0e0a043432786490aea2dec140407597b6190c03a80770e2e1c8a03ac93d17022f6c2dc864300ee21cc03a81cb1186034439142c796820b94161c9470d110b062d1869307f902161db85a7010a1a4a15dc6e10da625743e342b18e6604343ec42af86ba1c6a07dc93d1225028635280fb01410ab66be8bdb1c9e28b41cc87bc8553215c2a7412f8b3a04ba153c72f0a3e102c12a8456848b2f9c2ae83f3104a21fc121403b848a00ea029c35100a50a861398a5e853b23ec1418504852f01e414b4293906e039c0da89d5052508865d78220852f122c149cbe70e1e21440a18aaa852328f451380810f121d4411d819a85173c5c51781a51e06207a144c08303350a1e45c86f883472ad40d140b3815a02cc1b8864508ae2cb418a42858376094422b837085032dc41a8416190f20582027c04f018109ee4a781a281ff0f24265858901fd09be4938bb710ce1e6c30a86850d0e1c64357870b0b76031c2028895062d09b601f823502d605bc2e7426793fe2b741d6426395f623c463c865c84c32b7449682670885097e11a803f052627ba103c7890aa1035638e887315ea1bdc5c5870b01aa081c155846b1422201c461886280f721cc0b280f70e3a2bec30489c5151e04c40e586cf0c4a1cbc2e386b500f5092e7278dff1bda0764502824a839f09440dd8be316d2249c0b280f70e3a227c5308ae10c261e2c3c3872f11561a445ba81ce8177249c4ed88c5017604c4195850284bb095453042599cf2266c71b849c84af00046f681dd147e14846ff827101a505e6727817881eb2e2c493887313be03d448841799c6e19820b1c06715f62f8c07b81650e3a04c44ed892702c6095453081790d1606b43f68b590a2d05e6430871d02f208443f587ed15b22a320b1cbe30262276c49388170d1606b45ba863d16b2058c31a89cd0fe20e1a129c6390241093e36c88fe8063135c501803084933d4413681ab037f3d445f186a5037e0b6420f4243904a0a5a11ec8f50681071e1b981c6812f02cc05780ab10e6025a11bc8f50b1d089636f85a9166a06ec53088a0841b10a416e41cb90e6072a103c71d15ea081a0ffc7c111d1073639b81ff03990806430838c838f071c11241f194d22f6c5ef880f0ca603a4100888c83b307646ff8ded0a42281451440e39bda077405081ab0a42038a0f1c6df1e563cb448d84f9123e0bac45041239702048a0eac7b1128a2d0200dcf17049606ac00d40eb8ba214840fa40699e2e2a2c0e8402d8e0e03aa00dc069145a006c11b802c83533c0c11e402b9c9e2f7c167802b035101ae523806a80b30164084c5e7021103ae7fc80eb02d106461448a4d04ea042200ac0150e0d05d67a880691ede0832084c1e302ea096c0b481f11ff20054145406b8322042403540a18d4a028428581d48483194417e420d9ea208320acc15917c5074678b81d11e0606aa11fc81f017108f6290802a84632bd44ff802e845b05f43de421b91d623da109ca4d00d9083610680af001d01a678b8068841b3d445f187d113ba003e78b800e8417065c3e8825b0e0e01240b4420984ee065c3ff81eb0585081e2498c63042507fe00d82370fbd075e12a886d0c7506a678181a883ab3d4c51640b98e6e069405082770ffe07ac0e08f6f05da178c0ea825b03ae3fe405c870683f32ebc04e8842812f19b40d686eb101102367b381c08113025c0468088816302a405840f5815a02cc07a405189e6094c0284155801a05520bacfff02e901267ff804883e33ffc26841ef9ffa05d20f5cffd0091078e7ed8fea83af40141d44197a00a065a0ead005096907062ea81c083a724542eb41d18baa175a0e6c4c70ee506a62638f5c834b28c47ae419b841a2f620ccc40f0be5031e3cd80c6831f0ccc5ee411d8b3a04720c4c867134505ee2cf8a0a82f30b7c5ee416597520592004c9ed001103de56f80f682ef12345f0401180221ab20b9cb4b16de2d220b2caf90a9905864ed869717be244c0d688bf142203a20afcbe316d215fa08ec4070239056645484308297) (ReplayFast.packedGroup 6 0x2d64495802d17be007c0008afb0e3a27a44eb882b117200bc28c806b116a2a9c55188d4805f22e40008afb0c121c74367800916b224ac016891d035a2604036401195f61c740178011059a1172008c02f15f61c74034801f17be01845ed8899005e2f841db88e300220e8c041406987122b72032c859109e089a030c061000200bc0148f9113d22bec38e845d00ca15b2030c02f08b201a2017c02512562d6457d802d005e02b45f0865f150a0182017cbdf003e02940128b59125600b457d89e913ae20ac05388b900d624840178be0814f009400f8bdf125624740008afb0c121c74367800913ae22e44c081ad00d902965ed809191320234048402d91ce23840164025803e2f8c01288e3076e0b341d188e111ce23d422c833717c202945ef80a717c6009447183b7059a0e8c47088e711ea11640528f910b920192053cbdb01071c7427d8add16ae0f945878747143a020c06c80c8814b2b0c0c5402595f61c74012845c80d32bec38e845c804b2f8c57d8025015a197c5428068804b2f8c5ef801f014a009400f89d7117206b45ef89470002002457d86090e3a1b3c328806c814b2f6c0488bdf11320232048c1ad0e3a28240708add16ae2bbc1f2883b00821d92046c0e10dbe0994450406d95f61c7450480e115ba2d5c36f803307ca08ec5cd88590f16046c1ba8b2713c501a65f0806180d600be164811309860bca012c047043e2f8200fc02f003e00940008be107761e8438e8afb151e2e0403080e9035a01a45f1892b0566278c32c80a680d32bec19c845511222a24143406197021c7457d8a8f00ae2f8c49582b30d16278c4f580950fea1fe4030402f803e2f7c0348bdb004a2bec38e805717c624ac5f083bb037609445308afb0e3a282422e8add008e1b7c01782cd01ce2ca411283a313d61912035c0a906d901a600f8bdf037600940008afb0e3a015c5f1805992562bec38e8a09005e2b7436f8b29123a146412e80e680af115422e404984ee09ac3ff806c803f009401580251fce011c7c88049004a2bec38e801f059a1172024c01517b635fc010402b970228245ab81d5014d00865f1850b1ece3d440008f031bda077451f8f171bfe001c1018a0501d6151429081f50e72393c5ef84fb1cf2092c71b8249005635b413b8f6f03520f643e884cd00b100560008ded03ba28fc6ff82031fce2bec38e86090d9e00245f1850b12563d440038f671e062bec78b871d0a4237b450484fb08ba00bc2da8e7911ce2e6c52388f504e20a8c42d80d30a8a18bc0d58249145a09dc7b783d90fa229342f3819704b605a40f580150091007e0128be10226011c7c88bdf1fce2bec38e89a7128e01ac5ed8251014a289402b8295035e007c05f809115ba0e241ca88e111ea216c00085211c9e37fc6f68d7f140a2f6c71b849d1e063c5c73c824b03561c7424f8ba503ba28fc00381f512c62f8410180eb0776106c0f18fd3011a25ac7818f171bda077451f8dff000e14846bf8a0503ea258c10180eb1c9e3d9c73c8069049638dc01081ab047d01a67818f171bda077451f8dff000e14846bf8a0503ea258c10180eb1c9e3d9c73c824b1c6e06ac034849d05da07342f180a10411029600080251e063c5c6f681dd147e37fc003852100d635fc50281f512c62f8410180eb17b61ce402389a7128e17247c88e4f17be3d9c1dd8fe717ce2bec38e8a0909f611740178add16ae1b7c73c88e711c22e941258e3711ea06ac24e885b0d9200ac7b780a5015202b4001833f0a321e2430080e708ca0a440a8858b15c206546b680f3051222040d489070b1e09e405c88c702a607a47e940a59ece13ec73c81cd0382028413b83d91fce2f9c293808d0fa20e0c109402b9bda38dc78b81ab1ada00aa046c4fb1cf21b7c5ab8add14123d9c78b8fd315de0a6440081ad027a266c0da885903c62c1c40f8a27017101ae012804717c2269c2e483bb07463e44032c00115f61c7430486cf00120cdc4a38ded03ba28fc6ff80071c9e2f7c7b38be104060eec7818fe71e2e148450484fb08ba00bc56e8e7911ce23845cd8a4711ea0a8c4b1885b0c5e032c6be824b03561cdc04680a104ee0f6403280a9015a1e242328a6515c235b4020819b059e0d5471b834f0056207c7a98f7b099a029402c406580022f845ef8afb0e3a117447088e711ea032c56e8a090c123f9c5f3806507063d9c7818f171bda077451f8dff000e13ec73c8a4712c6080c151852703a61b7c5ab8d7d049606ac39b80a104ee0f642f1819704b605a40f58a4d0fa23dbc51681a51ea6207c03581ad115622e44b88a4480cb000457d871d08ba238447388f514121b7c5ab8bdf17c22bbc0d68a6501a2094406f8065023503467b38f031e2e37b40ee8a3f1bfe001c27d8e79148e258c10182a30a4e074c7e982ed1c9e35f412581ab0e6e028413b87ff0bce065c12d816900921c1c3e88d6d1ede0b3c145405984ea0162065c6df15ba0eec38e825101be0194258874d0106032a035cd7d1c9e14846f68dff134a35b4134406590b2298406680370dcd00a65d78afb0e3a238c5668adf03da288c51089db127a182441780090e4600a436789cb01e206343d8885a80532ebc57d871d11c62b3456f81ed1446288457589db127a270c304882f00121c8c0d686cf06ea272c328898916de0632012cbe102fe)))) (q (q (ReplayFast.packedGroup 6 0x4cc6b681d30d4a09dc1ec85e3032e096c0b481eb149a1f447b7822d04d200640028a651172239c47983190626050c45589930af6059c0a2402b97ce2fcc2ab802b00a9013620d80430c3d01260088be10776007c1668bdf000228245ab8aef1042055c02481bb004201645ef81bb16ae282436f8add00221834166871d175e23b44d989c7137221744ab82a911ea2be40b9805313ca09445f18a610099014e5ed8053072e23743b4876d04990166349843d17c601645ed4049803e0b340088be107762d5c5048821051e1eac5778fd31e06002c2888fe7000237b40ee8a3f1bfe001c7b3871d01c239e452385d1005a08847c8843d17b635f4532824b07ba01ac0be8737038201b47b3806901420122036c1bf05da2f8c7a882770a1608b43ff8f6f0bce082a035cd7d1c9e00042908ded1bfe35b413440698dbe2b7438e8290805b2d5c008860d005a007a030cafb06320c4c335851a80af2f9c5f082bf07760e8c332807107e603fc5ef81bb00a218c433787fb056e0c143d9401f803e015a02fcbe1098a0c8a02bc71d15f6117202acbe7007a10b45f082bf104a1c3c121875f08c6138409b403b97c20afc5f38bdf104a1c3c3af8477007500de36f8a3a805f08cc4fb402b97e607dc1c0808880432f841dd81bb17ce13a416a8021053a0914097813f068a061403c87c080432f9c0108be10776101c0dd82d500a20ce40428113019e0eac08c863109660f2c2a0843910a500865f18b5917c2101c2ae81bb05aa1c740108add0dbe28241928a3b05321e5c1478293081a23a40bf81810f820adc14b401f97be004400f804717c22f9c203855d09d2246418d83130182119c0a48b02803f004400f804718560b5438e8be10776246410f831b060a0304373806305e61424250804100ca1a8a00fc0110c1a00ac00882d50e3a0edc02386650252055419b83050f8223a400f402b97c6011c16a895516b22f9c0288be112322944189830517b605d4318802107e212e4428847505e619bc23b842b0d8603ba010cbe107761c7456e86df14760a3c1798509094223a43a6401f97c2044c18f82f4802f08e41e140118022000457d871d118a005c00f81bd0376070c0e28bdf151e1c2c5c580e9005611545f182b3004100ae0d6802b13d6276c4388be317c21e64012402b9716231457d890506f61c4430381870cb20ffc28a402191ce10bc14f8659130d007e008801700422f8c462800115f61c7450a8b7d1256007c54786f70e7e1e54345851504022e6c5d284010359007e5f1892b00020e7457d871d17be007c16688e311ce2384220845905ae0e9c28e8bdb13d6094417c88db08ae211a00fcb7d118a2bec38e801f01f627ac5f083bb00aa1172010c01700222bec1db833908aa224400fc8c5120a181c1ce8b7d055d005e008801f17c221bc5f18afb16fa285446287a1042a005c015401f97c2004450a801f037a1f6c5f18bdf16fa198c1638b56803f00445be8a15073a231457d871d004200445f0801e80432f8c5ac892b03aa10bc38d8be100c2117200fcbdf16fa285410a88c515f6007c1ce821515f61c743d487b114d610bc5ed88b70282117200fc017003e239c080401f8e3a2bec22e4017843e018408f875715861c6a008c02115f60044166871d08b900465f08011002e007c000871d15f62a3c5f18025035a1e52012c1310776269c1d1834713d624da010c02105922f82010c011003e005c01081bd004900860088017003e00045f1816317c2000438e8afb151e0acc03089a7068e01bc49b83ed035a22fc5ac80210c6900a61478a32804b000438e8afb151e2f8c5b48635035a2f8409880611402269a010c7f10fda26bc508401f8022007c01282c917c1007e00888d9008d005e5f0894917ce00445ef8017004a2f8c2ae81bb003e00a434a88e9005e238c47388e1088211641d1834713d60082017c01715f61c7422e402193e60082014c01117b62f7c00b802503762f8c000801100b1009657d871d00ad00864af8bdf0dbe063c41482850d51005e5f3801117be06ec00f88e9002e2f8c495855d0e3a008444c869504a2009416688e311ce238422083a713d61fa413d80b3031d009657d8bdf0022007c5f381bb11d2005c01086950da1008620381bb17c624ac5ac88e900022bec38e8bdb0736182428c89c5056624745978b2d16522f841dd82c90042239c470845915520d0c01286d305761cec0a58037048e094a012cbe117b627a43a682b1035a22e43cb8907122e186a010cafb0065005e2038afb0e3a0ce422a844b109610fc5048add0dbe00cc577829901ce25ca008c0110056005c1648be0802f00444378be317021e84000871d15f62a3c2e48021004a017c008800110de2f8c57d871d151e007c014800115f6028c01788e715862af400b402f80021c74304887315f621bc5f185c9151e188c00a809080532f6c048402591ce23845618abd06c9008649e82c2802b196c30488730b922e0403a844f0d12251c4f1401180223e440234011804a004400a8bdb1afe3f9c0104015804a004400080291f220052012c02505922f82012c02517be007c0178bdb04a2019444c8be107762d64495802d15f61c7450480e115ba011c36f85b5011a12ac0c78435116e24643a68447117206e44f582db10060c2c30d406193d6276c48c402f804a) (q (ReplayFast.packedGroup 6 0x2f7c11a800917b61de4529800d007e0eec5d88bdf15f608d40d8808f01262f8c5ac892b111607cc2b2883511ce181c02d8147077a0a3c062400d82ee0412004cbe100021c7457d8609000a075c3bb814d000e2f7c11a83bb00122ec4533800d0a5a094406b80df02d605bc0ef856511162f8c05e807c8013001c5ef800503ca25d40008005046a1c7457d860903ae04b400484cf007e0eec4e289e9001e1e4405e8844801f2f8c5ac892b0d561aec0058121059a1d141c4400d93d2000457d800d17621ea45ac892b0b260c3c2ef810e801b2f8c1f58023034e177c549400b856625f43594007800a2bec5ef80e103ca232439a8be1007e001a004c9e90c122bec3d687b1085e25944eb862311120574399810d0ca21c1435b8574800f282456e845d1146060c0144005800e1e845f083bb000a1e1438e8add16ae2b8412782891029001e002800716fa1bb4085400797be001c0dd80050f0a1c7457d84bb14c2229a003c00700122b740008afb0e3a00143c28bdf09762f841dd892b16b21b64055824f04220e240208859109e215453080c30d5606f4115812b0d7617c410b840b16f20a942c5400995f61c74002878517be12ec5f08047043e2b745f082c90776001438e824f042201045308065037206dc0c084a10342018c177400797c60edc002878503921c745f08113000e0afc56e8ae1049e00340cd40079fce2f7c004800b1f22001c56e400d808202045374007800a02ac0578be3076e00341f0800115f61c7478b8be104063c0c7b38f531bda077451f8dff000e393c00e8521049e08441c4804110b2213c166861b15e2033473c827109f2009c5238e3701a628a4075849d0036064c07181fb12c607444cd8f6f04ee207c00783d9099a0642006cafb0e3a00143c286d915ba28245ab845d15c2093c52080c311c20a240a7823680172f7c004871d0441002657d871d000a1e1425d8be117c60b24023868904320cdc3e0806504222b72002c00500122e2c00880010e3a2f841dd82bf00162f8c4378017002200140048be100162f8c000871d15ea1bdc1008b8b01ea0594137892701ee2f6c0068013000a00440048be100162f8c000871d0175004e00a800b17c621bc0008af50e3a03d45ed867d06860d1407b892704de2e2c37b87c1025e00c40f8822304aa17143bf8903002606b200ac01515b2139421b4015924e2e2c37b8af50e3a005448180ad0f122b5c5098464802f294433283a317b60d1c4f588730b861c244264015937226ec3db4013856a0b4a006cbe310de19f41a1834517161c744ff809f15ba1b7c5b481cf0f8200c40f888e9156d002e15f83bb00021c7400580d5042a05ec5ed400b8ede29441d18bdb13d621cc058884d05cd0026006800b17c60014437801117c20eec15f8a51134e0e8c1a389eb17b6196c4398b810012217c384831d056626444ca85fd01ca14bc05b8464801b00140058be310de00040068be10776004415f8bdb107a14ac0b1400d80162f8c002800100f5002e002801100021c745f082bf00262f8400283b700220afc00685a717b621cc04e800b04c1004e34983c700e61dbc4f58bdb10d62e04439865b00122d4c5a7831d002617f4103852f15da083a009cbdb002a06b2006c00b0e3a0882005c011000a2f9c5f0800b05aa1c743d08b81004203a40068693016900365f18b59002e0eec16a829d025e003400981b1068a0ae441e81f8802f00dc56e86df016a282414788ab0532269c2068837068a14ac0ff400b8f42183434f8b56800b2f7c005800516fa00443068a15073a2f8400c8be316b2007c00b8baf11da086a00bca51002e2f6a00fc01917c62f8415f83bb03762df43068a1500022bd438e802b00322f8c3dc8be1057e0eec5be860d00021c7400f8bdb005a285457a8baf006500b64d383a7068a0d0c4f587c10e2a0e6c155402b9592165c0f68485174a269c52883a70a3a2f6c4f587150e1202b415582a710ca161200fc04f086a14d200ccb7d142a0e743498baf003223b4475823d16ad00665d78a1515ea00ca005c001000a00443068a1511262ec410a8b7d0e3a2f841dd82bf14a20e8c5ed89eb00320014008821517c229445ed839d002e002a00ccbe311621c540de82ab0f1209541148ae0802f239c47082d680172f8415f83bb022608544d3833702aa183450a889314a20e8c4f58bdb17be002c0f0830505e5002e5d88ba51736285457a871d08b62b7436f87c105320f9453a885915c217dc3c38240800b2f8400883bb003e0b345f3800117be1c7402480050aba005c4d3843d07460d145ed800b00ad005e5f38bdf08962f8c5ac8be101fe0fcc574855d037618341668051175e23b447588f5002e288c1848019169205342c88099013611e401d401997c203fc1f983bb0366288c1848b490b2211dc337832107961ecc499401791da23ac47a89c717be112c5f18be107760b3444a81a30b7e2f6c076809504a219f413f81350f660ada005cbe700c20c143d9861e800b0044024803d17ce0e0c5f08f03001614441dd801f059a3f9c0008ded03ba28fc6ff80071c9e2f7c7b3871d0a422824070802d1cf208845238f91087a0e8c2e88bdb1afa092c1ee800517c20eec1d189a712aa2f9c028828d002e055419b805f009a00ac31886e70f66010c18082fb041900165f18f510a16) (ReplayFast.packedGroup 6 0xfc08e8013057e0e8c03880030fa6003a001cbe717c215745ed801700061fbc44487d30d7a044408a808b010d005e5f082bf17ce2f8c15983bd051e22ac17a81ad06060c0417d81b50332017413f40138e622edc4d04011800e004433283bb17c10046008801717c600343dc4011802e2f8c4938005000e00340088bdf002608d45f0800b0cfa072400c8b80802700445ef801700262f8a008c01717c6249c0048007000a08d40088ae9001500465f3801717c600245ac800d002a1cc40038005046a2f841dd803f057e19f408e86ab0022006a005cbe1157e002a00dca090fa6003a00ccbdb0d0623f200bc017001a001c0048693176e0b04118401797ce001c0048693000a2f8408e88e30012001c0068693176e28244e940158012001c002800d10da2f6c380886717be08d44ec816b0a6a2f82009cbe1000e004c33e893080272da40038005046a2f841dd803f057e19f433286ab07562f6c04e8927054227ac139865b10f6110c0af864d02b21f4c4db897906a6003e5f081c904fe126c1478add0c7d0036009800d0012001c0028be3001e0052009c017000a001c004800f046a06ec11482550e3a079453d860d00262f841dd803f057e269c3558010802f2f7c00a8009000a08d4009801717c10036002800716b2072411a8be1077600fc15f800d0fa609fa00bc007077619f43328bdb04e607e200acbdf0012001c5f18693016900465048baf17c62d640088a09175e1eb43d88895124500465158923138e26cc4ad856a801f1a4c11a83e517c209b41338be680130024070400b97c20eec01f82bf13790026003860d001e001c0058bdb000a1c0400481c901da012c39082d117c20eec13e400f97be1e8434f8b568017038400582cd000a002404b8bdf046a0f940b58583000e2f841dd803f00221bcc1d18be316b20c14006400b8012025c5ef800b17c62d640028007039208d45f083bb007e0afc00687d304fd003630d849b051e2b7436e84888017001411a83e502d6160c14a800c80130384007800917b6001c5f08a5111da2ebc47588f5031500260048be10002001c002800f077600fc0088a510b0623240b586f317c608d43558b590e6a0b341d189eb0cca1834005800f0f5a1ec4217400b8d76002c2c18be1007e0eec0eb86e700c60c1417a400b938a0c140058015093500265ef8008802b0a3c218401191da2ebc47588f50315003e0088015001e251c1024015800a232439a81e515f60e2456e401197be00260038be1077600244a38a09024500263d08008801f1ea40038be107760022006c00717c20eec3328baf000a232439a81e514122b2c56e4009820e1992003c009001e189c0008009001e2f7c0028007001a0ce45f18011059a23845f0802500ce2f7c0008afb089208d42e380fd111100460088005000e0024006800f00022f7c57d88670e6223c419c8be3068e2da411a8be107762f8c01f86ab05660ef43cd8501115620cc09d401197c200140038009001a003c0008bdf002e2bec433873111e20ce45f18235059200942e380fd1111003e0028007001a0d0c1a2882306722f8c1a3800100121cc457d823503761bd400c822f17b6110447088e704aa12ec304851b17c2257c1a6803f024e04943558b59001e2f845ed89e9059a2f8c26081210e0a264c397400f801e20cc3e7400f8e621d14239400d97c2000422c8009000a08d4003800d00222f8c00a801917be005c34d800f09dd00663988afb037627641178bdb04aa182428d89e913ae16f40228023021a22fc39988411062234c0928b590fb1005e57d8bdb10ea112200ac00502de05ac006800712522f82008cbe10002002422c83b7112200540028235000e004434d800f09dd00463988afb17b6004428d89d7034e19fc549867b024e0d8a00ac00712d2001411a816b017a2f82006c00913b60004398845915f610ec0038005046a00345db873115f605c451a400d93b22f7c3cd886704c62e04006893c801f13b406d8888801b2a044ed80e902c1002638e800115f6001c0028235002611640078703001a2f7c3d080150c6e2a2400488f10c8e06b445c80fb00fe13b45f04015800e00345ef8005031208d4009800f002a2ebc4d040158d362f82007c007000a16c40e181710e9200345ef823500020dcc00984590f422bec0e38b8111e20e7c32381ad0c4622e43058be101f600d45814009800e001411a80130e3a003c000800d17b62f7c439800715f6116454487030011004e295899c801f00040068bdb000e001411a817112a211644f4871d17b6182457d8905121205745ef88730f4227142298623033a19b4086844f00ee1924327857517362d4c5968359033e2b52006c007000a06ec3c88583056e11640008a7b17b6075c38e81e515f62a24381800997b618244f486230ca2113c4f1400781c22f84003886f17c62e041dd87a100022bec002810314122d5c0c5812303aa0b1c5cd8ba5128e250c1ae81db085e0b1444888350c0e098c40c890512fe0af4331825e800f003457d8007000a294c004821d17be06dc0dc81bd046a2f840bb83bb007e198c37385ef100606bc01c86ab17c62d645d8800f1256164c471830f02b60e8c5ed80d9111100465ed886d0045003e5f18b591256222c0a38120801b00145ef8007001206e44648177104500265f08007000a))) (q (ReplayFast.packedGroup 3 0x1c0454380dd1111002e5f082bf00260e8c4f5800a802f0ce45f185bd02062f8408e82bf068e0acc0ac887b11a6180c00983d4801f2f6c5288bb71341002e44486b701f1000e004801106722f8c00687b9000a08d4004800700062ba40054003800a08d45f083bb0012004419c8be3007e001c5f3811d001a0afc0dd8b5906860d1437a8bdb0b7a208c0178347002a00043988013074601c4001800f015e02ac1d18be117ce157411a86f517b6208c5128cab088606bc30182b90f8e04b40a487fd160a119c24882fb09a9003e0028235000e00240068011068e0ce41a2834310461bd40dd802f17ce2f8c5ac8be10776) (q (ReplayFast.packedGroup 2 0xd1c00a8731000e001411a8be1077600fc355801303ce29a435786f71716031c3298bdb056619dc45e8a51001626c4007857c80272f9c005400f82da15ca005c005000e2f84004811d001a1cc40078005000e2f84004811d046a0eec008803f0d560034001862717be0d0c1a28823002a005c05685fd0016) (ReplayFast.packedGroup 1 0x5ee8bd900021c742d185a914122b74239400180120044000800d0006189c5ef833917c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80820008090000000a0001000000000000000084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80820008090000000a0001000000000000000084000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80820008090000000a0001000000000000000084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 156, 173, 175, 204, 207, 215, 229, 235, 243] 0x80820008090000000a0001000000000000000084000000810000004000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

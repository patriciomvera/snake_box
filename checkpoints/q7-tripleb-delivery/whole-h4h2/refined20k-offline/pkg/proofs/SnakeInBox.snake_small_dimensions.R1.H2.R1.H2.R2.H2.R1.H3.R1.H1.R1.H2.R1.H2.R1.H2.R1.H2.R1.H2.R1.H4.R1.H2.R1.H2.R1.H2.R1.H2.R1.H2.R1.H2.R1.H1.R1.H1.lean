import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb5d64234)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x105147) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc658523e)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x73066)) (.fork (leaf 0x1c22844e899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11d88a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235469855)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5989b)) (.fork (leaf 0xce19431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce1a433863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e29c4782f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee15c1b817)) (.fork (leaf 0x1171a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c678af)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39857) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622b44682d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x15629451883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc2d7e23c)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x102a03) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb1d5c2b6)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x10c16f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x16625c49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd1d9c244)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b452825) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc7d8830e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19626c45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x112a23)) (.fork (leaf 0x14227c4d897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x10616f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122814)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1161ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5b036)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbcd722e2)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x19631461883)) (.fork (leaf 0xde19c31847) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1da2f45682d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f18d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc4581300)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd219c32829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10813f) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x123816)) (leaf 0x1101b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da39452865)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb6d66234)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1c61cc33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10c175) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1de3ac678cb)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xced96242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10f1ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e434839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63b4758e3)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de39c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2944682d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1942682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43a85d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437869) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd259d338)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb8d6a236)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1101a1) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e80c)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2844f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x108a0f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d638c658ab)) (.fork (leaf 0x340580a012223846010) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x6d05a)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11e23445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x121892)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11518d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11f80e)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb4d62234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1d439863) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd45a1246)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10aa13) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da394628a5)) (.fork (leaf 0x20220430841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb6565234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc6d8623e)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x110197) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102175) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x79072)) (.fork (leaf 0x1422744c821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c631c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xce595242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba56d236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045c8a1)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1422744681d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1c43684d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc357f23c)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x104a07) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c43786d) (leaf 0x131832))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c336)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba16c2684b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xb8569236)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c658c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc157b2f4)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10716f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1101a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x122894)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d439865) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c63867)) (.fork (leaf 0x1922a444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631461883)) (.fork (leaf 0xde19c31827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2b44682d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10f1c5)) (.fork (leaf 0x1d21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb4561234)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x123896)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x11b806)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b875) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc758730c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc05792f0)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16228448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1121ed)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5a034)) (.fork (leaf 0x1822844f899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x104151) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b45282d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1da1b43284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c72869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219c32849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43a83d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb355f2bc)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x140850))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd2d9e33a)) (leaf 0x3703e0600b916c2a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce33c63847)) (.fork (leaf 0x104169) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb956b236)) (leaf 0x16a2cc51833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d45683d)) (.fork (leaf 0x105163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45282d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c71863)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10a16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd159b244)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x72064)) (.fork (leaf 0x1822844e899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11d80a)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3985b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f88e)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb5563234)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd4da2246)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa215dc6370bf10ae63618124856f0f1454e42b38f121ada157cf2f02863cc2154c2a915210ab654885cd054d0aa633f8b410d010a9e54888410c7619fa150cb1507890a7e3898a02853707dc11f41c7838e2a5214ac0d101c60492148c65d1682196a147c3c71539086e698821b1a6509e613c8a9a851b141c551428b952a1b743ab428982561aec38786b6850f0e941d081228383070454a42859152289445d4283881a143a140c5370a0509de492827684ff2a741ee83c504f70d641ad811e84f3040447d827792520492139c413085629441364271953214e404b820a84df14e4281426d90e626cc4c5426791ae236409042638a060d541a9811e82032a6c47b810111f509861a28341023d097e54e82e10351095e18f8325024509567a88f60831306246c9424f8312364211bc1891b1d08d60c48d8c845f06246c54147828e3292115c147194508a60a38ca0842f051c64f420d828e32720a8c151192d08260a88c94840f0544649420582a23242101c151191d05560aa8c7883bf055463b41dd82aa31d20edc15518e5075e0aa8c7083ab002c63441c982fa304a0dec17d182106ee0be8c0e837305f460641b782a62fc20b2c16517c106d60b28bde82db05b45e9418382da2f420a7cbc30306053c5da41b383062ec20d8ca8f0c4106be54585b6835b0f7c54e41ab911a26820d4c3d50789069e1a7811e834b1b5c3af41a18ec61b043a2418d8d361a74557418b9b4a223c6d341899b0e00046c44181837a2a52015c2fd00560c120bcca930e8a2cb43a1416b97d22fac0abc60b152d027604e8a9882ab31b40958c6e82a3322c646813b8dca2a5409d8a98829b31ec5738c7c8297329c654814982d605dc549870b1529051e64c813d1935028662c8c5715c230b2005c00b18a63102005c189014205f460a817b180e05e45fb816517ce052c0a4814d02a205540a3800b1ebe3d745bb400b80162e120a3c147172505560aa8b9c82a305445d5414d829a2eea0a4c1491795052e0ab8bd8814305f40bd815302ca05b46148c2b1832304c6018c0517f62fcc5f08bd30302053c0a58bb3176a2ebc5d180a1174106065e18bbf030106260be817b02a630f461f8c2d030e30946098c0517e22fa45658bea830f30b460b8ad71831060e0c18b9f024e2e820c1c14b174506063398a9082fb30240988c0a82f7054c0bc8bf482a705ec0be8153029e052c5e28bc7177e2ecc5da8baf1746027c5d0417d82da2f520bdc16517c505e60bc816d02ae2f5a0bcc16517c905b65e68003179d05965ed812917b9055e0a48153179105260a68149177105360a8814d175105460aa8151173505560aa81571eba3d6c5ba415780162e0a0aac1471721054e0a4814f176d05260a68149174d05360a8814d173105460a881531eb63d645b9415380162e020a8c147171d053e0a4814b174905260a68149172d05360a6814f1eb23d5c5b8414f80162dfa0a6c1471719052e0a48b95029605347aa8f5316d905360058b7a8297051c5c441498292052c7ab8f5516dd052e0058b7c82932e2c0a3ca8d170d002e5448b7880130024595800a828b0024594800a82870024593800a82830024592800a827f002458e800a800f0024581800a800b001455f8006827b001455e80068263001455d80068007001455c80068003000455b80028257000455a8002825300045598002824f00045588002824b2a3c5458aaa82472a345448aa882432a2c5478aa6823f2a245468aa482372a0c00541199502002a08aca7f0015043e538800a821b29ac005410b947e002a084c95b0015041e4508006820b227c0034103913a001a080c89b000d03fe44c800681fb225c00340fb912a001a07cc893000d03de448800681eb218c00140f390b2000a078c857000503be429800a81db214400540eb8dfe001a074c6fd000d039e37d800681cb1be400340e38dee001a070c6f5000d037e378800681bb1bbc00340db8dda001a069c6af000503463188006819f18bc00340cd8c5a001a065c62b000d03263148006817b189c00340bb8c4a001a05cc5eb000d02de2f48006816b179c00340b38bca001a058c5e3000d02be2f08006815b177c00340ab8bba001a054c5db000d029e2ec8006814b169c00140a38b46000a050c59f0005027e2ce80028137001c2cd80048133001c2cc8004812b001c2cb80048127001c2ca8004811f001c2c98004811b001c2c880048117000c2c780008113000c2c680008107000c2c5800080ff000c2c3800080f7000c2c2800080f315fc00440778afa002203ac577001101ce2ba800880e31544004406d8a9e0022035c54b001101a627b800880cf10140044065859a0012031c2c500090186148800080bf0a3c000405d851a000202dc28b00010166141800880af054c0024055829e0012029c1470009013e0a28004809b043c0004049821a0002023c10b0001011608480008087041c000403f8166001201bc0af000900d60568004806702a4002402f814e0012016c06d000900ae033800480530194002402780be0012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfac6dd420787d23722102c205040e062c6d5420787d636e2102c3e91b8d06260c48205080635da102c0071b09076e12781db080635d20edc0071b0506e611b81b9080635ca0dcc0071b0106d611a81b5080635c20dac0071afd06ce0d9822902da320c10341b3829632ba0c1c183042e08140ed8c808307052c656416b83720f040b581b5030606cc1f644118d962a5a1ffce75035a39ca131c955152105c6551853504c504460958171026604421e4ce491c960d741ff43a3952a1d8c1d143c3953a0f541e1433587920cd21d2c12b0822045c088433f87ba0c2a18eca930ece0e92178c12b05e101f6094809700f90c6e4d789b1063a0c6a040c12901020cfc03e4135825605bc09a8110860f0c1c54a448592aa0b3a15dc12905750af615e8a9083430684549435795460d5c13744838cbe2cdc3324481952e1e9c59c87a488ff181c09887f1127618d2177c2ef152111f63ad8a9488f7140c55144798a1a2a8a23bc7a3152d11d63ae8a9488e71d1c549436d86da2a6a238c00110d505060a08a448287050c539446f800a228a0a2c1450af10f361e68a9c87970f2c54e446d87922a72234c1310c69118e47c8a9a88b704ec54786e88527000414941b1813a06c222cc8fb15351156095811086df0dbc54d437186e22a6a1bac37515350dce1b98a9a88a704a403e4031824e00c2169c00505a5113e0a084fa837f06fc54a419d833a2a4a0cbc197152501be001806e8327064c549419983322a4a0cdc19b1525113609586b6841f083c54c421184222a62109c2131531112e3a28a9288931cfc549400980122a12223c79f152d11162828aa288871a145484441825217e221fc689152110f633f8a9088731a1c54844378d022a4221ac68315210776004858082db07740b68c6118ae316434a8a9082db05b46204195832a2a4a219c8230c121982215ca95025a072c0e3442599ba1dac66f41a5952a1d8c0d243ed87da2f020b6c16d18950f461e88f24883f0f44791416b82d62fb21e0c3c117f9105e0e98777152910563ac8a9488173bfc5148f00864f37dc1938df8881339244958e4a880f1dd40f78125080b001409144039ada061c6b544019a82349468e43ff926e2aba1fdc30515820c021fcc5cf15210fde506839e87eb2a6c14383f395360ce41ea8374838b071454a43c386720f22140c3c916160f0a135ca2d018627ea100c92712462aba0efc8db03ab0a0455141bd89aa057c25041b78e1e1c54090418784d62a620bec251048105ee10081ff023d055639187250241054e38f87190241054654b87a716961e8a0a6c6bf0f3d051e026805f023d002e0a681df028e05440b28c8902aa06f40db800b02a605ec0be8c6918d6061c0ea8c1918b219245f541d597e230140ea8c1918b22fec3348a9083ab304c6008c11184e30e46208c4e836f06dc61081d5014230d20dec1d5014206f461c8c51001631aa0efc14b196505366638cc503be32d40a68cb683bf05946428209045606ee0a58cb082cb077c0dd816d18a205940de8c3a8377319c0b68c4b188105b60b28c37186a061c0a78c1c82cb053c0db8c22829f06ec1f983f502ca05b41f6814e87eb05ac5f743f387822ffa1f6ca91177a173c5df40079af2001c6bd43eb9b6600146da43e99b82370c1728a9c87bf2a4474189551d090f5e1eb8ef514223bda1ebca931dea12ec77b43d19e420d1c78f43c79e8205147a141c99e9200247a541bd836e309c0e483c102f6300a0dbc1bd078e05ac0db43c787823002105c20b15310f16363879e825f04bc0e581c487832fe404e8bfa877f37c47028e071bee37e46f58b0f1bc50e9e092813102450e962d9874687471b5c3ae43a180020b7414c8292873f280c5b289fc8727180c3d4438d8f4a2a5a185c3df07aa0c2c330438b941a28021c4c34f06f50e1e08380ff13150e0e09d809d04150e0654883450c6e18e4090437f952a28b4145838111120dfa1c0c0c311750dfe145812086f722a415b40b9952a1d6c06e80b902490de64c68b5d131d0dde47a8a9a86d71e7454b41f183e22ab206eca95062a03743ad436986660cac091421d897600aa10cca990426082c0488123043a086455643678122048a1b2cd311a661fd454b435d9c92392c16f893d1535069e1a581a6842b085454c435b8a122a8a1acc8410cfd0d563a08a92869f0f7454e4349952a036c0708758868f294c54b434595221a0c05e83418d1e049219dc1370415030e45288a7024102fe05f80c3023d0cde2148427023d0cd64aa8a9086532a6c47d8b5d11f902f65488683017a19fa18fc8f715350c7635286a7155d0c6e4da89b1135e26cc092869f0d422aba18cced9136e3b6a18bc939127e049218ac7571529089669882251a650c4e3bd877f155d0c3e79385431e510c364b6896b02410c2e3028a9a8613338c67c43078e060a2a17ccb310d110bde47f8a9a85eb2a540e38aeb03810bc635e86b685df02ec066868485db3c240a08f0a85d32be412042e784ca0a6a16fce49074e392a16dc6c3131d0b5619e850885a3386c718413f9d2204fc74942c79e560b1a167ca9d069a0f0a166c41d0a050b2e589850a8593220c09242af855e3cd2163c2af1e650b160a18aae858726c44d78aae85832104426829b15310afe3428b2f0d0d070e54a846108ba070a15ec9550b9a)) (q (ReplayFast.packedGroup 6 0x1094665432186420c8c55645d7855e12ac16381c88bab2a7417085d387ba0a86150828e8b97208454b44b390e22622005c2550966174c66485d10b96002a2e9c1b3001517462c68cb48b9f3a7c4b78ea084ab31ec2088c7c82d7173c0b585b504a9173e5498255008205aa0e4cf3f0391172e0b68164899705a426584a08b8b109465b45bf93aa274c4d543d987b22a722dec443015210f22ddc1570c120dca2dbcb350cbd16be3488693155d16b654d88750c120c7a17bcb3705ed16ae08280ff08c516a654881250b860d122d3ca95145a17340a980f88b4b133425045a38b86172409281210d7e0e1a2d0ca2d0b9a22ea1f2c833105a090c0ad8a9281c7111c071847680730f944a28a9a806300e4018459f816e02cc32d459d81be10522cdce170af738bc720857a8b3314dc287457f84ca15fa2cbc0c901a210da2cac7630249164e17182dd03e5033643684708177033405d84368b2333740f08cde8307109466583ea829f38a471e8e528143053c05081828b1f375c6f5458d99ba074c66f458b9c920edc725431799ba1dd466f41f59c920c5c72541f383e607d408f45899a621fbc699457b89ba12942718e6b09ca08dc2bd45878b9a2a422c2c0e50719160e7208e568173024c04680ad017116066ca82a51b2d15fe0ba823e87b30f6415b457d889202c4225457b89da3aac2b985799d7a15de7688ee08aeb223451288c48ae713d41ef82af095606ec16382088ae32a742368b0d056d15b66878d248ac3171451688be8abb00040904557931203944c84245847e2bbc122455595221a3430984428aa71c24390817d1525033e22380cf0719154634686030cc1153e29f839486170f74346830a8a9b11ec2a5c5391531152606080c5023d0a9643a82a5153510ee50f8a07140910c6218843b08f1151e258803d05f9083e1078ae9042115160fb84f88a83294454b453f813a10f229ec86f10fa11c229dc0bd086a02dc28a40f9917622fc07c80b88a5f1c4438681208a531c7451689fa8a4f0244107452381920344221451f8c0a1a34330451d8d8a0492081c98f0206262228dc8210e26207227cc0c709f114564d989b50249144654c821315a20852149c2b50525010e022804308f51436551853908f6142e0fe81fb023d14260e581cf050d115609984548a0f108c210811e8327064c57681948a0b072c0e781228a070a8c25a82fc89ff106c27dc5190a1d13e6132825102b6092a27bca930076073c0cc43f78e260fda256c6430881129e4438470894b395c72c82df1c7a387c71444a39d6a3b3a11acea51cf208d224dce4f1cc512667128e38891f37f4709448d9ba6379a1f4cdd31bd908be11783e8891734dc6a544899a6e3542199c3331a41121e6858d20885f342c693420d841a33e20a5c14b19a9101e65d8cd48807052c66743eb9976333a102c205094e3942102c1b5094a38ea0dac1b50946389a0dac18b093638520c5c007080637fa003c00707d637a2003c18b036a08140038d9c8317062c6ea41b587da06d424c8d6287db0e9c2478d4c874f0e9c2468d38874f0ccc2458d2286670ccc2448d0c866708342438cfa841b080c1068ce48407052c1018cd08297075c0a58cbc86570ccc46588d506560e9a1ebc76f03ce101a159c71712ca04ac36e86bf05650f1e53c86ea84fb29e4311408784fa021a115c545085d053e0a7822a8307053c623818307ae317a0ebc14f03ae0f1c62443d187da0f42176c2ed095913d61f684ac89e73b5c77344f19daa3b9a277ced71dc913b676a8ee489d73ab476144e59d5a3b02271ce6f049d13767238e5c89b7391472e44d79c8e396a269ce451cb5134670d8e32899f387471844c99be63822263cdf51c1113166fa8e0a898708a46ef41899aae0622260cd59031112fe6978d44897b340468b44b79a063462005c00b19e112ce0058cee8457311c0eb414f8456053c60f422b983630ca0e4cf390391082679b81c883773cdc79e416582ca33620d9c16519ad002e0b2800b19b505b60d98cbe82cb12cc0dd822b041205b40b28c86896706cc66144af836633020e4cf3b03910abe79682ae87a33c741e844ad9e360f4220fcf19083d12ae78b841e85db3bcc17643ed9de20bb21efceed07d90f0677583c0849f3a0412742379cfe08da09fce7d027e0f7c745413f827e3a62253ce37094b388c251ce11093737ec201cde507d7062c6e842299b4608a210bcda1042d081e6cf820687d3366c102418b800e0fa41f58d99031636a21f5c3eb1b6d0fa61f48dc4831335a40c441db9ace076a0dccd65037108be6b081b4800f126411780071abe100c6b74007800e35f224ccd49091f34d4246cd1f09173424244ccf7090f3384106cccd0407052c65c41d798ba060a0a5c3d7029608341018c7f18b6075a0a5c14b19550f5e62283c7983630ba0b5cbaf02d509565d6816a839309540e483c71e8d07260e48f4e84ab09541eb83c71e890f5e0e48f4c85db0bb478383d71df90bb61768f1087db0fb478283d71df50fb61768f0e87830f0478183d71df10f061768f0c849f093c1ef8e8e849f04fc74e4237846e0f7c7464237827e3a6a11ac23507be3a2211ac13f1d2d08a61148235031636c211ac3eb1b7d08a61f48dcc842f085c114818b1b5d08a61f58dbc842f0fa46e54207840e085c0c58dac842f) (q (ReplayFast.packedGroup 6 0x11c10543a587d21a6201bc36d006e0dd209bc137074906e630581b8845f182c11741db8c16076a260c60b098106263058188800f182c003418b8c16062a1b9ca9b02460a1c14e83728dcf1b141a0459b8b36048a372c71d108211f2029c5ef0a21013e029804f0335036606c82b68dc72a741a183d506f508fe132823e899f144c28b86ae828b145c0a24033873a00cc1ca42259bae37c41df84c51c32133c71684d31c82194c72b84ed0cf208942b9408b8c76208c40e40838116020c54a85cd0d4d196e4b4865a8dc315a454e834d08f11b7e2f78a968db733743be8cde81bb2a542e6884101b91b666fb88d51bf11b5669e8d05090d03a62be80e908951b464d08b69134518ae3158a9a8b2b165436381788d9f186421e462b8c5609e2351ca9b124a1a8a366c515110a26aa365c17705cd1246512849114051b2625d8a0d15251a7634e8b2d0a3d182e6ae86011ab5059630581650d7a334a0b2c16519d51af666e8cdf19962bdc66443519c1e0d4470643d986860f6235bc98716d2262235ac78d15322a8c29b83430ac60b32359ca931042112214cc29905f91ac654a815f0301190e321864502411abe0e881cd155917fe2ff84408d5b28145a989fa8d572a7419c83ef0d3d161e65b84071526339c674858d19920faa121c0c704a2090a174ca95030e161c23e424385d2090a354c1ad08b11a7e54e82d70d3d1a9e54a815306291a967298e55081238d424c40ab952616cc055435186a22a72351c873081502ae05584728d430f6c556469f87aa0f3234ec6050d1a198a34dc0450ccd1a6670083270c351a2e5238142897f12fc6948d1c8d13159419b847a860f2a5451883068d0f004400b81a705620fbc1ca454f952231042f080a089d702dc056843889cb14e42a744e389c613aa127c24f09d5081e12784e4837306e410341b3836633aa305c16519d913ae30584ea8453182c75f4217842e16041148de08d0b085c6ee4669842e376a11bce6d046d199e06a86688c8f0b7c54d81f50ee61dc41e4463d8c7a2a42300c833152d17c63238a908bd7023c33345ab8c7617aa2a9c08f0be10f9641183e48a9b1c742a945458c7620d434884348a43159c2a244ad95461e342a6440f8f16180425643a1868e14821a5c8cb06d223542cd42f781fe2a6c08282f70b550ad6207834b056a0e822fdc78b0c1a17ec25646838ad20d1c1ad408582ae2a240424681854a2a2c43c4407895e101a33fc94f152119f606b82b68cf339ac11b46758b9a0c52339c96f088919c654a8a2701b919ae25c81448cd3035c08f46678a2a1b144c5465b8d7e113232cca9904ca04cc10a4655952a19542d046579546159c1ad42bb8bfe0aea32ac8870b4d16660c3824489ff07dc2cc44198832106c08f44fb89f613fc20c811e88a70354229465389c61392328c65106622ab2307c203041a0c242c68cc88bb7394c09fc60f1cce04fa189ccdd0626337a1c2c3851c69083e1078a988b2b1d9c2ca40e981d20492279c5e3152107267578eb91da613cc27a82af03920b1c25585db07bd0cc66fb83311bf119466fc832d1bed193e6fb8b0f1bf1126e24d82348ad315a454e464d8e4625b44fd4649911a0a120ceca93033a2b140cd41ab944a06aa320c16302ce047a31ac6c7141a26222bcc065024511d66928d3a844b182c2bc412f825e2a5210dc22504362ab220aca950dae28c420a8b5508e918ce1238ad3047d0afe15f8a908c6334c42f78d3283db0c0458282fe83d307a40f68aac8c5f395c7708e6b1da208dc316c60b1d790dc658283708c57181409246298822261a313c399160e0e5a312c9ab169a2692311c98b16922642310c0030762048a30fc03d0329187620881988c37378c7018dcf091907e60fc8a9883df2a8c0fb826e83cf337466f81e703de048a1a0c68d0681185e2e6843488932a4c3638a0d0891020604b80808b9f18f4330459b827a0492205ca9b05ee118a1ffc40b07fe173c7038e191c02166a0b6c25519962a545498cb70b1a05b46698ce68af7102c1ff85cf0af515ce205857287a3102c1e844e387fe138a11ac5cf07fe08d21e0c40b078104fe1ff813e895f0954257422f8b0208ba103c581040d0e9e12a816b074e354210bc581042d130e2c084c2836709540d9461584aa05b20a5c16b04aa052a0b2c25502c906d60b5858104aa06d471c400784aa16040b58006866709540b58332831705ac12a85810316384a201c16b04aa100a1f6c25502d60fb2308c16b04aa0e9c6a5420d84aa05ac106420384aa05ac10141d784aa05ac0eb40a184aa05ac05044bd801612f225bc00b096d13d620584f485db102c17643df88160f7a275c5cf09d513962e784e4846f0ffc11b424f87fe39c4127460f8b9e3aa2305c5cf1d5517e631f8641024117ae41185ea80530654014819a8bef04e41094249848e2b7c12445f58802341468745f3940e282c55745f19522024c2e083448bdf1fcc3f781248bdb049428a8883134d17ae420871d103911ce549847316920d522f4cdf7065637e22f3c5cd146222ea1d9c18704210eae1d583b31559179616e82e3023d05f60b1817c85030a0454e45e398b21a5462b45e1982e18f460c414f9536388416f814e8bbf2a742b5825e8bbb099412345db9dc20c622ecca930b6220b4224432382d609541018309041a) (ReplayFast.packedGroup 6 0x1b143f6836a8b13026c04980990bd915ee6e78cb70c2a059425b874d1a0a344c25f8d470312130c5518a9903ee14e478a8d1d1d8a2a5c5498ee902c22a741a6856704861be46168eaf152231042a783190bc6161c10287470dfe121c3938d551a9e076c0dc86691bae0efc6f88745098a13441d2ce351cbe15ec3aa83a5045e122c6988d330b12087c2f4862107fe387c6f586ab1bc5193e68e8d3b0daa193c318479994061e643d147b184523b423bec3ef05ae1df23d7c63b15211eb620c87248f5707dc16a47a7996e2a4c1d2822f0916121c279820486a337dc6fc86d906a1054e0a987799112179a327c31706110e966e783a48ac3158432e461b8c121a4441585e0876b1d54327861a875b37ac3cd41079c92392c1d683b5155903f608380fc8b37354c0ed43b7876e166a2bcc03d0ef100ce019802d805a15e23d2cce70e8d1e8e4ff8b6b13f51e862f282928f3b0f5c66f479b9c021d522e9c2d70ba506360c685148f330b94364877915391e5e1f5830885cb0b9454e442d80be10b20f4ce491c961d7c1da83ad03d11e565008b5914090d2e6f784c505a2373c71a8dd7044a37ac7248e4b07fe24fc1a58df68f031cbc112434b9bde13141688dcf1c6a375c1128deb0b160d2c1ff46219c6a17a43108e0509a61d143298e2d09da39043c047938d920de2391c3091a2111c6391847102a91e461e482248ceb210433a441f8612121a1e0ce491c96162c2cd42c78782107c163478f9bb237aa2cdc93f0b351e36302893f06511e1e19c86f48d4f229454a80c30dba1a9a3c2ce010eaa38a23c1c6870ccd04c666e8cdf03ce04c43ad47818c5e15ca1b3c39d07320aac1b3477f9a9e06e2192c03b064a0c02199cc2d152231042f183328da719e4276862d1da23b841ef85d686070c14562830287db0fb4117457789da18b42bb85728d73048c032830485430a8454e46a59db226dc76d430f9c5638f4352830f1ca5113635c86d30899045e0fd81168efb0d341ee80c7079d1b3e090840f8c32103a2c0ca91152a16042e6894f0d9d1dee246848e8ef30f7417e477790e6264a3a1c0c30e850f1654b8a510789088e69882231a6511c60618470851f1db458a828e860f2a542e683068eeb16cc3478482819b21fc066477381fe0dda137c34d04dd1dc61a084828edf295c557435595261d9c2d9835480df0c9403745c59992171454a4561815e19820a6c60914a2053205cca95017215823b6c039056d1dae0bd847a8b8b100c2e2428f80720a3a253c871094d1d8e11181228ebf162c09183b19c920ec472545c586121714102400992a200222d4c0930b5118867248e4b0b1618840fa475d90e61c3a238c871111211c2315c6a30c5503f607e84aa8eb71dbc3ba81248eb30d042a985c10eaf2cf421f458181861602394cd311a7519561a086608163182c33180a7016211f2307c6d7134d182e05480b508f9167619c825e86930d241b580e70b39178624185b50a8d160654a85cd129e02f432a45478a8e1982255c8c1166223121a8c8cb024905ae24d816b061f0b7c70f425589560b1a11aca9d00d21a845568067079908961a8830f0449081639485e10c1d05ae1a885e10e52182c11a858102d609541028e6283930c3c0e443ff86a20c3c1ff43238e521784191457b861e15ea2b9c30f0ae5123e1a8848e874f178439483a689a30d4426842d186a20b420a5c5e1029506d61a885e10e52182c0da43338bc21ca419944038bc2100a1f6c5e10e520fb2308c5e10e521842106c5e10e520832101c5e1040502862f080a086131ca418444bd8e5212f2005c7290016340468c42af861e0aba163c30f058d1d561a88e168e9b1ca467f47478e5233f23a2c3511c311cee2da873b03291c2e38583048e7b208c219873d09050be617c84428e87253c2e488ba892f2a645518495092e2a741a681ee8e8304ec0d54479954611e457d84448e1700e4385473f8dae26d4378473d8b6a151e01c82fc81cb151c1b580e501b61bc239cca910c76253c2aa85a88a8f037c07589a683170f742a340078e520d442f08007091e1c840c545d7861e0bb42eb473783e613e2314c41113162dac314461f8d92283430f8a928e6b173405e80f88e671ca42f0840306121744106472f891206e2396c0550a210ff61fe81dc8e572a6409c85108e43193c6f1430f861e2a6225bc72919fe12da200cd2b0801161607585848447088c54c42958f3210cc32e80af05290586390816115291156223829508ed045e08b84548e5333cc0fc8cf48e4f347469485f48e4b2a8c28c834308891c7e54e80c707ba0ada38dcaa3069a14e437ccaa30df211ea38cc84115211c4625d87108e2b18b47684711896a1c3e4d989908e1b122c11745b58b6a0104549470b80821972383c9b30c450e6e1cd8ad10739149e29c85268e0b34c410f8d328e07088c6828d331a1e11d2380c5e1152231042f1820283af075c2f0c5e115211bfe6888d250da90b5629c82d48dfb19a46f746fb902a351a37ccb1f06b50d861b0839c8def1e243c5812083af075c05085e318851bd654e83cd15be0f2a09ac50702691bce301836a889b1c8c22646f1934e2d8c4d446a187a61a822cdc3b11272166a377cdf706d237e2376ce05077e37dc6fc86d91bae232c31886eb837234ec6a746e99bee0d2e1a58df88d33)))) (q (q (ReplayFast.packedGroup 6 0x35c286461f953a15e416784230ccd11f654a85cd01ba191c23e45e18bc22a5a30ec88d129e179a30dcd1d0371184644789090739110604784408c17199c17345ff903e19822fdca570d1517e63428dee8bd71a5c09245e18c12208c07145dd8a8a13441d6418b85c2062a104c1db0cd106ee0dd82088ba7187422345c1890a199c54e421f843e1ca2232c60b02491176232845d08f511165908444829b2a5c3c488230299129e4b384a68b3b02841f545879c0a150a2bcc34d0af115ee0ad85dc8af314d423d45778f36096c36c848d0c621c322b9ce431cad07ae66e81eb19bd087e68e8a990c9e087c36a455d8f3a33722a7ced9136e3b6a260ccdd0eb6337a167ca9d07de0b3a09ac1ff002604d2226c96d0f12113210bc4c1042d06260c482168987130426142af8312130a0ddc2af037513463a284d08a8b1d1471745438e8a38b20d9c1b30e9905960b2874c83b735540ed452799d21d1a292c543153114763d68aa28a1b1a2455143a7874e2a721ecc3d9153913a62ce8a9c894f235c25344bb89761cea273c52715310b5616a8aa289231b9454a40d98ade036220dc0950bd50ba613282e881df106c077437f8d921242187c5451521053e187814e839318b40e4422f86fe08ba270c5c1086912de33484870f0107f60fd81fd0bc9057637889ab14c60e0a0acc15d02b2047a247c611045d116e54c85390421034e06986c508b5122e3298e570da51226105802f042511c6385830088df34ec39744699a3a1bfa19ac2770a2a0cd409244419522024c3ac43a7868606a2041c6dd010506e61d381b8885b22343a143cb8c2611a21e4ca9106821d5c1a243ad89a639043298e570cf20e967628eaf063215da184c309085d0dfe682861086cb0d0c34f4335910a21cc237431f87060c52188c09d088505b60b68746852b161c3a3425b9c061d5212ccdd7075908de2e686a7133e179a043c0870a4900ce019839c84572a7419c83d50795089e2e98a9c80830104551421f8612001438181e682c3387c1a5404180822a6454e845d0ace0d340f7415395460d3437c40cb81960afa08bc55d0ccd043e353815306fd04266988d3300f3087c3b14069985a32dc5498a911882178c10240499366220c4d5404195322a8c29c8a9d069a058c54e804107ba2a4c01e8aa3069a01e454c8a2512c204242b4871f05ca0b5c17182dd0f2a143436482fb00d20124063846c8213258454e8041152600f403c8aa3153228943cc871d0a422a52077c159022d0126512896105ca1e54551834d153214e4549807707ce139c274822b085a01240fd8043008e0d6c30f825904b62ab40388227042502be28e837880832a8c54e834d153214e40b18079153a2a8c1a681610ad21ebc72f8a7714ea373c65b861502ca12dc3a68d051a2612fc61681d70b0e1d1c39384c1098634746878d25152e18244118a990a723c547628a93144a3ba4757896114a20c6402082e505ae0b7458587951bc61b245038a911882178c0778205090e1b546aa81db0cd237bc26281091bde131418c8a511d5e373c7628e350b5e1a3405741098cca042437d81f7101a043c11d822d0cce010c39d410f82a2038c19a84350a46110c2e685c30bda0c7c54a40ef952e18243308a51154615a46e78cb70c2a059425b874d1a0a344c25f84c1098630b40eb85870e8e343c6928f151c6a16bc1b28d3b1aaa076c3348def098a03bc37d8d4f0dda06e43a28dd709a208dc62040ef952e29440a88447021e260c480404186322a5c52889611d5e01e454e8aa3069a05842b487af1cbe29dc6e78cb70c2a059425b874d1a0a344c25f8c2d03ae161c3a387270982130c68e8d0f1a4a18244118f1515323b1471a8a93144a3ba40208941035a0c0c1e6806906222a44620807707ce378c2f18205090e1b546aa81db0cd237bc26280ef0bc2186c347868d052a02bc2f9431f84ca0e0a084cdcf1a9e1bb40dc87451bae13441d240af86ca12240dc8dd706960efc6f58e1f0e8a23cc26885eb015d03be6f78a971dd21b2425c87950436229c45284890dee06e407184471bae1afc1df8deb01861d142fd84d1015f0d441ff4041952e294430488230cc2197402080af052a1b2417e83d50d520c7c084898306d603bc08785f2852b2a5c52889610f2a1d7445388a503471bdc22a416180f228940b08a970c12208c4b08a510f46280c17288a7114a1b2437b84470d7e030c2fc85ff0bc220743368a90828f2a8c1a6871b0a1a07f40a34161944a2a5c03c8a9d15262a6438e8a9502c21824411896114a211c4094878b0c7e11041328151088e104404e882315460d3454c853903ee159c0f7820b0706011c0d185890bca067414a822d051d058e55181f70ace1be203ccaa315322a4c51281f70af62a741a685670e3607bc4b783c904861484063877d02c6091403c838909c2280427486c9045610b42bc43c99b9e351c65b861502ca1d346828d1315262a6454e8aa303ee159c2a785870e8e1c9c6a981db0cd21c6c18c8eaf18822a4425b84bf0312130c78a8d1d1d8a2a5c7748c2d0bc6081437f84871a9e06e46eb83bf1be21d1426284d1074908de6828cb7152630b42f18205090e2a5c3048dcf0cc2154434885af07920d94269848b0f4e08bc3aa848d1c5e390472b820709da15cc7708ed10c5a08dc187848f06a2) (ReplayFast.packedGroup 6 0x10d404e86191532029408b820b042a13f41b6877102ae029c28a815102ba22142f74417882e06721e4ca510eba1b9c1bc430194a21d743048a911322155c16183c9014e14543f481d8843b10ac09141178276011c32d811681b72a7406a80d71546141c53b8a75101a2a440638025104625bc11e823b047208cc2f8822d0d922834549821d140e274c18d85af0de2291c52b85bf110a036c1a0421d88762a6c1a183d5079a098c221809d00520874180806587f616ec032815706da13f41058211009e1d1a014ca9b068608ec11c8233045a0a5c14e8667008a011c02680290336085427e80570e9910ee063823b0be208b439e848300b61a6c25d410b92de28943ca4025804a017c4b78239046617c424e8a9d01aa199c21d880d1546141c085443b893a25bc21d8423154510ee1728a91129e289421d888d0da627ec3ca85c31012282c2aa8a990a2a119433689aa821729dc53a8a9105ca0b5c4a78a25111a1b4c2ba85550f2a2a642e1810b0a2a16fc336c15d14ae19b232fc6ff1a39151e02686668a1f017c012811e880b1c1420286308a071c7451389fa8507146414144b783b612da26ac12d0e590f8e1f1803d0a05125e28c833d092d12a625484d50941125e29c850e86030c1401c830087f717142a34301860216d41fd865e83832a540e781c087e70a8c1f943cb8952125c25041d98d1a24a41e541b9847a2a6454e82390e35060e1028d05090e075c0c18469152e1cbc0dc82230c6200140ec479d87de0f32232c88d14b628bc4d540e799962a5461685e30e65037e06e846481b7036c06f40e181c2039c3d4479999be33746988d3304461fcc1eb40df81be0e322bbcdeb0f3615dc6fc42438446090a2eeced109de1772245ca9b1c420b7c24542838a6a0a0a166c53505991e5e29286f8848718c454c80030e0a048a11fc9610c69071654a81c51592071a0a4c7130e12052411f8a9483ab07e40ea416782ce090a024ca25009106de54986c7141a040c0db86ec888b2a8c0bd84448efb001428242eb885209ea0cfca9d05d60b3a08ec1cb023a067a23cc3430ac611e2081c6c7141a040a3b1c18704250f3e1e781bd15251b4e16b86488aef1e6c2bb88cb1bed129e45284a6888b2a8c222835a85172a542e68a31051517162da866483bb0fc40ee43678a720d9a2d2c15f0b490c8e0eb85c4840b0c8c1028a928d871aa415282fc848318044118240836706cc66e81650c2a32dc65a8af519bd06be2da81ae8d4f1e2435345018a021df2345c6c3152502d605a8a92834f069c34541b98372083610686d28eab08343aa444b88962a4a216c07b085906f616c81bc8d2f12c434b45798af22a8a1b2c36515390b2e55182cb08f510de21b8a90881f23642074135801e04d214ac763006d060e0c182948f03007400c81d8803f008c00f81d88b2f02f42cb87ff102211da3adc70907151a660c3820a8bff1a442ff419383262a4a026c04d0d3117162e2875a8d9b04ec2f64647941a0ae2322c0d50c8d024e04c8093144e1b322e3ca9106820494309843886b32a442e3864506b1070602581c088e72a4c416844883c3048c28281e102f110b6512842c83db12c40f64375944a25843564027838a009c0c041bf95da06fa01bc473052900b601b802d06e91df654b834709fa0dac3f98210820b2a8c1a6816281f703ec08288bc88f30d1c23c47718906199432f815700720db23b1c7a5084a0a523adccc9152a2a4c65a84250f2d1d66447888d072d1d5e51886d08eab1b4c3bf413f9caa04fa2e5c1570b96111a238c3fb08e11d360918361806a0d823a3c03f02451c2e20886c70335161606785850249197630082510cb90dc654a815b0e150d8654d803f06e20d82239c4af152a332c669847286df04ec1054361807e00d41b7435f86be0d823a2c26308d91b4e0eb84af19a61e9423445dd9dc2079e1ef81e68baf3abc2ee45919d8a2662247cd1d091d0bb64a786131241079e17685d704aa1b4c0dd41d999ba337c0f38a93084a2a542c881d88e071c0c54e47438732098c45d46e58cce07cc11f45b1911a253c45d44cb8962132a1e7c3cf05d62a721e7caa3079e104c26a8a9d0ac605d425484a0879f2a4454e8aa3152e1b1c41085630dca25bc213842904e60f3c30483c5141a16c2372caa3069a2a5c41084ad0c120f12361c57d057116c631d8a510d8e262436188710dca16c437b470790e61c1a39dca0d12c21b0a394c2d109a50f3e1f7834d079d1c2e35781c48e07152415b46c38d8626d41bc427584ea0ff2360c8710c69120618582630799112e54b86c10896039c24046fb8c120f1215cc515131e1d7415c45d98bb20482376c0e9131d1b9641387708d9f10d405e818c886f10e45a2843683b30764091448b9bae0efc6f88543098a390426884dd09150f3e2a483dd079d14c613386ce88e7060c0e4c5d10f4902d62d98483016a11ca0a7ce2b1d5e053c71e813f1cb219e410381c8831b26bc4d8818c87fb14c41fe46d987f210f236aca990a6e04e410545f7953214dc2fb447588ea1dfa0dec4b10379060e20387a50306149a369c56915451a9e52886bf0c12208c3cf469f9a76076a34bc6c912c21e52345c7a1023d1a2640b881b13f5193e0eb864e8cdb16bc22142f39c0a13420dac2f31bed05ae0da816a8c9f101c3d246478472)) (q (ReplayFast.packedGroup 6 0x149432b8347141a0fdc3ca8815114a229c54b810b0d8e030c4c78997051106565498cb70b1a11a40ed866904362a6c70f834b1a0a186a037ca9d02822a8c11c834d0a4a195c1a3896f03720b340378a0d131e1b1c54b406f953a031c61681d7095e059462085e302960a5468a80e71a22100400584bf045a08ec11e81b900020504551834d01ae035419b8e350a0e3b1472f8dcf0986332c54a8ee91e2a0c647578a93196e163423481db0cd201bc35583d51a0a378c1e6861b144a37bc172850f1bae131434b8045077e37ac0ca84d1036a0ffa037c23d037200040a08a9d018e2a8c1a680d701aa0cdc29285071d8a397c6e78c2d03ae12bc0b28c410bc6052c14a8d1501ce34442008ccb196e2a54549858d08d2076c334800b097e130c7748f1506323abc54d8e1f00de378c012834a872b00e41e682e505ae179a065cc2d03ae31042f184af02960a540b28d151a5217d41a38dcf1082154c513871d1cbe3ba4281829f14060b9465b80690dea0c1437f80391c3e076c3348395136a26cc28a897506820bbc0658376872b21042a98ec506323abc4d383010dae07d411243618706269a180c8410aa631044d382010ea21d2c6648cdf06010d765498cb70b1a0092182c3d5079a289417287a28607387c54d8e5f1dd20c647578dcf044a3924725835d126e17cc1cf416199962a547748ec51e2a0c6471a8eaf07de0fc41f38de307ee373c5498cb70cd21634012821b02c2122a10dcdef098a2a54549858d196e332c7628f1515463abc16f85171a0a186c6eb83bf1bd613442eb83ff04b60cc42468a991a3a086c1f642f18e0e1dd439d8341024a110c3068a9901860e0c178406f9c3e2a6c0638c2d03ae12bc0b28c410bc6052c14a8d1501ce34442008ccb196e2a54549858d08d2076c3348141001612fc2618e5f1d8a06e418c80011c6a3abc11e85f105ae1bd401c83030d1e1a54182809d0db20c04112858b07620f04282803b00dd0c1600082330f060132181ca9b018e17c42198a968603178c6168d050c350b3600082330be226d44d98341088602741ca805d0cce013214fca0d053d08d63678a90843b10d421c809d0d310856343854684032a6405e843d0a2a0e0c292862483b30b3455141a783de2a620cdcd0508d212da0c9ca910a2a06342704155954607bc58b82ca828704b40e581c4828308f411c8a9d028100760028023003a2a6c19c83d5053a0dcc1fa8a9702ae0d1c41180e3088e0d0420885c503250506551826f1531045e14b81a68217209c54b86f70d8e17f422340ff84de2a8a079c0250449036e01d81cf032d015602a80570335000654c8001047a08e454e826f154502b605688c481571b7c1b540a5954614dc165400180022a5a045c94f0ae901ae30281d880cf124c17e404995221d744c88557058620d42de85eb088500b654886931292110a000c001102a00b44b7880f00921bdc45289fb144901260168001101e20544b78a25114e27ea016caa30852109c3338a9c80531b1c3a440259a0a186a001c20b042600bc2824001953a035c06a8001066e2a8a000c23d0372000c5518a9d045a08e411d80251522035406b8507005a012454d834300020f541e686c9141a0e440144065818e08ec2f8822d0b8a0fec0ca805b0d3500a654d83d50686031c411823b047208cc2f8822d00520c140158064800306e40018aa3153a08b42f88239047608f40128a910b56035406b8507005a012454d834307aa0f34131800100d62024033815480d7000c4b7839e80cf18642214001847a2a744b7823b047208cc2f8822d0002199c1cf8047008a2a7454d834307aa0f341318a9510121c4c22184351526067404e83f9039a19640268a99030201ac27e85330cd60d8411a8505053a0c0a024ca91037200240638025104625bc2f8840f0866120c4a189410092019c161883501160c04438815480cf2944207837913221afc438853102aa028c4fe40498d92283421d8a92805b00244b7868d0d1e1a44349802d0a2a29441e48a0b140e17cc1008a5702861fb40248340805b1a4c348882312de002401685f314ae02940248340805b0024347868d0a2a16ac54a896f00ce29344c7802d0dcd019e347868d0a2a2a6c2d58a95153a25bc055868f0d1a145454d8a9d12de22140168347148e2a8c2d78343143a019c32b40ab86821b144c78aa3068e291c1a185af0cae2874292888d1355029652386c50fda0e32004ca5b1086288c00440678a4a26aa016c51515362a744b78aa30e1e263c0818343054a104454983d5033a0f3418181cb00ce00b41f884ce80072a7454880d501ae25bc0dc823b047208b453a8a771546141c06d810b13c6000c18d83c915360d0c05288851356149452b86830b5e1c3c4c7810301fe104454984170281029618d83410d8a263c3418525111a26aa001c0db02162a7453b8a75101a2a44063882312de06e42f88003081e10cc241894101460c0407986a70241000e06d810b13c62a7406a80d71546141c406881915220094411896f047a08ec11c82330be22a6c1a183d5079a045c131805b0aaa110c21a8667013a186454c83f9014a04ac023804d0242085429284fd11160d8414e89ab0a2a000c220821d0155045e54e8a9b0686035406b85071522031c012882312de08f411c82330be20f3413185550886) (q (ReplayFast.packedGroup 6 0x12e11d8233039e012c51281c7008e066c00e805b00be0c9445986968337199c54e416d82da1c4c0348a9c82db1c4c54940db89be0ff2015ca99012200ac1084069999606cc005816d1a2a12fc3938cb7047608cc54c81430b1a34740638c2d00d22a4462085e30dfe076c01282170d0a08f40008aa301aa035c19b8ee91e2a06e40cb83191d8a3abc00e8e35047608b472f86ab1b9e387c11288b711661d7c34b80da80c30ac4030839a81b7036c5494197832e066a0b8c01700222a8c2108170833708e411e8aa30336108c2bc8a9c8337199c54e4197832e10845514197953a08f411c8578828b094c2ad84b90289065626284c70e4237ba0c9c617152105860eb83ea8283087c3bf413d99a61e92078c56304dd03ae0fb857a81cf157c13a40c9873a0e5c131853e80ab032406882be809f25bc0f7404d92c612ca01fcaa30ac6142c13740378d8a03ac3f687e70be6263a017caa303ee0292015c02f007e0e6200ec01d006e17c454888410b9a02f200ec23d047200ac01b8aa30466007454c8539009a0274156402b953a03fc54c401d806e17c438e801d047a08e4119813d00c2017c02d8a27153a00ac40a880115462a6429c835b068e2a4442088830b9a039c02a402b81e200dc513800115462a6429c8239047a0d6c1a3896f0be22a4442085530e3a007444781b9047608cc1168a030d92013c15685cd013a13941088397077a00fc01586b8827b199c54e40f19546050421384290cce2a72027c13d009e04943838a990a2a2a6c16a8a97068e0acc31180f101ee1a04092887b00f609f409081b106b1050611e8239153a03fc54c407b80f62a5c41186f70bfa1b1422340559522210418f82a68077023402a4037954600dc01d8a9d0c8a14e454c40e7952e2a4421a83450a7e1a3c362820f0dbe0e3201dcaa3069a2a7201bcaa3006e0d3454e4037952200ec11e8239153a00dc1a382d5153100de51281b9003a17c401b8961141a0a7c3ca880d14ea29dc44188af068a08d416d4037999606cc00580c7185a075c01b8d15097e178c54a8c410e6634442008a930b1a32dc23481db042e039c710803b00020b7c0dc8ee902823b1478a83191c6a3abc11e8dcf0cd2341430d8e5f044903ce551853906be0b52073c03b02c228940dc896102822a8c54a801d111e000471a823d047608e411985f1045a2a7406a80c71522310461680e71b9e0f54079834705aa2a62079ce5f0d56378c07983f107ce06540c9854a832b332c0d98c41014200dc68a8d110802002c25f84c31522178c774831908d2076c3348a9904360b52079ca25079a0b942878795008a28340ce8a930a120e6c54c403b953a2a6c11e800115462a6429c81b90a82373c66581b30016310405080371a2a12fc5488e1f144a0504762823b047208cc2f8822d018e30b40738d110802130c0c9846903b619a472f8a951526163465b8a910bc6310451289611dd23c5418c8ccb1c6a3abc01d8809101a210c41a8a031416281c0128790807700ec046805480772a54549858d196e2a442f18c4112c23ba478a8319199638d4757803b1522178c620809503ea03ca01dc51500760094112403b9526162c1d883c10a0a00ec0ce819708221e4a0c9ca9112c2209c5068713053e1e5440a880d05e1058611e81ef15310506551823d0472045421184210cce2a7208ac5791539042e00082330429015604785a8809f01540278510803b2a4400e8a9c81972a6429c820b062101be10e854a803b289400e40658be60f2200ecaa3003a14e454c401d80de05044b780d51546035c28389ab136a26cc1a086d1027617c4119823901962a5419b823b043a0fe40e38181003a0274105401d8be208e406389b513660d0410e896f046608b422185110416202440287fb101a00bc14f87a306fe2a4c17280650a0a00742418605014e1452065ca270c4a1b4454c89b5136614e41a08383057d01be551814112de000471a81b9047a08e411985f10a4a2a7406b80d5018e141c19b806f144e210454c80cb07de0af41c185cd134e14ec45e40cb944e21042a98a99185a075c62085e3095e052c14a81651a2a1c9c68e8e5f001612fc7748ec515460d342928657068e3c5418c8eaf1b9e130c08583951b9e30b40eb8c410bc612bc0a5829502ca345451388410aa61c9c68e852502c2045468e80ca82c3032c4008a750a3e064c4d382010ea20c8c37f8209072a05844008a751082154c513851f0326269c2e6820082c3140c17286f50072289c38e8a03141621040b085ff0d220bbc15f819306c1058628182e50dea00e438e8305144e280c505829f196e2104762834706060c040c982c312ea0bbc49a837682172a6c71082df152e208c08585530b9a0802085c9a71366145431882ef0a46066c1b586c700d101be72f8a9d018e30b40eb84af02ca002c62085e302960a5468a84bf01ae2a8c0a080d5066e141c762823900020d3429286571e2a25bc71a81b9047a2a5466580e71a2210040378809101a210c41a865f03b6085c0b08dcf0cd20c141818a25053e0d72037ca9d018e30b40eb84af02ca31042f1814b052a34540738d110802332c54a8e5f001612fc06b8aa30282035419b8ee90a0e3b1411c8001069a149432b8f1503720c644b78e351d5e08f403783ef07e20f9c6f18dcf098606545128aa3069a) (ReplayFast.packedGroup 6 0x250c04f81af058616e41e380d3144a00fc1a6871b086212d40fe873c807f00fc51282c312c221c44448049135a04342f9403f82420aec47180490be6043423f803e844309841104303860613a454d4303953a0b842ea828f0865079e27681e6860334746928a990d3e076c0df82f99a0a107a053c0a70cc90bc6054845485472a6c151851906d90bbe233846b00e50bb654a815b0a120bd216dc2e5144a27ea111c77b0e0a088c37741e78c5e079a169cd25017501a672084d71cae194c33c8068859b2a8c29a86e0847b375c11e421b8826086a12bca9d0ac6067a0ebca9904ae075c19042b38e1a06fc11742839bb20fa213dca910c760d120b6c4b102d909d617083e284230bcc108826c80bf03e402f8cb6845708ac54e42218b0e09d4108c7211bd5075e048852d044208420a3c5b30521045e5518539020903e60eb87a50a4e1af40b0407380e62a5205dcd050472347420f40b988f625bc1c540818bca04a416e854905c609ec1708ee905ae378c0fe82e507ba28940a38eaf12c20b3454a8cc90eb62a4c65b861501020b8c13d83dd05c20b941668a9505ae2584294856f05ba152423682630e3a28940fe85390d062a442e68841017603e2040cd470ace2a44620854d048a0acc2e682830b3a061c71a8d1d05120c540c48dcf0ce202042cd8a9b1c3e397c236825b0dfa098c168801f0172045c72081f509ba395c32986791e2a0e92166c56705ca07f417082dd05c6152451282b90e6e2a4a164c34706b50ae60a4818c828f0b8c16e8567028d0ace172861d15210ac6292853713550a9e22580cf053f049428a8776852b2a4462085e308050a4e3d285d1014108ae1f782d704550a3620f85d104490a2e28283a9075e1aba0c0c29d03020b4a030c1fb00c10a2611b8726829f1dec0a7401f9b9e161c13a85e91bd6007c3828dd70e4611d2050c0a10f4a149c35e859c8507078c669852700be32dc2ce427d952632d4212864e80bb12f402e4189846a08dc25f87270311052e0f1814a84eb381c2a1426f9c0e1512136ce0709a10656342819484c31a146f8425b8cd2065211ec6691be1076e69e81da847334f43bf41b38366344a005c1b3001505960b28d12846f059468a423582ca002a102c205085d08961028486843f081468841d783ae101a106c1d7095d02860508406822f2a545138236802b005408b4025841a009205dc0bb0b2d08760b8861f1545071600a81c4826f190409b421b85b212a210ac20d0c35082637d8a96811314e4551400d801a2a7203dc08900f503c60788aa281cf137c0734201867a0a0a0f4c34d1539079617c8a90808b0114551414587c20512004ca77001101fe03f842c81e7023c079405d897e01720c4c59b0311017602e818883c7028425741e1883a16920dfc2230f021b6c202410783d2078c0f2810680c72a5438b81be8067018c01941c58a0e0a4a0dfca9510820a2a0dcc0390b9d06d631d8a90836325bc07f41a9854a062a026ca51009906763b58aa2815b02b445d419b876a1e6a009caa3069a195a006c013001a09840d4403f859226b2007c017001e004c5518337007d065e3cd825b0e42123208cc119014e10e20c6c961071506061dd83b90d5d05b617085630941050e13186f4826f07cc09b811e823316dc331410b8a4a0b2a079c09b0dbd036e5498a0d02f102d61ea8a9c80e706fc0c040698c5a1772030ca990a6e0cea02fca951992109409e405d8e4e166a02dc92905d9012e33a8a94808f00e42b8404586b62c8c146402b805608f411c8a9d01fe2a62015c01d04c608f45518a9d069a0b5c1e68a9112de08e454c853906b60d1c0158a0d008d00ae54885e3008a2a740638c2d188234740cb81b915220074131896f047a2a8c000834d01ae035419b8239153214e46e78a95144e1c742f8823300560b5c1e68ee91e2a0c647628eaf1c6a012c400811914ea32dc5498cc90366075c257814b052a34541918d1108021bfc0ed8669001612fc10b8a951082397c54e86ab0616387c2ae802508fa0892025ca270e3a22cc4fd4047837208f42f88a9d0d56031c01c8a9b0d3a209c02d4045954625bc0dc801d04c608e411e85f1153214e45488a9d018e0d341ad834705ae0f340228827141a1aac185805b15350116549823d04722a8c54c8539153a0d341ad801d04c60b5c1e680730466036c11d822d07a60114000823d0d562a6c00e826315462a741a681970372035406b83370096289c16b83cd07a62a4c11c8a990a720d6c0398347021602741198a911082036c4b7823b045a17c4030806d0d5e0674208826d008e200408c8a75061622e445a843f031a183c1a040479166140a022c667008e0114288819d00e21aba02dc7750571015e26a8a9880972a8c000801d04c62a6402b804b152605b4548853912de06e411c823d0be22a74063834d06b62834413834700b62a4c07980391536147c05a82b880b70b5c1e6405780962a4c0b68aa300022a6429c801d04c608ec11c823300ba0aac54e834d0cce00ac50680470a22071402b81e10d8e2a5a025caa300960d3454e404b954625bc00e804b084e22dc4598a9d0f2a2834034404b80022a8c54c8539003a098c1198239005608ec0a1804b024608f41ad836700da0ea411e82331546036c00e826304762a7433382d7008e0f340e280730d5d))))) (q (q (q (ReplayFast.packedGroup 6 0x3b142c68f151dd2076c0128064800b2a6455181f70a722a440ab80050ad2203454e81710086199c0a7400595322a4c548806f15362a8c0ab8961104604e40ad8a2503ee099429c80b5153a159c0b880670592010c22e86670dc6024403b8027025e0012037caa302ae18ec4b0813902b607dc1328539153a04142b3817100ce010c22e866703ba0a04125826307ce094c187806f0d1a1a3c34985150792281c50586d5013a14fc1568843058a0dc20abc34d1539053e13281f7153a0d3431d80670502098c29f86d4824725841fb4069832a070c168806880cb378c6eb8deb1c6a096c37e81c305a239047578e3509b6194c03283fe81c734746f18e3501a6107c6eb85771bd609bc72084a481231c7451687a281133abc3298dd71bd638d40cd826f1c82053c032ceaf0032023c35283c103cd00ce346868f0d261a4428a8064800b2a6c31d8a930d2e0a1c0e4809d0122048c1b98005053a055c07183410112027c21b82fb04c600ca03dc56700f507263ac8742838f164c150419b9bb237ac0cd40f386ce0eac14540239a6603cc698402180460084377408f811a023c1a8401b8132026c1a840198032006c37741c39b9e06ba0daceaf1c6a0b7c1d6419d95261b1c528857d03f20a9a0c2c1c901f105462668150830713640394151883a05420b6c1591a4904d64b782ca819f2a4c41086c7019e04d20a8c15f02d904d65498713141a1b1c08186ec81d3263c36f86f301d1019e3d78a9d069a000c03381f90f121e2c25681d912de2894061807680cf208c01f80030a6a019c30483f9153204e40fb826504161224548809d14a208243cf8a930d8a056c2e681e505ea1df41a04067953a019c0a88a9880cf04d454d833d000614d44b08a9d07f20f545488a250b9a2cc400e83a705021b8c16e82e307ce0fc40bd8445033a145c289806702b61abc0e14135953a2a6c001803f10460fe4206851904020b340da881d0a361d3c1188a9305da0fca021c043026905460018a9b068607544b786b50f161e2451280c300ed01ee20681fc80f30c2405d404d832e38a2016c1f90e49000e5518a9d104601343c5803f0c7e159c0018a9b0c12387c72f8dcf1d8a0fe454c8d1d04ca07dc1a680a90a7206c45488c411bc6178c2078b310b9a170c0f18a25199608d46698293046e0a2425f84c300f21a0c78a815301fe3abc18c807b05f21b1c016407b952632dc2c6852102b610ac2ce8c2d0306038c23b85e903b617e40ca852305e618842f68ee9027612543584079904601343c5803f0c7e2a742b38a91166228942e185cd00062a6c54c81f70362099430483f9103a146c0bb8a93085629440a8807b088e148c09284110bda0014439871109ee04ec091807909cd013654e85670099034e68e80d281530b5c01582ce809b1ebc54c80031c3e2a6c54e8dcf07f207dc054834d0a722a442e48b310b9a170c78a871b01fe0d6c1a383191d5e31040f182351996334c1498237097e0a242618a2515222a640d8834d1cbe3b1400e826505021a9c1f78121009a378c438815b0a42106c31a842b185a17a465b80cb09921bf416886211dd2125418180730d1a1b320acc21f0ba21c8a054c0a900062a6c548807f0d4e0122054c03f00062a6c45688b91522155401d85c90092113419a404d95262834363804d0151032e62080a11522178c38081e30512076c2c68a93196a087c1804003800618fc2fe878b02522a7401f882315460ce454c826507f207dc2b38539152228942e68b310b8600742ef83a70dc60b7417185e50266032c15c82c908aa2a4c0028158805b148c1c94003800618ec548400395462a742b38a9903ee2a741a183d51b9e2a442f18b31030a2a7454885c316622a6429c834312c2289401f888d000607e43c48153018600242aa851513561bc448a8a57123e0b4c01681e50e721a4436285f3057506160c2851905aa2a620c2ceaf030a0c6462081e3046a2a442e68ccb19a60a4c11b84bf0e4e130c71a8b310d56378c54c85390686289472f8ec504ca007412f83a705020ae477482dd05c60fc45498cb70e6e16340a2815b0b3a30b412581db004a093412d86fd1bae08446f58f15038e0d6a033c2c910462a4c3898635089202e415285b505c2019a0e3c3ff0a2619420c2c01d06f501de407881513f5000e54c8305111a289454e834307aa00fc41183f904ca07dc33f800104be0a041bd80ad118a258415c879515261b240a2815b05b60c5409d875100e6071c03b818506220cb42aa82fb0a2a0a741588002862b258451285890a721bc416489770b090c4626786af0a560d6a182ca9d07de0d9217cc9610c8d0b4e29e82d30ded0b6e132800104950b4e2e48a90857714944cb82c9131d08864b586f683b71c8c0ed411b82361dba0dfcd25037d00fe402803e82b32a6408f81590266000c0e341fd8686146427f41db9a3a349417c81da837f1bac0df80ba835f375c110410d810209fa069c72305a502a6549852f0bb1029e05480a6813f2a4c2e98089807a1712024c4a70a6100fe01f8a9d0ace2a8a01fc03f152219bc33d8aa312c22a6c02487af003a0c0a024c80d003a0e9c40482da807f2a8c4118a91168a19bc54e85c31532294404489610ea619dc33d883510861824104814d02a2111c2f08a93007e2a4c54e8521153100fe33084831282) (ReplayFast.packedGroup 6 0x351c6168d05091d066e71a82df0b0505be6168a911882178c112414199962a5454885e302dd019e61680668037083407c8237009210042cd81af0b0e006c3aa406780ce13ca05dcd1d185a03e462087010092050201ec03d0e46351c05d8755196a16340cd419d84ca1caa03cc70d0f3208ba033c079084a1e6465b80668133023404c814e821728c4446873f0dae25bc08587568337341418441419a4a05020c5c63d0c7615fa052c5070149061616f857282e71a0c44282b0819b048406180cc82df30b4620815f0519014654c813904ca14dc244403182b60b5c02880d7006105ae1ea878682cb184c15f4007985a2a44620800682bf30b414a401b8042006c098415990822a42011cde30b361bf40e185870dd6008c2f44151833638a20a7ca91024a171c309863d0b320aa2088ce351bc6126c088816a826f0ad409b4035953a0ce42b58034800f178c00340c19d76030205bc0b70cc9052e5068709140504f66e78006825f2a5439a8a90824f02fc18c412381aa035c28e411f953a0b841d3405f841a017a013c0271545047631a8871036d03ce0e781cb03a2073407940d18e2a3ba40684081823a19e2013c02701022a6208ec7850ae5019e03386ea8227156c28b835a8223162c37440fb81f603e2084c32f089d041677483de8103099454e8567018e0204173810502e609fa040c56704ca0204082c16f03fe18ca07dc5d10279028605085d1007903460438ee103760f7c042408f811e06ea05aceb90169033e6e7825a818b08a427740c184523b4a05fc62d09dd02d63168ed2815f390c72c40a99c82136a051ce411cb1027e11a84be81233c4c27a408f9e260952043cf1509e9021678a825480e301c454e407d8c4e0722021c5670151005e0218aa2802b005c00a402b8aca00aa03ac353038901860308a9880cf0814024c0f9043d00f60a587a4804f2a8c54e80270a422a62016c2d109ad009e0138a930e261acc50686c7104200145518a9d007a25bc1fb856f144a019c0c680a3114a1bdc0248a5100ea03040628a910832253c016868a80eb009c5498713144a063454e803d12de0fdc2b782e507ba0a82024c2e515462a6c1a1871e807b2a4c0138a0d10421c4c54e812312c228942b7818d007a2a8c06386e2807b2a6c54c819d01fd009e54e80270ac62a8a013caa3004e2a7421384290a921752013ca91153a00141ee82e1004e29441e7894f00fa057c0d4803d096201d417f800300fe289444680490b6222f435f844d13be0cac35b8251023901f603e8a99153a07e407f407d804e2a4c50686c7104229444b08713011d00b654886070c261ea40688436804f2a7417083dd15222a640028a9b005a062c01e8075037a09d4152829703da000c5518961144a22344a7834308f2106c1ec88bd0e060304062832b03f6009a016caa3153a2a6c1a184ad15362a7454c847915261b1c0578a9b06860f7401685cb054501d60a88aa280e30f541a183a70e8a1b4a022c8bd01f61dca01aca9d04be0b8404f4005812200145518b230852109c01a80bf0ba900d64118aa3153214e40fb8265000a05d40488b230826109c214896f0f5e2a74015834d0cce004c54882c9049601d40228a9b0c120b841508485051e28941858561086601a401a800501222a8c5918067024e277c45d88831112068a01ac11f012e00d41074045800a02445918429084e2a7433384e8806b2a8c29c804500fa00d403883a1010e0212048c091153902be4b080ce81230244551834d03de2a6204fc3d5003b050c00e402b8056067a048c0050ad62a72047c57d054d002e00584bf1a0a06ca044c20d19a606142018159037d01be5488a9d090202f2034ca510eba1454057406590e60dda013c11f066e044c0884005804e0012019ca9d07b615641e6402795462a742b380a8800b2a8c54c853903ee2894002871302ae048c53b8a750ad2203440d8683153a1c6c05c81b105ca276408186c70e3e263c4da831b00ce09ec0a1803907aa10cc54d4005800a3b1465b8615046a2a4c2c68a99154607dc29c8de31e2a3ba471a83191b9e2a440ab85e3004e2a6c71082df0066159c54e40338df23abc6828165153a397c25f84f9188230b40508701043e1c9c18484c303b6096c37e806905a206d42c3801900420424237841f1a39009e5488aa31532178c41181571b9e0c640028ec5196e185411a8a930b1a07dc13285391bc63c547748e35153a294430481050ace13e472f8eaf185a310438080f9043e08dc20084bf0986009c53b8b59102a2034032860914a218ec001882312c22a4c0ad8a2504ca01bc304813b0706084c21f80330fea11da037c5890ec201bc0708697068209ec17284330072050a037ca930b121d840e980e100dd019666581db04b61bf468285e108ee08546eb8deb04220ffc00d808f0bd204b40294027996e185411a8a9315462a4454e8567153207dc27c8c2d01f208dc25f8dcf0bc6310410f840109861c0429c81051d5e397c353831912c20014762858d1bc63c547748e3500ca332c01381db1c3e096c37e82df1a0a08546eb8deb04220ffc26980190042022408483ed1a3901be1a0809e80cb1c742d5878b04d5009e65b8615046a2a4c5518a91153a159c54c81f709f230b407c8237097e373c2f18c41043e100426187010a72041472f8319000a)) (q (ReplayFast.packedGroup 6 0x1804126865d01e60c2c2b085b500d21454364819900ae18a40eb82a508e1019e72f832706323abc6208e351d8a178c54d8e1f1a8e332403380db013602540fa8dcf0109019e37a8e5f064e30b410680f9046e178c024809f1a8e166c10b8eaf1c6a3b1454d86091c3e1aa42d681011b9e096c0338c2d041a03e411b85e30092027c2cd821704b60c5c3aa81af0152194c0578785050608bc68e406780ce025410081f5073a0aac0988755047a0812042cc2d041a03e411b85e31882012404f859b042e096c394865309da021c0dd808503da1c5433c8583035e02ea04dcc2d041a03e411b8c410092027c2cd82171d5e3b1454d8e1f1b9e096c087809b03ea02ec084410f985a083407c82370092027c2cd82171536373c12d83191d5e387c26081250eaa106c0d788df0152392c0f84109847a081206dccc9185a083407c82370bc6012404f859b042e387c18b87551b9e06540d780a90ca602bc3c28283045e3472033ca27024a01a428a86d70d92269c19283b70c21006e616820d196e03e411b809f0bc631040248d470b36033c6f181171d5e1c045498e351d8a387c6e786fd003616346828067035e02a472f8108803732dc616820d01f208dc2f18c410092166c6f18dcf0dfa027c06783191d5e2a4c7628e1f1992006c05480db040e13b404381bb010a07b438a8e5f0cf1042618c865309da021c0dd808503da1c5433c80e281b732dc616820d01f208dc024859b1bc61bf45498e1f003606fc54d40bd83ee18dc31c863d153a0d34140826307de041a041c1ad028501b61218110803307dc54d853700322a7403686370c7218f41868a51017a20b404180db11b6235c0ef8163050206dc230861300d61fcc3b182bc81b72a6c0fb801900da294405e80830c7218dc1868a9d022e040c06d40c988e6192c0d040838c7a18e431b8a9d01060b5c10e40bd83ee01b431e86390c6e006454e8a9301060b5c10e4083929e041a036ca9b153a01b4416816d019101b600c8a93153a07dc0b885790846199c0f5824504ca008416b821c8043289c0418580803314dc0fb85e3144e387c54d8d47185a083471a806d0c6e18e431e8a9d1cbe0d3462082810142098c1f883e707de08dc6f1809f020e2a4c65a84250e1220b40248dcf0b3603b406786bb1a3a009418e8579022e07340e1858f08a21184757873b06f602a476c81f507b6194c2c18679017e021c0dd808503da02d42ed8e3d0f0a01341988021003208bc10c8265199101b654d806d105a05b40648a9c80db01b405e8a9c81db03b409041078b9a289c0f5824504ca043a064c70903ee05c429b8a27069a06c42bc811700260734211873b068e0b94333870705f20adc1a0833e817b07dc16b821c80db2a742e68a9303ee05c429b8d47069a06c42bc811700261174228842308be199c0f582450192099412e826900da3324616820d196e03e411b809f0bc63104024859b019e3abc2e68de3152638d470f8a9b1cbe0a0413183e70aa602f403486c91b9e1bf400d80a90ca604a476c8cb7152638d470f8a9b185a0f6c350865103961d542c787851c7a028c33c80bf010e06ec04281ed016a176c0838109078104a6150837b0bca1de409485a681db030c3bc4055952e180c02a836a81b72a4c3848a9b152220b436381db08e6068406d86130d1a01ac4a189410c9603b43b4847f03ba0afa012c2030142034c0128d47000a3322102c7290036194c2c186790e2a13c404381bb010a07b435241eb830e21041224099953207dc13286d480c3025404c401181ae035428380110722018433341dd92a22aba0edca93141a1c242ca416d905a1dd2093c785040a061409341359b9e065a017c38507220a0200bc02f1536294413281f70a6e11ec37c801712de10840b6402f84ca07dc29b802f00f604d41a1842308420b240b6c66701d30f9412286cb152611cc50686c7020616cc0744105814205b207ec1eb020a076c0dd81dd1dba0c6207bc0fd070e262c07b84aa83fb07f454d420983b607740dd420585be00b2093c653024d034627680d084031e3454d41f18ca607c2093c4ed024d07fe32980ae83fb21cc49c840a83f7065c0cd867883e313b42c18127810e19e40dd871503da0212057ce3d015e19e438a8127010e06ec04281ed0a9d03ee10680fb00bd0416771810483db3b8408241eb9d763b320f3ceb90945078e6ec826083bb3ba416340879dd2021a048cee90121076e77483d081530b4405441d584da134a0e9c26d09ad0126024840083a31c8c2004197832e09ba0dac1971c55033618680cc814b0294551419d8aca06d20b5c19d1531048e0b58a9c82272b7c091404382262a8a00ac04315390046008801480eb004403a40cf842e033a02ec59b00ba033a0e7ca930d3a20b40db41cd83b202e20dac41d0369019e6828c2d196e03e46878a9300ce2a5a0d0ca931536283452881a08397337466f81eb03e104f66f1822f044604f20e4c2dd05c61b92014c82d0051068654d860903420d5413c4191831e064417e400d953a035400641c58d86118a0dfc58301463924725858b1c7a24fc374855d1c521d5412c40a18142017a0dac2d9099500a63b385b3005100f654a8ccb007902ae30486c702061dd405541b383f20f120d4ca9d03471aac56f822a833f2a4c54a858d19962a442f18c41196e) (q (ReplayFast.packedGroup 6 0xf60038a9d07aa0ce40168a9903ee14e427d8eaf1a8e30b4106805f0512166c0d18de3152a2a4c65b8a910bc602ec2fc8c411992002c06782df1c6a397c68e8d0502de01e43c7813503aa066c3298679002d00b654e82e30cf9007e4b080688037194c03a4007953a2a8c2b38a9903ee06c454d8a51153a2a6408b8a9b007a001c54e8aa30ace2a4441686090e76040c1a08019953a0b5c1a682cf0372006a003ca91153a2a6408b8de3007a2a6c6e78d47185a006466580fb041a0a242cd86fd1a3a2a642f18041196a05840038e1f0e76007c036808d00d62a644b0803d1536294408186df0d8e28344c78aa303ee006454a82651a3a010465a8a9d0ace001c72f8ccb0c12351c6168c410112014c7578a9b0812387c616820d01f608dc04f82890b36033c01686531362347452d8915121a164422c80491282250c33c8313009a15ca029c05302d61d0203ac679009101b65288961105a047417c863702d90136117808680832a4454e8aa30ace00f44b086c7141a2a6c5288a990a7207dc4168019152a099430480eb048a18f40b68041035a00cc081863500ae0a9416e8190808305b4416855102a601a201eca9b000e102470f8019199630b465b816101f6083411b8a95152616340e8809f1a8e166c10b80411522178c620803d032a0c9c0cf81e30b0e00b454c8aa303ee2a742b382d7064e2a6c2048e5f1c3e045c10e8eaf1d8a194c6e7804905060202020cc2d041a006466580fb046e027c65b8161152a2a4c2c681d11a8e166c067815b1536001c2048e5f153a387c54c80d304ca070c0168aa30ace0a6c0cf80d501ae021c2b98679049e005a017ceaf063200ba00bc1f70ace045c04980fe800f2a744b080070ace2a8a003caa31c6a387c6a38c2d0032332c07d820d03120a242cd8a951882001c68e8a991522178c04481951b9e06bc054853903ee2a741a6804102a62a6c5288a9903ee006454a82651cbe2a7475786350ca623ac72585830cf2012476280170bed010654c853903ee2a740a98007152220b454d8609052216cc5288e351c3e351c6168019199603ec10681890512166c54a8c411a3a2a642f18089032a373c0d780a903ee099472f8eaf0e76040c329834103ea173c2c1867900923b1407485f6800f2a8c6a38c2d0032332c07d820d03120a242cd8a951526163465b816101a6065454e8a991a0a056c1328e351cbe387c1a681f70536067c06a80d703c6001c0d68dcf003606bc07180a90cf2093c0208357022e024a020ce351c3e351c6168019199603ec10681890512166c54a8a930b1a32dc0b080d3032a373c0d780a9153a067c0f18a991a0a0d3400d80e31cbe19e41278a910bc6310468e813d0932021c71e813f02b6099414d80d701aa387c71a8d47153200646658a951526163454e8d05185a32dc68e813d0932397c18c80c500da03040f680fd04123b1476e81370121001e54e8a9900322a54549815b04ca0a6c06b80d5033e07dc6a38c2d199603ec10681890512166c2c68cb702c2034c0ca8e351cbe387c0038357022e141c7578ec51b9e06bc14180a9009a07fa003c019152a2a4c54c80eb0c022a6c304815b04ca0a6c31e8561152215442f18a9d033e31046a38c2d199603ec10681890512166c2c68cb702c2034c0ca8d051a3a38d472f8e1f14a216b408080391b9e010431886c5035e001c1418057015212640da82dd00ea38f476280a3027e19e43d8824f09e203f424d811103820f02049c0490a0e3b12048ceaf03cd01b654d8a51185a126c7248e4b076207f449f806c80330064548408f9546141c08a40879bc6054200cc0191545015e13280d70cce07cc099805306d5011644180448073040432a402f817e02d404881ed011d006600c8a98803700e454e40198032159c54e40199536015c00c80930e75006654d80571a8e30b4106801b105a021c05e827d0c7218dc186863d0e12006476281f7144e025446d826705021b7435d8d1d05121bc418e859b01262a6c6e78c2d041a08dc04f82af04b6397c2048e1f1d5e2944506829f1366184c03586310dbe34142b686eb035e00b432980490cf2160c017853907660af204ac01b00ae20b404380bd0e120322049c1171539021e00c801b002502161d18b2f0349015e54980bd0036006400940499d5e0c64068401395362a740fb8a270a7206c400983470e7e015c3518049068225044a1888d0b9a253c0c98439030e212c41c82c302b9015e4888917122a0afc049834080932a6c30486a3065218ac1a08905121e046200dca9d1536006c6e78d47185a083402b827d046e027c1578cb5105a1c242128e3500323b142f18e1f069a021431b86390c7a0a0472f826307de310407680490d76166c012831d022e096c0d78eaf0e7602a418c81f503e102160fb81b1069a14e454d816300cf05b44168709144e1cec528875b141a1b1c08182f905ca05e41bc83410d3a0cfc3b2894112860f3416182631096064a02bca9d03ee0d3405e8a9b003614e40b181b102da20b43848a270c121cec528875b020618d417c82e506820a9419f848307f60644398817f05d2091a01cc2d70f3900ce25a81f70af6056c077818f0c16072414c401b953a07dc00c8539152602f41a6801b07de0b5c0098347022e06c465b8a9b0c121bd4019803900ce09942bd815b01ce) (ReplayFast.packedGroup 6 0x79417b82f0803f289454880070022007c00a807e803f005c54a800700222a74011801d002a2a6c548840f0b62007c01f80cd0e7229442f04025814e22f405980b680472a440038011153a2a6c207863b05ca18242b380010186113400f88db16ce1db4219834100432a6c5288064803f113431d8a9903ee2a6c30485670002208c0ab876d00720d1c29c835a803b088403b401b81c2105200bc00700222a742b38001069a00543d7828115220e442e68a99108201c40108099002500465518a9d069a001c0028a950e3a289c00a856715221ebc02585cd0922210406e813b153207dc08b81b10a72195c1a38011152a2a4442085cd00c62a742b3871d10460b9445288a7018601bc37b85fd0b56276400b8a95144e007c2a980830161005e54d83d5003a1b8a008c795031a04bc3648a9304c60a0411d822d046612241c1843f06821a3407b83d70e15002e54c826502b610ac0a281f70272014417782f500e60da428284570301001e551800703522a74003834307aa159c0168a9903ee002c01782650022146403d87970ce606ac09d801a8023005c008802280372a640fb827100d500463638a0d12c22a7400383430ace002c33f888d144a20b454c81f7005e099429c8a9102aa0b54164823f0206263c15289b50682004417282dd015a0ae400d851480232a6429c86c7105a2a742b3834303ee0f5437a80d9054200441c8837d041616ec09d86650a0216cc2f6401b8c06015a00bc00703522a7454c802f04ca159c0fb8a93048a001c6e78113153a159c54c802f04ca07dc549824501aa001c1a183d5005a02947628eaf185a32dc07c8d470e0216340698de30b1e032c11e820d0312096c6828e5f00160b7c012819f002e065c00d4023800e06a454e800706860f542b38a9903ee373c51280330046146433986ad05ca017a011ca9d000e0d0c1ea85671bc600b454c81f7005e099468e8d47185a08344b08a0d00c20dd41cf8ccb05ca0dec0bb80fb0dea003431e8249051206245488c4102be166c2f18089020a029412d858f1d8a351c4b083191d5e20b454e8567000e0d0c54c81f71cbe002c01782650a720fc41c882d50592010c22d820b0a2602ac02c812d0ca2388401181268067373c6f18d47185a32dc07c8d1d153200bc54e8a931a0a15b40fb856702de08e42c780cb0dfa083411b828900ba099412280d50b1a001c1a183d5001600b472f82df00d63abc0478ec5004a067c00b8135003706140e9801a804b2a6454e856703ee091431e8a910cfe223451285cd0c9222f4020812280172a7400585671545005e6f18c2d199603ec6a38cb702c2034c2c78d1d15322a44620819f0bc604f40da400b954600bc54c8a910bc6001c54e83d518820ce401681a31bc6351c616820d007a332c07d82890b36373c37e800b019e289472f82df1c6a34740fb8539004a02242c781d5009a2a7400381a31bc6351c616820d007a332c07d82890b36373c37e82df1c6a002c067802f15320f546208d1d1522178c01280890b1e07540fb815f067200b472f82650b1a09140198d0501aa3abc07186530cf2005a026ccb5009a001c16f8e35007a332c0058c2d041a03ec1448a9d1a8e166c06781d515322a442f183d518820ce40168e5f1a3a0b94006806b1d5e194c00b8d050cf205040cd82b30269013608b80b91d5e34140a486530282035400b82b303f5009654c81f7005e2a442f18007153a0f546208339005a068c6f18d47185a083401e8ccb01f60a242cd86fd0016033c72f82df1c6a09945498cb7033e163412280250506065c06a81d5033619e41278016807b373c5518a9d000e289419c8a9912c20f540fb85390ace00f4384882d022e0b5405c834705ca1b8c50686c70052050c31e898f00aa145201eca9d000e068c6f18d47185a0834620833915322a442f180a10512166c37e8237013e033c1ea8567005a07dc72f82df1c6a00bc1328a93196e16341228203004a0354682858f00d6038c0ea8eaf040e19e400b402f953a00bc01e8a9900a6045c0038a9d07aa2a543848a2712c21d6c50686c700520b9455181f706861bd406c8a9104c602140268515024a05cc4c74053807a014a02fca9d154607dc1a1856702260ada029c061152900be6a38c2d041a017c144859b1b9e2a5401e84251992014c65a816101a608f40c4825b000e0b7c71a8d1d15322a7472f81a31bc6163c0ea80611522310419985e30566065c0cd867909c6045c54e800703460f542b78a91067200b44b08e5f05be38d4513875b05ca036400680671c42021c71e85db002e00ba035c1f70832125a029c06b000e00f454a8a99153a15bc029811712c2001c19c83d5144e1d6c172814300ea0d1c3d58aa280eb283438480290d8e20b44c780550a2901ae01e8a9500c3289c4b0814a807b00f454e8a93152a2a640248aa280a72a740d1863d07aa0a841e18a910b26098c31b8639020d01262b380bd152100f654e803d0ace2a8a01ec03d000e2a4c024404d95221a340b24049953a0f5454a8a2703460ce433f8a910042223430e85cd030e22f4142837b02462a8c020c38f07222a442e6867f12c2289c54c81f7002201841b7810b0bda06ac48f84ea807b2a7401e8567154500f654e8007152a0ce454885cd144e2a64551803d03ee14e4006809708a60b54172836300f9)))) (q (q (ReplayFast.packedGroup 5 0x540f4804f0e0e03c400784270cce0042004c009152d002e3638a51152a258450687090052021414f4009800a2a4454a8a9915362a8c0fb8a51000205a454e856b0b9a253c518888d117a1874172860903d2013c0d3800f03b2109c333873f048207ac147859f008a1ce40a740059546001454e800104ae158c1a680d501ae0cdc0f78a98800b00240058005152d002e000800902ea2a742b1801d084e10a43058a9880132a5c0048001001627ac54e834d05c2158c5488015153214e400781ef03ee109c341800d0cce17040818011153500260048a97000a005a004c00900162a5c4118a9d069a00042b187af152a0b8401a880d152217340378a990a72003c0fb81ef0d06109c00d400b8016007c0028a96803f002c000802b0002002c01a800b152e208c0008a9d0ac60d341708a95003e05643d7842708522a442e6806f1536294400dca971536182454a8a910b9a208c51880010ac61ebc17086670b820a3c01d8193008a037c092880f0035007e4118a9d069a00042b187af095a1c7440e8718801b000454e856305c2003427480d7066e00042b1834d03de2a6200ec001153a0d342b181ef1531002e005801780022a742b18175002e109c214860b1531005e0008a9d0ac60d340f78a98802b00042098563069a07bc54c400b953a0d3400082e10ac62a640fb8539001613a400680d70a19002e54b8001153a158c548800b153214e41a681f70592013c36382e1153607bc38d800f084e09cc2e0866700232a4454a85cd0002127c39d86c105820c1c1c0400b953a0d3400085630012095c06a80d7066e07bc54c4009953a0d3400082e10ac60024274800d01ae0cdc0f78a9880132a6c54b8a51153a2a4c54c8a97153618245488a950b9a00041708563144e05a40fb804901fe003c21385c10cce09040f5828f069201141a24001952e000455140079536000c5b38a9b14a225840048609104610cc2b085510bfe00841a0869300d2145401b85fb0be5000e4b080091536182441184330ac215442ff83290d2601a449385f280032a7400880070002159c00b8a95002a0f541a183a7005a15c414082e505ba05ec1318a25111a22ec2ba83f900062a542b38a9904ca04e415c8a930306002a00ac00700222a4400e801500fd007651280070022007454d8267089a23641868a910c76000454e856711b60a0413188d716ce008c54c8017152a19344068555005e1db402388e5003e1b4c2d18574805f18ec54d860908660d04010401f8cfe058c3698537000500760118017152a2a6c3048a9d000e00444118a910c76007c16b808b00fe289400e85b1000600fc04c809d14a2) (ReplayFast.packedGroup 4 0x47c54e80d701aa0cdc0fb815480072a8c54b800900162a74548800315322a6c00288d911b6235c00081750aca086c4b08a5103ee062c00680010aca07dc0c5817504360b840038004801b2a4c0e788e3047d000e54b800900162a4454c800102ea159410d8a9d153618240018a93105a01b43468018800700042b281f7031605d410d82e1000a06f4018842708520bac37286670eda000a005ca9d00122a4454d800b000a236c03f8267153207dc0008565029a15fc06b80d50a721432005ca9d00020b842b2800902ea002c20983ca8017001444680010aca00245488a97153618245288961001625840028a9b152e29443518a25001a2a62005ca93105a0f143638a0d00da1cec0058a9903f20dac4c786130d1a016c4a1894103161fa44d7811b03c900360008009096215940f08005111a2a444a78a97153618240fb818b001e00940728a9b000a0d04006400f8c02208c0754007837a00c421384290dca199c003400d8b8a003a005c005028e09e2004ca9b152e2a440068a93152a182441680090002289c54e800b0ad61a3400c8aa2801f09dc0e2400d952e2a540048aa300022a742b5800c800f1db4003400d800206740028a91153200ac05e801280132a5c0048a93105a2a6c304800515222a640d98a511546000454e856b129e)) (q (ReplayFast.packedGroup 2 0x142d0864301ea1a22001ca99153a031c551800303ee05f40b3810c800b2a545488841025d000e54e80c700060b940024003953a2a64063800307ba071a001ca9d1532009c5498a95145a1c24551834d0a72000c05c4005869e0a82001ca9d0ad6031c2ea40018002000c2b58a9c80072a8c54c80030002) (q (ReplayFast.packedGroup 1 0x2a8a001c003153a031c1134003953a2a8c1a68a9915462a740138003000a2a7406385d4800b031c1c48a950e3a28b41ee802d0502043454882630256) (ReplayFast.packedGroup 0 0x152e00040018a9d0ace))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a004009000004000002000000000000000008020000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a004009000004000002000000000000000008020000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a004009000004000002000000000000000008020000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 77, 87, 157, 182, 204, 207, 218, 229, 231, 235, 242] 0x408a004009000004000002000000000000000008020000810000040000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)

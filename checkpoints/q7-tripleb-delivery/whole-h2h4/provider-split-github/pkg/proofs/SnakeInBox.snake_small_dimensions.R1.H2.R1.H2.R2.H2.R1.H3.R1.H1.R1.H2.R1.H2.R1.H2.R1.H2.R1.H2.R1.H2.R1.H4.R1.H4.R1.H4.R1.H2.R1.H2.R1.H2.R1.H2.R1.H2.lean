import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x146685508)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x102131) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x15687c)) (leaf 0x1722d454839)) (.fork (leaf 0xd219c32829) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1606b9296)) (leaf 0x1121b1)) (.fork (leaf 0x10915f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6985b)) (.fork (leaf 0x11718d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c437831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15269d28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2581b) (leaf 0x5b036))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x20220438861) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2d45683d)) (.fork (leaf 0x1da1c43684d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14f8ee)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xea19431845) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 3 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c69128a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x63e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4581b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1656c3584)) (leaf 0x16e2cc51833)) (.fork (leaf 0xe619431843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x159eac556)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc35867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(finish h)⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14968b288)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1b21842c855) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x18ff1862e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1d21a432829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1626bd578)) (leaf 0x1762d459833)) (.fork (leaf 0xd619c32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1181c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1566a5290)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x173ee02a0)) (leaf 0x16e2cc53837)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1696cb29a)) (leaf 0x1722d459835)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15d6b3564)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2d81f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2444688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023045c8b1)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1548f8)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x112a23)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x148689288)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x15787e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1021842f851) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1546a128e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1da1b43284d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x150870)) (leaf 0x1722dc59897)) (.fork (leaf 0xea19422825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1686c929a)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x16228448889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19231c62889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14a864)) (leaf 0x1822c457891)) (.fork (leaf 0xba1542681d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x101177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1458da)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642a819) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2b9)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d61bc35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x17627c4d893) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1646c1580)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe61ac32863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15226444809) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x109151) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15069928c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b616c2984b) (leaf 0x85))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16bed029c)) (leaf 0x1ea2d459835)) (.fork (leaf 0xd219431845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15e6b5568)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19631461883)) (.fork (leaf 0x10a16f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1558fa)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644a889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a839) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1448d8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1887092ac)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a432849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10c15f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120810))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x15369f28e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1b43282d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744681d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea1a432825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d432835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14ce9228a)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b61742d853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3646a855)) (.fork (leaf 0x104a07) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x165ec4586)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15aeae292)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623c45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x149e8c288)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xf21642a819) (leaf 0x3f43f87e0fb1e43685d07a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2b5)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14c8e8)) (leaf 0x16a2cc51833)) (.fork (leaf 0xce19431843) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x121892))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15224444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1131ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1518f2)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1d639c71863)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14e86c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x107163) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15deb4566)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10716f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x114a27)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x181efc2a8)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148e8a288)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18bf102ae)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21e434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1111e9)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842c851) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1488e0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1f43684d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x172ede2a0)) (leaf 0x17e2dc59897)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf617c2d853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x168eca29a)) (leaf 0x1722d4598a5)) (.fork (leaf 0xe619c31823) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15ceb2294)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x118a2f)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce18c23827) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x108177) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1da2c45688d)) (.fork (leaf 0x102159) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2bd)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x164ec2582)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xd619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0xced96242))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(start h 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14785e)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b616c2981b) (leaf 0x87))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e841) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16ced229c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1b432863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc32835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15eeb656a)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19631c61883)) (.fork (leaf 0x1021c437869) (leaf 0xc758723e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1857032aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144858)) (leaf 0x1762bc558a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1568fc)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21a433865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6589b)) (.fork (leaf 0x13e2444788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c436851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x152e9e28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6604c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x16f6d729e)) (leaf 0x1ea2d452835)) (.fork (leaf 0xca18c22825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d432855) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c691520)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x165ec4298)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619431823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224446889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15a6ad292)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623445883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4781f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b514)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21642a849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2b3)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14c868)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe619c32863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x121812))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x151872)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14f69728c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1ac3284d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1696cb594)) (leaf 0x17a2d459835)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x15deb4294)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202304588a1)) (.fork (leaf 0x10416f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148689510)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1578fe)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2744d81b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842e851) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xea1cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x148860)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c63897)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1508f0)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1111f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 47 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14d693524)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b61742d81b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f43683d) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b435865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1686c9590)) (leaf 0x1141b3)) (.fork (leaf 0xe619c31843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1121dd)) (.fork (leaf 0x1a228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1a232463889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14a8e4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 52 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14b68f28a)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2bb)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x164ec2298)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc31853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19226444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe1bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x150e9a28c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xda1ac2682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16c6d129c)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd219431825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc32855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15eeb6294)) (leaf 0x1e22c456891)) (.fork (leaf 0x1be17c2d81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a631461883)) (.fork (leaf 0x1021c43786d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x184f022aa)) (leaf 0x1f22e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x147e88288)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x188f0a2ac)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0x1021842f859) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1d439863) (leaf 0x120890))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x153ea028e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1942682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1706d929e)) (leaf 0x1722dc598a7)) (.fork (leaf 0xd219422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14ce92522)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1b61742d84b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43d875) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14d86a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xd619c31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce35c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15b6af292)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742a84d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c516)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b21e42c855) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2b7)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d61b43582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d81b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1646c1298)) (leaf 0x1e62d459893)) (.fork (leaf 0xce19431823) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xcd593242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x115195) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14fe9828c)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb614c2581b) (leaf 0x5))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14e8ec)) (leaf 0x16a2cc52835)) (.fork (leaf 0xda1a432863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15e6b5294)) (leaf 0x1622b454831)) (.fork (leaf 0x1be17c2d84f) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2344580d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18e31461883)) (.fork (leaf 0x108a0f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644a889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a512)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18c7112ae)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1151c5)) (.fork (leaf 0xee1cc31853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x155ea4290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1736df2a0)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ea1d432855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1161f5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 47 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1468dc)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x168eca592)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac31843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d232463889)) (.fork (leaf 0xf21d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15d6b3294)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2d84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b235c4c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023045e8b1)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x154878)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10c153) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14be9051e)) (leaf 0x1622b44682d)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2bf)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16224447889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x159eac292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11e23445883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(start h 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1478de)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5602c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c841) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21b42682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14f86e)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xda19431825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14b866)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63746d85b)) (.fork (leaf 0x11518d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c631c61883)) (.fork (leaf 0x1021c437851) (leaf 0xc758730c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x185703604)) (leaf 0x1822e45a899)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a20bbd0ef02ee43c217fcccb08990bf66008c2a85f71e14679878685f3256c383878485ef086c15a42f58e9a33cc3a542e984120ba2175c13502cd0a4e1498c4685d316f42d442e7875e3112170c1770c0105160a28c4885ab0d6c1aa8160859f312426684d500c213fc0b242b18596083c15d42ad8fa2212a154c9a3149d0a9652b8d1314a90a8e56b8ad902c50a7662289c916c2278214cc5dd0b410a4652f8290852f1184223829587ce0fa40b04293850228e4148ca6302cd0a3e42a8cf9109d0a365e38bbd0b510a2e4ff8a0302c50a0e4f38c448503311c51a812b147109d61ef83db02c109ae1f283e302c1099e1da83bb02c909968889120839f073c7a34255839e3d12123c1cf1e8509160e78f408487073c79f4185830a3962120c1851cad08fe0c28e54847b0614729423b830a39420d1c1a31c9508e60d18e48846f068c723423583463912119c1a31c85069e0d38e2c8463069c715422f834e38a2116c1a71c4d08ae0d38e248453002c70e42278392372a110c1c91b9108760e48dc6840307246e241ff835236a20d8c1b11b3107ce0d88d96836b06d46c541cb836a36220d2cd7b039606946b641f1839635a20f3cc391315079661c867c812f30dc04b41e1866e31220edcbdf03b3269457641d788b2111a0eac7cb10a507467ad89a71eb9073e79d80011e79070e56d8add02c506be6058b3e8053310c1c28029071906ae6d08da3012b1b4c04a8c46834f38840b68e22834738fc3eb8e40833b38bc6498e30831f396c72e818e830b39340b88e4e81f3383c7068c8b1bc903a607c8df88017002c7048df902f6002c0e381c91c1203a46dd8dcb1bba002c0e481a91c1203a47058df11be637946ec8dc9039e36e20bdcdcf190e3742074cdf91b6231ec6d9400b83a203a40e48dcd038e36fc0e18daf0362367c0ce81850346069c0d5817b0016447c88e8d2e8017002c69e417b82f6352a0d5c1ab1aa9069e0d38d628347068c6b94185830a360a0cec1af1b2103a60e481c7035206c40da8de11bc637446e58dbb1b7a36cc6d58d991b1607540d2819d1ad635b46b38d5b01d235620eacd7b0ed235da0e8c1c9038e06a46fa8df71bca07346ee8dcb1b7a073e6d48da118ea368a0e6cde51b9e32046e841cb8396355c0b48d58839706746ad41c99b8205bc6e141c78352070c6d641a9838e07240d481a5033a35f46bf8d771ad635b46b38d5b01ce35620e4c1b51b19071e0d88d9a8387070c0da81af1b1d070e0d88d9c836b36140018d868363364c0b58d94835f06140d48d80830b068c0c28d708347069c0d18d60834f06ac0d38d52835706ac0d7911d223634b20d7c00b1a7506ae0bd8d48835306140d28d6e830b068c0c28d5e8347069c0d18d50834f069c0d4911b223234aa0d4c00b1a71069e0bd8d46834b06140ce8d5c830b068c0c28d4e8347068c0d29119222e34a20d2c00b1a6d068e0bd8d44833b06146a6819d034644548898d248347002c699419d82f635020c2c185033a445c88a8d26833b002c69a41859a8605ee61d8d3e801730dc69840098012337400541798012336c00541778012336400541758012335c0054173801233340054007801232d40054005800a319c0034171800a3194003416f800a318c0034003800a318400340018002317c001416d80023174001416b8002316c0014169800231640014167987a30e46294165987630dc6284163987230f46274161986e30ec626415f801630bc0044159983e002a0a9cc1b001505465bf800a829f2df4005414b96f6002a0a4cb790015051e5bb800a826b26ec00341339372001a098c9b7000d04b64da8006825726cc00341299362001a093c9af000d04964d68006824726ac00341219352001a08fc979000504764b8800a82371fac00341198fd2001a08bc7df000d04563ed800682271edc00141118de6001a087c6ef000d042e376800682131af400141078d6e000a082c6ad000d040e355800682031aa400340ff8d4e001a07ec6a5000d03ee351800681ef1a8400340f58d3e001a079c69d000d03be34d800681db19a400140eb8cc6000a074c6610005039e32f800281cb001c32e800481c7001c32d800481a3001c32c8004819b001c32b80048187001c32a8004817b001c32980048177000c32880008173000c3278000816f000c3268000816b000c32580008167000c32480008163000c3238000815f0024322800a815b002431f800a8157002431e800a815318dc00440a78c6a002204fc629001102762fe8008813317e400440938bea0022046c5f10011020e2c08008810315fc004407b8afa002203cc57b001101de245800880eb1224004407386a20012038c34f000901be1a6800480db0d2c002406b868a0012034c30f0011019e0bd800480cb05e4002406382ee0012030c1750009017e0b9800480a705b4002405182d60012027c0bd0009012e05c8004809302dc0024047816a0012022c0b3000901060578004807302b4002403780f20002018c073000100ae03880008053019c002402780ca0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8dc0e88f60846f10a47b74235884e3df20e7c1cf046a114c7954235885a3ce2116c255045a114c794422d885a3cda100c2470402114c7934201885a3cd20f9c24503e6114c79241f3885a3cca0f8c1f1047e032471b823683e3063c73141cb839608f411a822d1c69072e0c78e608357080420d81ab03e6072c0f8842e80d70004621838d005201ac190437b94c229741bd8290832b177c1e040a582d602941d5412f82da06540ab812e88230b240a1824e8767216420840c182da125c09c812e80fb05ac06080a500f90ebe13c813d07660eba201c16908050f9601e83e485fb000419484950641002600482fc89ef05ac18644f58e9e33a43aa44f3856e327c15d417988be05e429b86070c5906f60de8c8f037d13c6367816f120629d438044ef8b52332c2d243018602311205fc16f017d13b60038974880b101462344eb80022612274c1751701139e00289bc89cb278462244e382f218b2270c16f0e01137e51d8c4689bb28dc62344db80020c8226cca39188d135e4f58c4489ab278c62244d393ca3112266c4cd1891123e0b6812e8817102c623417382e6123a204c409188d13460b887ec899f05ac03e4385870a310a265c16900590e0e1c18c428993135462444c589963122260c4d1189112fe2678c48897b134c624417d82e205f2244c1750b090ec60b687b887170e3462143878716310a117c387188508761d88c44836b0024615417b82d61afa064c22f0192385c706879b1c1d0326244821d1bf205ec10e8df9091203240da8deb1ba6080420d81ab03e6072c21781f11aca31ac6b3417b9bca37a40bd81b48193373c0648dd08977080c25bc2ef058112d606d80d702c112ce49886d10ea1025e04a8096895f3a3c4308e90894f12740b0449f8012183c31d41d590b20752246c28f07de21740b3442f885e35e210ec21d1c010f8e1f190e489170f8c8714489843a380a0d5c1ab1b49106e20d8db4875b0d7c1b18357075a2cfa243c24d192a0942242d0bf16ca4302033c14100ce093a23ecfb1077a3eca23dcee111da3b8a23cd00314ca401223bc86f03f6059c22bc00502c9114e79082f31e3d11067778ef11dc23b8c76a8cb11d9910fe2228c7f089d0e261c48c428877310c1c68c69071110e61998404886f037430b82c0886b112c660844488672dac1d48b3e875b2dac622422998920ccc2e684cc844b298452e8c568443063416482bc83ff1fec4008162839b0b4415b41c9844a088c0b041c78faa212a0d4c18d056d069e5b182ac83470eb4622419d9022204c0b1418582d219ba074c80d100a058a005c19d086606140d181b11c7a069c11081ff001606a40e381c91c3a383470f8dcf039a03a46e88e0f0e5a368a074cda91b7a03a46e88e0f0eb236ca074cdcb1b7237246ef8df101d238120ffc1ff1bb208a407c8dec844308a407c82211be2381c0058e1e8867063c733419d9cf639e4219819d1cd510ce0d88e3904720904118c18f1cc906c61188433043a381c0d882211be510ce70d821d1c0237e470c8e0f191a383210ec1b11bde37b40e681b5834a37520d8c1a503fe376a0d2c21d086610d40d881b5085e069221ac1ab1b4d10ce20d8db6885f35dc34b8d74885b3cb40038f2e88533da40028f6a884f310c7bb83631ef1108681e8ac5207d107e62490b506ee42da1f1d0e107c6437a20ed10102f2440a113d1090012442a110c1ff1bbe089c20d81c71b7507fe110841d035607fa20ecdb9083736c43758db288333eac7df8fc11f623ecc7d28cc51f35105e33a874c882b059c209c16f02c910463e58850881f2d1c68a8b4086a3118c22c83510ea1103684985072129101e1ec83f688071c1433a866e88031f5c37588d504d10ffe1eb83fd8e061c140b143fb988a2dac15683fb13420fe21fdc3a913c10fe6156816287ef270c4e4844687eb213c1f78105820a059a1f9ca33188d0fc60fe8c5487df212c08a884e87db0f541e5816487cb07ec0dc43e38b7e31221ecc46118850f5e3c4839b07a71e540b343cf81ba11d422443c5840a081c0b043c398860e340148c4909aa1334038806102c901ae03581648783269452c43bf88c2118c3a943b398ee093a1d7c279027a09421d5c20700f90ea64e089c702c50e9e624853509361332067c4ff0a020592065c0cb019e05821d1c4b1095e05821d0c52f0a7231521cdc789021e1e121ccca35188d09be52c82eb149d014e134826f00a60e5613d816485cf099c173437d95aa2cfa1bdc86918ad0de61258c73049d0dde2a48c4286eb3124280813f09a50146028816486df2c0c57e8c5686d31f440b1402f805e310a1b3c85319c221421b2c5cd08090d5657d8b0118ad0d4e5698ad102c50d463668c46869f0eac622434d9d2a3aaa1a5cee104fe3b8a1a4c9a3068f29646778a52868b28f4623434389320ba219dc50d18a90cde3e88aec866b1d6c3b48754866343240ba90ca865732ac15b42eb82220baa192c2ed05ed0c8e4d18aec863f424c84a8b071612059a18ecab905490c6e2248cc708890c667ea8fea862f412c0b9904c862743ac18943158932168a0bbc17721e90c4e0bb90f28613124c184430f861e1e2a188c2b919520ad2187cce10f190c3638186be861717042d343098bba0ba2183cb451a462d0a182c85b10be315a181d0930a064252180c9eb19ca)) (q (ReplayFast.packedGroup 6 0x66c5a0465f8e3e1a3c0c2463d8c7a2bd232ec71b0e3e058a2f7cc070bdd196e07a81010f0d1966673874e8caf1e5c3cc8c568cab311c0f086538da20e621a2cce906891946098812909b9193e0b3868b07ad19366228b6b0d2a03a42c9464b8dc613da324c9a515f1191e1bb8c488c8b31145b5869509c9181e0b180e90f86181a235c64508d6310a322caa7188d190e01a84ca8c83040c07f874a8c7f21643e5884c8c7b049c576463b8b5e16b2032c06502c917ee37488e2814317742d6407f814201fa10bcbdb042d044652785fb14b204440b3463990b6213a31bd08d0aca17c42e3d09f21420c0c83f90868397261c27541a58a86171c27140f9834a03e40e546359f7618ce7c78fa48c633a3c0f78e908c5f0a441a382a5133a1b7c0b346078386181a316c7cb15ea0464429462b94c61b7c52a4629a0e6421a313c231048118260e387d50c111896747886f1d21188e75b8ebe8c3f050c124461d8b7a16b2085c1110216136210cc1430979085e5b38008841b085c10c81608417082c10681608c2331142698d0f0505183e74788671d2118367a481e11e95182e3ea8b63038e182607a88528c0f058c3de83b08c033fec808407f80fe133a1fac0cd017a03dc1fa45ff963e2c3c42743418682136a2fec36106ba07222fdcc451332296409884d685ef0bbc17b45f980f631522fbcb4d169e315a2facb63038d17ce845909e8be314541c681770a1608c418982408bdf2da40da45ed91d2059a2f5c44b1986111a2f4cc450d1a2dac14145e78d9205ea2f2c29102ce266452c45e38d8a05ea2f0c2b5193a0aea2ecc78f19de1e222ebc7930dbe1e2a2a9c5530a51174e368893d0e99174640781cc8b9f0b1c17282ba8b4b24cc2d245cb8ba231222e1c7930d961d421a8c4610f260d422dfc1630b3a06122bbc21b0aed16ce49785a58fe2249a2cec8071006058a2ccc18902c1165617682c08b271394269812307e9163e4048b6b167d162e1178cb9070d162636687930ea1161649787ff124d15de069857683d707ac01e81bc894f126c2534583864e136a256cc43006a15fa0abc157091d12ae25684ab02c1160604884048aff310c1998547070915f6251857b8b7616b22bbc2ed05a206041604575807a07ac0df45738e3205ea1b8c37106e605822b5cc43153e11ac62341e183c2310a2b4d06f211114268379082848b417c81982448a0b402480e44ff9fbe3fe227ecfdf1fe513ee7db8fcc89f33e2c7d0442d9f163e9a213c42d084d12567738efa88ff3b9c780445384663b42217cebb1da110a675d8ed6831f063c755402d805a3a1a20fce6f1d0d10760168e80883739bc7404243846a142480f423583e6141480541f383e613fc7fa41f383e613f47f041f383e613ec7e741f383e6114c7dc41f383a210a47d141d183a207cc11a82431ea107460e88f8c83e7106c0f984f91e25106e20d84951df9106e11d842f1dd108ee119841f1da508ce119841d1d7908ce0c7841b1d59063e02c823b1d2d016601682331d0500b6115818f1ce1003e007800d02d2016416a802c882b2b1423f43d587aa27cc4fd83cb082911de43381f708ed0c3650b86c502d6225c372830c8a3725b43404483959219fa240cac9131d0f8e5ba8b5487832fc458643ab8906120204dc483013506960d2851a839706946fe81cb07823852115c1a504560eac6ff433186620f8a210c42107c5145621085148acb42448524561a11e42922afd0912145156e84790a28aaf419c83e4555a0ce41ea2a8d02904a9153e80090168a9b3ffc80b4549a00240522a0cfff202914fe7ea8fec8a733eb47e145379f5e3f0a298cfaf1f8914be11f8f96839f3c1c0e7452d9e12073a293cedf1de5148e76f8ef48a433acc763451f9d6a3b22005c00b1d4514760058ea08a3737f411541a58a3606946eb451b9ba637aa113d0f9044d090687b8226847343e487e4231a1ee43f2064c0c91d1507c60648e88801703240058e8c836307c473940c98a3608c41208239019206c471d451b83e239da28bc1f11ce9089e87d822682ef43b40bb43e3a1ba0f8a28ad0db07c5122e86c848a8a17435c2454331a1660cc2210d0b106610e36856838c864342a41904255a0760952123d039048d0c5e81b83170842411218bc31720a5142680385059fe213fe7ee84fd9f9613ee7da84539f3e10a60e88f88847f3d5c11f423d9eaa08f211bcf53046d109e7a7823483a3090c21384291e9a07447af442988523db2213c4271ef5073e78d81ce845b3c5c11642019e2a0802216cf1103e5090e27c8243085a3c3c2298f22885b10b479844f99df21256772842f9d9e107e75c841d9d52106e749823b9cfe08ce0c78e6c8457384c0e5418f8782063c11d82331c663844115418f831e397a1e0cdfb0757374c6f341ab9ace06aa132cd650355089e1328227083a441a113c227221d099613283ab083a44121d5c22722190cc619890c7083e42f2198c33121a10e361c690c5083e42ea1c6c331219d0c8619090c3083e42e2190c3312199095612a84212091095618b9056848f091c2109046848f0c5c82a4245848a10848214245862e414211fc23f048a07447b3424588523dd211fc4271f0508f611e823f03a23d9211fc4291ee508f62138f80846f08dc11e81d11ec508f62148f70846f109c7bf4235846a) (ReplayFast.packedGroup 6 0xe3419881770c4e0c4c24583210f4f42748358508868b424c84a8b090689179631585e48d1b1a3442e884e84ef09dc62347a584f2093a030c06109911b3e372878484ef1b3c14941c78d1e071a029c0a300a5087613e827718a9068e622821d18de068a3d1c893112e058a3d0c7d3076116261bb8c488a4f149c66f85888f3f1e943d5831e8d4f3c3416f8f0a81931a9c064879d1d0903260648e9c8f3b3a3c7488ca51cf90d168498345212912a610284a90d451c7619483848e331c6438e816283db07b40f48c548f0f1b1c0bd40bf949e3464528404f951e0d8c223404b82ca0e5404780398096013c01c80be8f07310c22c833300511e06735841f1d323a6c3188e7d08351dfe06982d105710cae1798695109d0ae619582b88efb13643bdc46318851d661ab87588ef30b2410582b68eef03a442547758d2a071a2cac2030b291dce38389268ee32ae456284488edb1f545b18aec8ed70a440b3899d14b11b761d486dc8ecb117c62a475d8596034c15b475988b2113a0e3c961038d149e36687930ea509461278c7704a11026623840918ee102a291c5270a463b847718ed91d9a32c22abc2cb0aab083c160425584aa155a11bc2550aa9080610082368d4f032474f45578d4e155a122c6a720f1090e18b9009204508fe122860d03560994121423d847a183411f8f988eaf08f47ca46a9847a3e4a18bc3170d51091e81382468e6f037c39b46f5816a02c44e686f48d431c1c35046c98c360b2c06981990b29160662385cd0b0100265b480088d17030c34545d19012174235ec707129a1e5c3c445778c2e15da328c88d0d9215ca201c68f08050d1628886bc842f2afc10b41318252311c09883450ca1069623381a48e9f222c3df87f90761162e2c58c4283cf07840f3441f8a2e107a3a5c9cd1396058a3a4c3a30b451d1e07084468e8b40941234743875231123a0c69510951cfe07084aa8e7b2b5456785a28e772d8c1f7473994061b9415242cd80b6132a161c2cd058631522bdc6170af603842f5473781c20582399c6170bd6168c070857c8e6318f40b3472f876e0e2a326cc450c9a1912396cacf16c2076a27bc6c709ed19364cf864c8c17267430581668e57086c0504729859609322bec4a1094605822bdc57b0afa12840b0472188ea1142267c0df099d0ffe0b182f305de0bb434780e907de0ffa2a8c5510aa91c7e7c38f8e808301640c7834d0c6239f201cc0390082093238dd00d0e2f1aa48108316809f0124027824c80970114025824c80a7008400c82ef00a51c4e3a88cdf0ea51c3e44d889902c51c063e588568dff3ec46628fb28a0b141412244d3988a2aec34a84d28dfb20445698b3e8df72aec37cca9d15290a7662289a50539178e44386e70bc507665b081d88def061c0c581608deb2d8c0748b3e86c70d8c62146f380de0592023c249008e093a1b8c0df06e1106620c851c8ca72ef4329400992d200221cac27907291bc61ee85c10b591bbe42c87c910a51bb62ee820909dd1b8e5068a1102c5032e0b080cb09951b7634987f30db319d40c244038fe6100a19dd093212a103419d46879dc21a1c77146b598860e2465b822e85470a8c35a44398ad62a746218439188d1af62878165160e1af236bd011213e1b56812908b048e1b4e35390768d9f1b340b346cb90c20a3a028c1c1004e0142362caf719f22bc2361c9310da21d3235fc88f177a2eca35ec00302cd1aee4d184ea85b70b6c12446b98276133235bcb6f03b51ad65ef8bb28c7311741f085ea8a57254c31c41fb8a56154a0fbce8f1d2207dc0fd816487a71e4c1e946b398860cb41c546b18d2a1e22039c07302c916ce4ad85b2862b16ec18a46af865e1312356c1430d5700d40c581ba8ccf16f40504665988e2ef432a4637988e0d1426e44859892121431b45f1890a17c2210c485084115463328550848b199c33282448643121419043178cca0c5a28bc2650a2d109e306842683a3099430681ab03a23e9a11bc60d046d08f6306823c8a5f183429741b184ca06c2016c1ab04ca00b2064c2650191114e13281ab08a508ee13281ab047507ce0d5860d04ca07ca20ec1ab04ca10720c7c2650356063a02cc26503560162115c265035608aa07cc265035603e2119c265035608cc76b45218016148228fc00b0a3d1456242851486631214198438d890a0e322abc6670aad15563338554848f199412342558cca40ac12a46a98cce418a353c66720c91a96386871102c51a8e0ad848e8d4324c434140278376009c0e0469f8326065c0b0469d82ba09c215fc2bd19120afa34dc19f0342058234cc34b1ddd1a2e066868907ad1a1e482890102cd1a164e18c4482e70edc0b98c548d07256c40489268ca72a743294033988600cc2c54681988a1a545b784e48cff2d8c5a3467d86ba0d840b043f5988a2dac1fa85e88cf7061c0e64677981a163a339ce0f0f363832337cdcf0e163742336c2ed057919ae17780c505750ede1db83b918a919a655a8a94867b099c19e821c8a3b3e746228fbf1f8211f47d284f39f0a3e3a0a8cfbb1f7a11f47c284f8828f051c0a88af483e3034c165861709e5002e132851d001639f4318400b83e2002a333d05915aa416a132ce2f028a38c20d5cc4304ca010c0d54665a05e11ac8164663831a15762ae85288cc312bc735419b8332))) (q (q (ReplayFast.packedGroup 6 0x22464ad85f891131a3c0b1487d87a61a2c344887b99de1e3a43cc74b15722a52083cc4515821a543c2810710e70ea44394877826e123a43ac1010ea603bc07e884e820303cc080884e82fb05bc0b3415582aa05f22b2c1430ac91bee60589c30df5024e22a809290e7311434a8ac107361932418c8310ea118ee02183be809b175431d402f805e0132434c2c505ca0af242fcaff160a315a42dcb0702cd1e9e4f98166899726943d3439d988600d4265839d071121660bb83130c4d1e9e56086a78dd22fac05f4103820617a234cd07f210e1e9a285c50b062519be2d785d50b5116662d785b518a915962e584cc890b1a6424243e18d320f842b240418b3219bc02041ab87c2166433781aa847f0f843378599047d17c634c85f089f70f8427d41d18b3219bc35381d08a7f0f8429f431987c20c62016c66f0059114e337859908a508ee3378599047507ce1f085990cde1a9c0f9441d8cde10720c7c66f0b32063a02cc66f00b103e633780f8869b16641a642338b3219bc11945218b321482005c59900163acc76441778d3205da189c699062521561f08fd0908f1664758483d8b323aba038c3e11fa500a61c5802900e20e52419c043104e06ea0f4c2d903d20702334c9c30cd119066218931096620cc27a4519988a2b0434884e48253190414881670252137a289c5190a2620aa41dc9a515ed013602684ca8b5716ac65685a29073256c3478776889f111c642844e888b11d406e84448e5f1d943974837806a0e122f6c8e70bd9003e01a800e906b1b444988c430e0e0f4c3aa84b31067010c418c46b070920be09c848e905b2fac3b64057806a015a415c1430b7a1332414cac10c89209625a84448cd32a7460887150cd1193e6088715124d17e63838ac10bae193a049c4c10bf2133404984c090471a545b5884e88ff11fc100481b807e04e440cc5470375202e133858a8fbf310c2a3838285cf06bc4e182e718851bfe7cd86ff1f391a668738bed21d10f867e383e11f8e28147e443e1988e0f847e4451f8b323ac428f44419db611022cec59d12b6249a308c13902ad166675282111d4d133e7668ed90d310c062dd83dd0b450a0e0698461088d042630b899d18921f7c0b487e70602310c14185990212201c092821116c618441ab87f707d6202c25184a10afa1cdc21a8447158a118c52883f30dd60254267480b8b7a168a308c0b3188a1a4c30847df8fce0a0c2cc81250fbe058c0898b630c791f7e62389ff0c6d16863ef85a08993132464a84c087c70e5424343018506311c50087f685070c041f18b630c7a044c4ce85990212201c0928c43173a0f745d28459050629641ab8ac508990c064ce8c490212201c1088c4307ba16ec22c86170b460c04362c4a309421cda180c435088e17ac562836306010f8e4ce86c507c6310a402c39707150a0e62284330752210414146b5807a0eec35a4599824a2062012c3330afa00941c244038da6422a093c9bf138a058a084c109188631242998499080604940934403988e26743628b0710290f8e5838c490a662012093c99d13fa0d1a084c12502122064405410996c618f408987e7024a049c2018108824f1f9c092812716c618f4089881b188616643ea821107c61f9c0928b630c7a044c406810887c72cfc6088bfd0212267405886c511522bec1f1481b96c62d144068109933a042427545998a8e31220c8c1910b3120664ce8108902f12542134127824e26743624127941e04940938346902b31241998814834b0b4c0d248158b761322409c3330715202e5b1874b022618f2403c12302661b12402c5bb06661264264480185de03742f047fb8b7a093a09ac4990b7a0862092c125026a1b123fbc99d0d8a04d41a347f388ea031c2244743957a17ba275c1630dc613aa308c7430c210f8e5a983e311551fbe1f58444825f04ec09747ed8cde37e433980588fd70e54139422b8cde08aa3f4cec11daa1eb23f3c121025a1b123f2c695158227b23f1c6a91f510c562dd8499062a32b42d54219989214d410c41098212041c52947e192423bda3efccd30b4d1f76445888d02c508ae339822a8fb72d1c68b8b44889b113c644844c8ebb185c3ae47d990220ec232dcaf31a262bd20d3c689034e0a3c0b186e50cb51f4e0c881890529129625286ec8f8b0b2410781a8862f078419983168f871d4c3a8871300860b7c0dd476588aa1d921f6cfb107da3eca3e0c2011dd63bfa2cbc59f0b2e0ada329c7d515f10afe10182be8c1b033c3578164862f194c62342658272133211ac4050092102a0adcc470da21f02060c15b018106ae353831704ca18340d58235204508063538200847f1a9c11f44278d4e109a116c6a7045914b6353852c839f1a9c0e747c1988e2ef41cc46fb8e121bea3dfc3bd07151eee404895b109d1216122848520d641ca15ac2ed0569015e06d805709951ee62ef81d88b6f16dc27145958592165220ccfab0831082e0a182c90416022412447b78e0e24c449347b5817602dc34a87768c473bbc220847b0c451ece1bb8ad509991ec634a895b07dd1ebe7d889fb1f651eb61a58eea8b7316e427147a9938a1a4c27245658d4e41fc2148eeb1dfe08047c78fa51f763f447f18ff7201a1c5c122908b0aca10bc24a842709f213ec27e850520ea421c3d447ab92c21f5447147a9a142) (ReplayFast.packedGroup 6 0x1e0441e8ec50a46073c2978c431fde11e45b190a711a63b0430b84411e0608b4354821b10aa178417981050f961f443ea8ecd0fd23bfc1008f8f08323eac03885310a7e150418e86350d2a2b0417d86e512b20e9421a83e907ce1bdc16482b8820b185c5b1821b10aa17841798f871dee39ac0d880c9108e37941158781107a3b144698ec108823c0c11686a90a3e148c0e7852f1fde11e4853865b020a185c10d85e105e62ae438485d70d1631240e58bed08ae0fa41f386f705920ae20e5cb630c2e086c2f082f30e62203c16482b8820b17fc5f58d131d9a1fa477f82011f1e10647d580710a6214fc2a086350d2a2b043da884b109a0bec08c86e50dbe0ea407487e5039604122ffcf871cd606c406488471bca08ac3c0883d1d8a234c76084411e0608b4354851f0a46073c2978c431fde39f423c8b63214e1fdc0ec8c451f3a11f43bb8fa90a723efc7ec831900e2150431a82011dfe1fa476686e904b23b84775842911f63adc7478e910c1e189436885ed02260a44444431d95721c24466831d0d161b94317816710f21d2c5f28bd703962ff407481630fb61a3c2ff8789029e195a444c3d309c121564428c428c6b406486a8fef188a18d43bb88551fb23fa47f18ffb1fee23e2442c0df01c223623bbcc4306ae0f7422c875900eb01d41c345e392c2178c0748777110a222218ecab9063a0c3c52f83d292cf0f743ac49658d1e212a4a4c61712911886621803f05a22b3c3108c490a8e050c48981bb101e0eb247cd011201a1d1447c436f8f2e0f4c3cc87cb06de196a4b1d09b10b30e341908858927f2b3c5ef8c451036269434a8ac103b213543e587d1100e0f4c49f4959988a0ea440d4879953a1c2443c40d9871a03624a8cc451386206a4a7c547189125361b1881a910b2fac3748961110a1eac31688e90c15252610d88008edb2fac4d18ad10ed924fe4e083a907fa20a6372830e903731144d288288f9f1f441fe46459f7a2152313c139037d184637b84b68a8b0b440c3881a88f711ec775415b88c611640ad448b8e2e427c839838d210e0cc484d81770c4d11966228abb0c890c4e4b087ce81b30cc41908177091608e41898226801f036400742e38a8a16d423282e309c505fe0bf86108f0f1e1c0b1447b88f63b32288c93f084d104e8499095063e14442878412928f1bdc15b47af91ca1ebc1fd48d39bca39ac6fc867300811a1e0bf88d288af086c30b85a0851300d41c442879dc23b8c3438289050e115a4a2c24521151d36021874c92830b1416043018afa0c021e5c9f30796109c470893f91e61252260c4c119a6131249dcf87188631147ce847d11a11ebe49d8c448f4f3ec47d987af0f4d24ee07489a10d0124e657e865681f703ec3a6493586ae3112497cfa5072124a61a58eea8f9f1f3c3da4819807e206248ec5470d55245e781822c85bb180c22f82dc8ff7050c3fd4913988600fc46449119d3220f21c1c3830709243e2a38c48921b0ed43594137826e1a8a1cec0e10739242623b8e90920f0d8c46443919f7621521c1c3910705240e7758902878f0f1c10e437d98220df21cecc4306b60e72481cfa51dfe08047c74901968a340c5a445f18ab63fec2f848ff869a3b0247ec09505e91ece3d98b4291f737e4339823291f3095438b848491eb080c20848f3869a10ba313c62711df0c84476c48b062523ae262807b04390fe607483f891cb27041d487d10eed1e3e7dd88551fc501e603c8083038105460a8885482171e4c085878e8c13182439848e19d1e3a440fb816f02251b5e356857c8be31b5c2f846ad85921ab246fceff040123761a68ec11da91cbe621803d07760e222e2c5890fb50e1e1c38c4284fb080c2e2827d082116e662183570e5d0b7616e85b891b718d442a4387871631b41c348d9989216f40a185470afa1332398c62d0e61235e56a88d59892151c1d545f38ab61b4c2f985f086fb2d0c1be858907551f66287851102c91f1e3de87c70fb1234e10f8610818b031416584ba8e9f1f443a746b9989216f435c482b978a2f0c62b44ed89da315a3b0c1630ca31b9432846cf8ec20a9235fc47d1f09105662288730d2a2b0436743ab90563122040cacf181a2f7c35f4075814e02041cb80750ae210541d5857891a313e427d45ef97ca17ba467c12d02422bca305cbeb0c161db2466c0bd05221b7c18e48cb84de2bda464cc4308c20e122b2c56518910c6e224831b0ef914661d48518862b0f7418a48c79dc20a2477148c1933a2302402c46b100a227a462c0a302c9230e67083b28cf319e43ca84f48397265c0e544c9899231222f2cac10bc912360ea81670d121232460cb0715dd1b7605886dc917b26741a348a9913622a245bc7cb1612196a17bc0dd05ed139e58384e690df39f443740fb81f61d42459c47108aa1122458c89f0636056a31acf9d188a310c7c3847d0c6922b62358a9d088d22ae54e874c905b269441648a98dce1e1a289c513189121be20e886e91431a4c0c2489f88d62a74224489585ca0b02439c873188915ce36386e50ae518ee1c583890c76310a42cc33109162162437c34d0cc201020a8cf9d188a3e447d2815090cf2b0c0da466993fa19a2325c6c70c95094e129848e87ff0bcc0b183ff0d1e21ea129c253049d044e433886f02cd041e622810702261ed2254c1370951)) (q (ReplayFast.packedGroup 6 0x31242a385590ade077c0e981e303ba2d8c46a81430b7a0b740de84a3094207a4262803502c216e410a808d013a143413887d50cb5024e22f809280eb0fa403a41b192aa220c493407988c60bfc44f4075852a15f4343404f820a0df44928c43009e0414230803f16c601d4624854711920e0c03c81b080eb013c082837d16c601d462289a518861864606880912320e5c1b1836106ba0fd40e48c490a8a0a5456085a10bbe18b446543979886244c2a38c4880eb310c027810506fa3044230861916c60d5c3f980d300e90df6027810506fa0e5c5698ad10e310e5e4048c43007e11841ff437d820a310c4a7804f007e2d8c1be8c43129e013c01f846107050df662281b1120e23242c7807986ba0b4403c843686df3bac23f429f88f61fa207fc0ff09e906c6622806712b612da054cffd015106b61e38394815340443a28255090a029e38b900d1fde3fda027c1050e0e310c46b804e80f3311437b816b15820d4c349829c80cf256c20a404f9886041430b8079030e062c14f82af052a013c0d680a7020a310c03c804f035a062c0c38295055e0a7c30b880916c611d421a8c110dea0df44e5821b1886256c62488d90b7a05ac0d88066814f3114334843508e2185c0828c450cd210d4053821b129e0b7462487fb028602a20d8c76307f106b65b1895b0362310c0c58187052a185c157829f035a086c4048c4316c63044334894f075a31143978c490ff6050c2de8395098a019c00288b707a506b621a80a706ae17ac1cb846f08be253c10d8389035a312405487fa8363041c2b98620815316f4475404f80f2062c0c38295020a0abc30b8c4316c60fbc1b786d1020a02046218e6b036203244238de504561e0441e8ec510122d8c85386a112b619442f18c11009e188476684cf086a118c1d284b310ea3e7405440798c2e310c10d810510122d8c03c8915121624844a7867f075a0fbc164863b020e0e7462488d9028616f41f480df049220cc45688fc87df04144048c4312420eb44a78b63167e245430b8e6b036203244238de504561e0441e8ec5214e02043688883111a222c3208ecd099e1d2c2198101188a3e7405480dd100a1de436180eb02c6047c26f82910ec60fba054cf871cd606c4064851f108e37941158781107a3b14291852d0a5e310c23e85392032435483f847911a61ddc3c987e91fb20c7c7828319045a1aa47d48fbf00e23f9c2a4906b0aa23fbc2f840798c2e310c10d810516c601e420c810480f30b2431d895b0ae6188403c8c4301be038446c4079858202a41728c490286151c13e807905ba16e23dac0cd10f91de61ee81d68d172a8c62b436f8c2e1a844ad865118222ffc604836f0966118c1e78c4510361a54472436f8ece1d7c1b78a5f054918866228873096f1f443da443784360bbc21b44198102185c10d8c43059210645f68c4911aa050c2d084a3123a0a5220ccb630436185c16486a1123220243168c111886106406f80e111b1106625b84190c4118ee06e84ba8c43310c3fb83d30966118c03a460b80620922082c10503020bb415f45198b7a15f42d142bf85920afa270cc45134a14621ffcc4316c62cfc4a783630709056e164820f0579013e2f5804f103504160ad80d3020a0ffc1778621040617821ffc15b1886118406982d1020a2b3c5b186210572203c1ff8c0b00ea10661b18357103501d603a844887ff310c1d6890f12250f86316860a86f71b7c270420184062002033cc490286310c2a38357008e13141248067012a099c31d415b841e3bdc73581b10192147c4238de504561e0441e8ec50a46073c7c3852f1886185c0828acf17be3fbc23c8b63214e08046218617020a2b3c5ef8b63177a1b4442a8949127e1fdc18683570eee056c5fc8c0107fe0dec62180df01c223621bdc5e105e618b46248547100a136413b868906f60a3a100ceb705923afc2208f03045a1aa44a4834b11a624fc214892908fa3bfc29b82011f1e1064038853f0a820f8462182c90c2e203c15b80df01c223621f0c3e116c604144a48617159e2f7c55c87090d16310c06f80e111b11a2e2f082f30c5a1a2a1f0d0190eee3f647f38ffb20221d1412a83e1110a310a1f0c5e1056e0bcc0c3818b0c5a0a5421a8ac5074a18ac7ce860b07c113de37284f687c33b341f0437b90da0dea1ffcc4316c6041449f8bdf159e1fdc40780e90002268c6248aed0a8e1f2c420883f073a0f5c385877882b72d8c0828c431292185c5ef8acf10aa24fc18683570fee2ef45d9889302b62d8c0828bdf159e0c343fb880f01d2268c57687cb108220fc1eb870b05920ada0adcb3f02b6310c06f80e111b1056e2f0815b05e6047c31683fd07a60ffa0adcc431162056c03a43d787a621ec1eb4855977a302c5d98897112621e2135cc490b7609ac39e461f8b7a187a345c68b0c5d1e26164821b0c2e16f43fd87890436185c06f80e10afa16a412b85a3057a061c14a45e38faa1db42f147898bc20adc12b818703160a5422b46358afa16aa2ffca6309bd041662188d7020912561a68428820b310c08284950436310c082803f16c6034c30b84610ba21f6c2c48913070625321e7c357079d1256230861701a6086c3bf867b03160a5414b85eb12990c7606888cc820b04144a441cb88a60d2c24a41059f0e3bdc73581b10192147c4238de50456) (q (ReplayFast.packedGroup 6 0x31240a181088423310c01e86f082f71b040bd41098a8e08a2050c30509d1023e390843d088631241538acf18922a2c53e8a8f05fa1c845b189c3188a310c542843d08860d8c393808f17be2ecc10885bd01a6028438987950212055c39b832906821bec5768a4f15ee045c17541098f261fd4084829b07a50a9e2de85aa8537230c246425385360a9c129408f970e172c6248a8b14fa0bf43908b63138631146218a85087a110c21583630e4e034c06f821b0e26023c299833f0b96310c18b85b90c450cfe19f8bb9176a159419487370d3604ec2ae848f001212f43eb87430cad023e39380d30e261e5c3cc85cb188610f4215808f176a1fd4004872e811f311c36d8333011e1fd42e283c28e872bfc57a472f8bee1f6a19fcc4718861b6c04783330a660cfc03787830cd6099c1ca82df0282093a390c0df01c215f462446f18776162a17ec095087a10ac390820f01be038421e84430e5e1b1c37889c3188a0bf4624472f8a323122390cc490db6310a37dc34117be296217ec43d06c61d2c621816d0e6e0ca417e834117be0cda378c0df01c215f462446db988e0ccc1b246b385be24cc15d421792ba085a204c089040e092219cca4714921e32196c2c90672012a032c02700c908be021822e80df311c19686b300de10222c0cc470666160222ec61b08b9198e248861b06d6198a22ec36b0889021e623845d010e1012270cc4516c2138216ac2d516850cfe621853310250bf619f82fc875f080c16483ae82af080c0c9813b02ad0cde5698b63066d0f465b787e4859f31240b2832f059d0f2611988de835b09e413d81ad07920f440b2426584ca3122335cc43080a0e1404a874c8c4708d41e142d985b2093a1d3cc4902860e9a06cd07f20ea421c34c90a101b10b5668f8b40859b058416a869f0599112e75f84cf1db6188a14fc6d1153a1d4211dcac51572112a0aac165072a0552119c22b0a2e3a144888ec104660a7c11d409386fe024a0eec1dd212510de56086df14b50b6e04282da82f71b6c0bd42b58e6e083415a434d8596080c335423b8456145c742891108360d3421b8eb704760d2c23f46638a6a198a376cac508ea175a373c69b018900e61bc80388b4b256c2d242db82860b6a030c0610999127e23985db093d1a1e14a86868dbb0c642a046c9852222f40b34039872a00e40b2425f84b6097c127412f840a04ba1a7c9330ee5015602a834e8d6b0a2c3b0426988e6112201cc08b007105762ee815d04d11a762ee869c86f309e41bc409d813a424a350cab90ed51a1e23a882486f305041bc40b7816e0caa116ceeb04591a062a38c488cff248c4928b3e8cdb3efc038464585a6138a310c2c90c4118ee3d98b3e8c43050c0e0435b88ea037421a428998860d6c14445a38b7a083c2d146078f6a059a301cc451f3a11f449745ff852221b411245f1906e0a522f3c5c712c5178e52a8d0f14a5177e498864e89170e443a28fe30da63fdc845900d0915087e10f80c08b73172c5de85aa8b4f312424c85350755165610486f08b1f31144d28ac10d0115ce06187b4848f403412343258e6e0c922b7c2ed057d14fe4968750818f031c390452f92b62592296c7571f51147e0c683c68a1312d439044fb8d9a17fa254c1890951056e0c687c51906056a27cc7d50c7909065ef883a846308c412044f58f962bba1e5cf8718860e443228fb11f660f2c27c41018202059a260c86310ca315a242c3570e4111ee07c841a88e33efc1cf444f87ba1164227430b87ce0fa439b894685330a5414c424d87ba0c2a113c1810cd902462e08091049905de83a908721420e341988177044e23b4190909b213a0c0c834850888c7104c84f44379d6e3afc2148928884f3ff480841f99d1e07e474843cd892616f437641ad843a0f340d6427781a202f413b44198e1a22a21ffc9091d1d04de0c3813682273a3c0898e9087eb0a5421a4079953a01e21f7c0b5016220e2105c015001a082a1f0cad311161f1a1e3c20f0eb908f6296823c839f073c11e43ad8a5a14ba11cc1cf0a5d05de0bb8238846305dc118407180e214fa1d2c0711fd10e7e0388fe681930324423422d9e0a08b21cece9b107900960128c42825304a462343978f46181a09bc205026d0e0e50386fa86fb02cc36e43398d6a310a195c5dd0f710bfe3d48c4485c70bb419542dd84061b22139c4a30d0d09c630182e2842b152c16e41eb92d21d0a09ac135189102de05b80b306a5003e0c5800e8397072c21341e9898231220f1c21b0c2101f6042807c83bf2fac1f041dd90be42520e9c4f909f63f920e4c5bd0b45060e19c84da809f013c62188d680af0d8402b40a5811202920a9c6e70bcd02a686a80a8820b06042ca40578306015a04ecaff2129023660889c3167d013e027810510122d8c04e8b45167e054c604808d103620b44d2858903be078c6218b630ade15641ab839f070e117c22a8209043a09c413985df0baa1bac57b85b914a605240038224811b2d8c0828809013a2cfc30c8c0d168a162402781d303ba310c622856f0ab2312446a81bd05ba050c2de84a3094200d40f484c5052a05842dc8215011a169a04ec09d188a20b402781df03a6078c0ee8c4316c631242a388d50412050c2de81eb037a128c25084c5006a05840b583a90fa2196c3dc850f072a09c204ec04f1886) (ReplayFast.packedGroup 6 0x3eaa233c6a90a6103260648ec288530324762400b8192002a020c041085110be020842e883f0104760422b8456107a229c22b0a2d03e607c841e831f063c22944439116192a1a7c7f9069d030637b80c0855f0d64157439b8e32110a1bcc7f1129624ac493420d95b215aa102cad106f1031e1ab80c683130624106413b840a04ea111c4a304450b565ef82d48467283c27a40d7892608ca052c0d701490d965058364802b004400a417f88ce14da06dcc0902fd00be06d802e868302cc1a04153910e054a080c39b02011d0e55c86e31529073e2918743039d1d8607c85168ebb1ba45f587aa8eb323a4191443b865e10ea3a9c89911361a1a2c0cc4707ba160235bcacf0de9178e2ed821c8acb200c4ad8564814b0f7c052410f94c6043c2f1456b8fa21ada1bcc9c10d750ab606787d90ad503d615687d110a603d439841918a6a0644294411184120de207bc0f70221188e6248c43188e0ccc1ee86228d73128c35c406b865201aa3a6c3e102c5199e0c886668117008400c82cb072a022c1018486869327fc1a446e7841e13ba13ac68f12b6176207bc0f709c9075e009800d04ea075a35fc6150dcd031e23080c68b03311c23485808c97200c3db44b182c200d416640159892005419488d886cb228c3254089988e02241b2420d896221da060c20d018205821a7c8a512b60d3a32cc6590ea5035606a80a48d0b0a4431b437f9f3a311429885390d7e1aa2041c08306fe06e22d3c6850b4d1c9634a87248d0b07841cc465f901a273432f44658d0a1192091cc451386048a37dce7d095e1bea3a1c44b122d1d0638a88aa88d70b244a3443794c610da09ec46b0bd5017e09e805f049d1cbe437842e8ca324b449b8c568a97276432844eb934613aa17fcc45134a2dbc17f453785a618142a585b68a6314c429b86ff1f510f464d283d08e4f2dbc3ba441b8456106a392cac10f210fd602b83f486db0d8c1b645c596c620242e2472183de215a269c7ad11bd048e622846516d6048c26946f993fa1be21b6c36d0b1d1c5e608855c8df73a14488468798221d2c1a9855c88bb185422e83e70d0d1b861ab8c428ca72f7c5008bb28c9f0b941788c5487df0d641f745fb92a625a462b451d9d1e3a44435887118ad07065b5874080c72d8c329405f80be018c0e04321812a08ba01bcf9d0eae3ea4298851d06320e7c7fd854f0aa2156c80887450da6422c84f838d066208c447683212136421c8398717201a00dc7fb4583805631222b6c9330ad903de07b84d68adb1ffc327452f82ce17b437088e287271f2c297433d92ae17ea193cc4306ae116413a83270b061d641c98386865b1164486832c80ab3114133856d00aa0cf2191c6cd064511fe3cc8ab30f1500de7c7803688a7114c1a5847e880b2924523878a82ff2f944af8b5f10cd00de3018fe2805705fc25084a30e6d00966238c430666334c012803700561012025c3b50776012a378c3a90ca11b5e0a180268aff05043d2408d96c20232105c54719a6082c36b4567828620622aec80916c62cfa1f7c5330ab90dee2c48533168d0ace6218469007e15fa0bfc17f1886311c08442af8a66159c294422f8a7e20c210fc5330a2614a20bfc21f0102087c0a182b30de2037406f80e1055e0aac39282a1091e16f413f8249012a0c8c117837b02fe1cdc621832911b10dee4ad88090ae62d8c5008acf0c5a1b22117c0c1045d0c8e3c98a6306f5087e07082b3055e0aac19182b305561bc407082af043e0a540e44323891e0ba40e4825b105e0a5210fc2fd02da087c139882f0fae2d8c1f786b506a60c8a378c2b317da2f7c17446db8b960fca360c0e3019a03945f586c88d47280450281c88d1b1f0c6214065808e019209dc13b0d4504063d881008c733a447478ee11dc6231c4828476874f312419483a682b718540ad456397da2f7c2d0428f8d122174147449f85e2158c24f44f5940218e462344e3961213d216acbed0b52086a0ffc68d03fe138c4e682d48d1b2b444e58b4889c707fc1a987da83e3083c0f8426986ae09a21b9cacf16c62d1a16bc2d709c5027e0c5877e81332dac346406980d2026404f8c548447088c417402f86e600ba348c35f0505199e0b084a7105d19761ee8c4684db1bac374826c867b0cf40b2464796c607520e6c6f7039916fe2c482d50a6631222b5cb61048106165078ab5138a16fc0c28c0b152906166058acf0b7e310c4e2880d0ca20d7c2b589a5156a2d845a586470d220612328cacf0c332d8459f429d86ae0a72117c2950465061662184e513da06141de822e8b7f02d4059865c8b4b1e7c0ee4555859215522b8cbed0685159634a8b6f055914fe3aa84fb8086310a270c77d03c20e1224ecc47017a03441488a0109b9123e2de820f0821110e0b1868f0b7d0ebe16f8931056d0cb61d7832c8703186460a437798920ddc5a941e59886010c0f240938702024a129ccab04a510664fe887884670824333406f80de310a0c7c18f04650f260c783c88617332c18543418162138219fc7070b49054e501815282ef13ec62340d982ee036213bc0e304ed02065008080840f2d8c2b8412f893a04ba03ec20700f90c5e501841885fb280c32842eb843621a20fbc61306be113a00ec01d003207da153c023003e07da14dc7970a7d019625e8065038108a622b8c488213))))) (q (q (q (ReplayFast.packedGroup 6 0x224622838307be0a7406e8569959e31141068bdf01de15a43818958853b310c622869505390f7e62483de8c331c1c4ad85e6885f379421745e78dbe1e4c39243cb9f363e1c7c78fa506963b346228eb7079512b61a58ecd1d6e3794217881681f3144446840418f3a03e433080408113311c6248c430666151c24b84590112236433e84ac897b1a4c25e41c38fe222944538d0d123e10cc1be81c28b5b13f42a8871b0a0a158483986990f1915a66228695159e2dac1068bdf134a2b044ac84d51052201c1e941a9859206a2180c0df01c20c02122c2450ad216b42f345f9841604222a6c35f0ef10f7e1ee80d68113311c1ef808881b3158406c446388a61bea004cbdb00110e362018331a14e153216bc5b505ad090e8358fe31fee091c19884030486158427e84eb11a208c440b84bf11e60e3400e846283a741ac1dd860108261d1400e8019066223cc1c881d28be7429c1c645df938618620e9c81703a61c6a2dfc71f0749161e38f80708643091c190455f866213f41214331a0d60cc2167cc490a8e0b3a016c63100590cc6839833087771504300855107751536275909f04620e3425f4331a0d631242a685c7071a12fc11883310ac2161c181907e83e73e1c23341ab83e6403c0d54243a01a090a122c2450abd16b6122908c8b0f1b4c2af454d8da64232291cffd202514567fd854c8a173fec809400b8016148a275d0d50a2912fe86a850a833b0d4c0ce449194ba12fa11ac235188d0eae1d58c488887256c22143ef89220fba25ec71109d5125e35c8c48842712f46244041883e01020c4c213031104ee24b813a8447061c111441f8456107a0dacabf181225740da402d805a2442132c26518910a7622c83dd0ef208ec14e44f987ba1e42275c7fd0db1135e25182cc89632d8c27c43a58a621bfc1d2449586ba00fc2a383291191066e30b819a88d33b8c13f8ee08047008c01083ec817b02f406187768037038c07287768033006400d83ec88733e1c3d243bb8e8a0c8686a85f28567310c01f846906660acc65f87de855f17542d642a998221062141c29501ad066e2498622824f01d42d041178ac6294207cc4950f39021e10d863480e701cc04382fd188d01ce30b807281e73b3407940738e0e01ca077c9a516c22bdc08b81d880e71a54622807307ce0fa46248c430b0603ba01dcc4306ae0eec01d40bf9bf203e43f680be81df09cc25840bf8ec20b841c7863080e7310c6228087188e086c0398c490ac60d5c36889310506160c07785eb086a22b41a88ac50ea21b0c3ad80e7017e26744d1874d02cd021e30b808681ab246c4908b3e810f049c04389a516c20f7462184591582160c1fb84d71892310c03988490b061de41b0835d07ba086c4d28b610b76158c39e81d915ee045c09980d50bf1021e6218073010d049e6218073188a021e1ab86170b061de2039c84300e5010e368804280e71a3c608893110921c54493888b010e2234039879f188e0f7430b85be810f1bcc6248c450e2a310c42489311822049c2ef888d0fba185c3a58353055e310c3a5835309d6078437180010c2e086c1ab819703261a7c0cd82950b1216842b18ab90e8610643c585870552021c21c875b06410abe157855c8de72124498888f0e2a303c421892682af055c623463585da160c160440b95a21f721c7c8ff08f5049e44588110bbd01ce55a81270df101866248c470b76151c1998459081608d41ab806104ce01cc01e838e8c470f742dd872a8bfb16ec31a415798861164199823508161e0c379838681ab03542be815702c108d619985bb046916fe6238c4308b2304462485bb011a1cf42fe8c4315aa2b4c31183a90b7d1e967c787a48f53192c14b479f9892126462185330f3d1e9e4ff82048f3f0d7c3c540f391fe1e7a077c0f301dd1e9627a839e808700fc021874084cb128c13240ef81de1d52205cc47066616ec20547a38b063bda3d0cad5101e149459f46b18a8e310a20bc95b0d6102d605980b5082d042e140810b02cd12161ee845909091446766834b0a210c5630983148f3f3b543cec34b0f81153e7c88f9d02a23e947f183a51ffa153c11b847920211e462dd85aa89831a5c26042af89320aba0cec163033a1e820dacb5f17ca06d23c6c5c710b11e2e6218c49188e16ec22c86228f033e44216477f817202ec4ac43ab8a6a0eaa217c673085d1df646287ea82031a5408086b0804f14d401347778f4e310c23e8c4487db0fb462140718cda1bfc038477598860594133803a8df708ac37d8e6a8077118401d439f88e20e7c37fc6ff1f491b5e16486d68877310c1da843a8ee7310c1db83888eaf310c1da832f07111c6638385268d53256c3f8848c873b185424c852886eb2bbc271885a845708ac488839d0f3a106a167c375059d074e0e98ff6893b078424e464b86ae0d8c2c74087988e0ccc2dd80868adf2fb42ee8af68ad717542ed83b6807700ec2c54537892a1f041a545219bf219cc20e44ed830215ba260c05d109512fe53084c10bfd105e3528933082d0b8621484ce850b0a1417044bd897a32e425f4073902a0184039447b9d9a0d2c76a822c81f303e4488839d0f3a11ea0e7c521039d046e3e58af51606046408d865709d900b63b0802c873f3f041cf43a59f820e92038cfc100e114c67df83a48a2f1d5c29844f58eae) (ReplayFast.packedGroup 6 0xd4410882ce8053311c4b3845908e60f7a013ceb71bca118c75f84530192112c23d8f871f1e13d40018c4308fa00842578c491cfa009c001802100a600da013cef7004e144421683910052310c1ab8fe31fb2259c22c847307bd00a61d2906b2032000c75b8de508c63afc22980c9089611ec005823d0a2e3e1c7c784f5005211e483f8c4306ae008425790a7189239f421387450806035c83f906b2032000c75b8de508c63afc22980c9089611ec005823d0a2e3e1c7c784f5005211e42a48551084e1d14201856117be28041048c490b7a429c4d28fef1fee1c6c83985c7210e216484d8437068a09ec20840d7806e3bdc01385111fde24ec7fb83711fb2259c22c847307bd00de5b18acf20fe280423c800318860d5c7c3901900421fd46f284531d6e0324231844b00163afc23d823d214e41ac60689330e0e160c3bc8fef1fb200dc8499095116e2c1c4ad833f0cf212345c682910d9a1bb418d405397be2b3c077820d16c628043fa8c0d12661c1c10b81c30a9610cc1bc817b01fe1daa013c0890401008e606834f067e229c1544021804e310c624814305922474011401f85de080c00f802100a632643be4027804e31240a18e6b214e41ac001907f01f23bdc10182c9020616f42bf804707da08046fc80a51fb2311c7c386731fde283c6058e7d1bca106c75b84631d7e114c064844b08f6002c11e851706963b34001847901ae3e4427a802907060c747ce815112760ffc2988fe509fe08fc300854f048e06ac20180d88207151c62140f9804e2d8c5ef8acf141e312400188090e2a17142de82c90412187c04a80a5188e2a744ad831d10ea18b435040d79d6e144418e83fe814b310c62482090afe050c02382670666102414488d8804f37947358eb708c63afc22980c9089611ec005823d0a2e000c0138ef7040237e42568f9109ea00a40528c4318920b240a1891d004502f616482030926035c09b830a814b3bdc1008df918863fbc83f86730592080c80c8c49028639ac1a58ecd214e41ac0018eb71cfa379423e85bd091e011c13f809b188e3f6423c8323073e15041a283ff0c0215442ad81d10915026e2fc8c48804f009c62182c91892050c48e8022804f303440490191892050c6f284531d6e0324231844b00163afc23d823d214e41ac001907f0dc20dcc6218f870b123fbc10182c9012e311c7ec84790b7a0054247804704fe026c16485830a8e08245b585bd0d5a009c160862105e60b8c23b87070bcd026e01b83230689025e1018c430b9a0cb2044cde50a4101ee624820b021100a6336807108fa13ca006c2030051000e001800d18921e2202fc8f30cc210ba017c58300530b2430840199bf219cc397400d9012310c0068003189216f462280890cd212944d28499041213bc5f683370c2616ac1f483e70bb61a8c337831506be2dac09a814303220eac3e984e300f6081c0f0806d0af2081404d86a500ce00a43eb825b04be0764460824b05be2ccc04b801902f900a610a814306be184c10485bd0312199c25a802f11660e5416c8c54801b310c62287270c2e311400180890cd2379485380a517fe00343f0891900bd003680c8f9b1d6e118c75f84530192112c23d8ecd1daa0d2c3e0852d001608f40f98c450b0e3fbc0da8b6b08f239f4006841b1cd61a544ad87bb06822b0429587b10bfe00a2052cc4900060f3400a82090b7a31142c182c9014a062c01340a589760b0417987070aca105202fcc450d2a0d04560856507f60a2c27b4035889e0f7405283610bf900a639c83fa804f26940c386f7052a05ac2b1873d066e10ca006d06b0a8215447cd8f871f1e3e9462483cd20fe0d2c7668eb7079616fc05481d31fca02f431280f8800b312429981bb006a13ec013835f074e0f1402f8047049e09240b28095000a0cbc1e984c5077e00a2001cacf189200340018c450b7a080c16481430d6223d40238c43072a0ab435740ff881e083412086f10ca605243638bb517721a2c07d4019820603fc2f4400d801a311400c8b6b12b61c1c0aa8107189231145b586950f761c1c606868305be1ac462481430b7a080c19f8c49008e15fc62183e50c1905562b4800d9886055462480150926037430b82c9026e0a0c00681e282ab31140448a01159e2dac0ed8241134a2f7c3e58ac104dd04ee5b7863e8183186c0d080e1062101060cf813a8033185c77b8eb71bca118c75f8e7d0ce6006402086731dee3adc6f284631d7e39f42578537083a37e410040419cd6106c02082011bf1006614e8fd91bca114c75b80c908c6112c77b8917039e07cc18c8089018212a418182011bf2406473e8673083a006462481430592310c2a386ab0047124c09b8282803310e46228b6b214e41ac6248f9b095e3e1c0aa8fe3048a00644b0836506260ea4183401998920b2475b8511040623440118019072a1fea183cb6b0fea208c4108306860708042b441559f363e1c7c78fa518861fd46228b6b07960e444b08fb11f66008c00c88230dde0f54430801f028214040aa4245860613fc29187451fde11e428a84fd0e3614148398551048912a6622838301110dc683f906b18923fbc23c85150b590306624862301ba15a429a818d01be0384253861b095203041b885290a260ca462146238c36080c0d443df834a310c2e6833311ea06b41c3429d8c2e)) (q (ReplayFast.packedGroup 6 0x2f7c2b840c999120c02004cac30011030624a8c42815327f43f7400f801e0a5422240a58eca191204dc28b0d4a1e1a04bce8f1d2207e41f8409586ba0d8415a402186ae1154010409381be075a047c4e109b9021e33a85d2805b00b42314083934e0dd2027cecd1bca37e420f804e80f7107c76a406f96c62f7c3e5806f15d901c644188e70f9a0cf2029cc47044a014a037c30d13460e5a036c12b02420d1a032cbeb0faa2554297405f81d2182202dc18d0a6a144c1ce405390561362028c1870615013e76a84d28093184c62a83a10091012e327894118a9012622d82d30b6d011e2d882ae808b0b240c08086806f2ae42eb403597ca315a00ac36b002900a6562847501ed001e19d800703b900361e98b030051000e0018c4909da003430b40318652126c10f402b85da0302014c93907a5009e30b800c803f184c24c85aa803b06041ab805b01c2190a006c02b0209000e0018616800b04943f3801c8007000c006801f0009008e36f830e803f0dac6248535012d0016002800d1892311c00180190b7a126410786a305aa007c6248788804311bc224401f9012160c4ad828f0e0e191c364836b0a4e1bb403c8c428033312424c83ab026a01b429a81430b7a083c0c682c900c90016001800d000a310c62483ef033e06841414015833e068422e4005959e00145b187f5188e312400a832304fe123a00acc4714022f7c3fb8005002a160c101800d091a0bcc1104015801a000c6218359000a1fd45b1820317be311c50087f703521c1c4ad848d0e321bb403c4005801a31240018663001a312429a800306d600140c682c904060ae415f886901be0384253852903f6144c6218c4901be0384253827d02860ca400a873708de094c2e4864e802b312406f80e1094e0bc429a818d02860b240dd86d704fa080c1948093065e1cdc33383e304a6014402285c9009205ca002c00d1892005456a895b0e0e050c4048b630a4a2f7c2de862d18860b2400240158032000c6248809001a0dac5b1801512b61c1c29a8143188e2b3c5ef85730b7a18b426682190522078400e81670dda05dc191889f04fe0a84155824e803b267440384e6803328046234015801a056c164818d0b0612ea006c00d003a31243c4400d801a00740018c43002a1c1c4aa8c4907ba006400f86ed12cd007e5b18955101216f410483090e7a077a00cc955041e3044624833316c601ec2b6889b0ea607fc0b486f50b12125c1354015801a311c18b801d18920c2400f8c49003a00341848c470032310c00a401f96c6255440487d510a62fac3b686e9038e1c1c06d847f0e1e0d4c3ae8609028e23c447b865118ae2ffc341401993fa2fac5b1831712aa20240e382a9063a0d4c07a401580060d5c104844507ce0fa401740138c5a03d414586c8801b312400e8b630006310c006809b0fea08246218013066616f412684f907ba0d5c22c83010bb6175456a84510fb611bc2c4838b07720b0c2bf804a80270d5c1808778801b3adc6f284631d7e114c064844b08f6002c11e834b1d9a3b54006801906de145c7c38f8f09ea01c4624801d0612429c6238fd9073e1e2483584790a923fbc30082371f0e3e3c621907f12b61c1c2b98015203219a455c86030bae3f8c18f8012802b152483f83bb01520c7c7f1861911b5004e7fb8320801b000c621800d003e311a006c00d18920074184801318862d8c06e820905de1acc62485bd028600543c482c9005e3044124816b012a07fc4138740801b000c621835701ba11141f383e90019004e62180231886026c75b8de508c63afc00190a7003a114c064844b08f6310c7c3800b047a119c73e8e6b083611e40108fd9063227f423c8b63188631242a38015028611f47c382090b7a429c8358eb70f120d5c10a8c110cd23fbc7ce85410fc611c43008237004e1e8c17782c9091e18442aa8249008e15fc009816b0062099c28484570b56158c22a85e30f421d2c19b89a70346020c02740279f3a41fc7c38ecd1daa0d2c624879d11b6090c7f186251fee1444123893b0abd008e04d8c4680430054624814308fa08242de8eb7203200d41ab8fd9063200843d182c90c22182c222402198923fbc2a0907f1d9a3b54835879d0f4a3e3c1dd80a9212642547f1850f160e0e4447085110859007e06e8484803b0074624848f04fe096412e82231886080c00a87370bc222743ae401d9d6e37942318ebf1d9a3b541a580210f823bdc0018c4906de00643d182c90976061c0c5801f091e09e413d85bd040630344048c430a8e0054052802f188e05ac23a801d159e2f7c5b186b70aba1a1c1b183370fa2269c173895b0981007e14a86e1088900666f28018803b3adc6f284631d7e3b3476a834b00421f0477b836f1886008c7668c491d6e39f46f28e6b0286151c20d88f300be00741538df9003e0594067832f0b7a1312010c021004e310c0148c4918161fd45678b63035e0dec1b18c43188e0ccc10485bd07ba11643c18a7d152201bc11a866b072a059416f814104a100a601080270052008c62480bc805300840138a0f0fea2b3c5ef8b63035e2d8c54e82090fea2a440478a850a4e1fdc24682f319c21acc1d986790c5d009e624800318860d5c0148c49004e02f462480270b7a124c500800318860d5c01087f512662f7c5b1870712b619e40ea86c902de) (q (ReplayFast.packedGroup 6 0x252410d85630b7207ac57684a1094600344d18737105203a40ad85e105da1cc2004cc430436311c54e89fd1892151c3688009019a1fdc0918a5f00da158c1ab84df094610940f085f08013311c4fe831d15722a744a4821b16c61b441e98167053e196409c88290d120b7c07e81a9033a1b142dc40078012001c56a81431891001e7ec80bd188e25247f784791cd63794229822b085219cc6fc80d900163bdc48b823d000e3e1c23386dd154a2a8c004901920fe086c0138a05140627fc074812b0f4a18043a282551892158c092906b0806158407c8231097e040c8499095013a2c1400285fb07a60f5c202868f00ed009e7ec80bd188e25247f784791cd63794229822b085219cc6fc80d900163bdc48b823d000e3e1c23386dd154a1dec5518009203241fc3688c43189200f473589490ce62d8c77b804f004e1f540a9875912c22fac3b6805e807b1e94300874504aa049401e8bc320d6100c2b080f9046212fc0819093212a027458385fb0ae60f5c2098695188a0d5c108403d9886151c623907f20d6100c2b080f9046212fc0819093212a02745828b0707a617ec2b985d908260a4434a803d188a0d5c047414384360b240e4818705d104ae735867316c63bdc02784ed0eb225840ef4125a0fe030c068831f20d60492003cc470436001c502812b0e7a16f4624412b988e001c5028009017a25247f790191cd63794229822b085219cc6fc80d900163bdc48b823d08f241fc10d8fd9188631242d085db0baa04ac2dc906b0942128c39b815b0bc210d42b982ed04c62b1473e817d1d9a013c2eb847d0bd6008428b831f08be025c36e80f68257086c6238007140a02f40048d191892158c621854716c61b441f981e1025622dc0a181e882571f9c4ff8a0301d225245b186d107a61d4432c894303ce2644240851b182e04ac3448671067201da095c16703ca1b7c075830f167e2b0c1c040f7839615447c387810ab61e943c7860101ed01de19b828a800f311c10d8c49000e2b5403b85b9051a0b240c340779886195446b40079886086c05e8c47129240647f780091892151c23c8b630da23f6477b80070186034407288b70f960c7c32d906b01be2f1403b83e907ce1bdc095906b01ca03440618e6b1bca114c11584290ce637e406c800b122e08f483f8be512d203bc1bf86dd0aa2156c07c8231097e040c20187450c0210e402788b90dd20502095c00d025501de80c8e6b1bca114c11584290ce6311c4a48df901b2002c77b8917047a11e405e907f04363f6462185a10b720cac25084a3188a3e741bf873708fa1b742f0855105da39f47c3819e800f310c10d80bd188e31242a386d120d6001c148829309be172c0f0826500ee1fdc2b182c90615061e1f383e90dee086c18582bd04c2088a09cc3e707d21bdc6218547025501b662386d105220a4c26f85cb00ee0b54036412b8ea21a3416f81390615037e62185470caa050c0f440778da20f4c0b3875111760c8a003cc43043602f47358c47129240647f780091892151c6f28453045610a43398df901b2002c77b8917047a11e483f86d11fb21e542b980fb0cb20bcc4b0896902b63e1c16f894309f60af402780df01c2119c0c386f70f4a15f436e82950cfa0ca430085b90b5615442d08389070a1d1426c85b50bb601dc2018a5d000e0422004c0bd188e2d8c567800914022f7c3fb81ab15462a94095806f0f962034347865b16062bf408c8c5712a6215a095cc431dee3f6405e8c4708f239ac4a490191fde2b3c5ef8a010fee06ac5518aa51f0e31242a3877b0ad20d5c5de906b035e3794229822b085219cc6fc80d90016245c11e84670dba1544621856908fa002483f86250ae625844a98ecd009e07743d2855b0c021d1420181030256426c314871b1fee1e3c31987811f3a072c39688451cf906be14881670c5e18dc0b78ac503c211342cd858d078506ae6238bbd14022b3c186894904362d8c62186651892151c0d488b7028607a20d4cc4716c61b441e982930ea21964344857305be19c407e82f302b6089c15e80df101e1bdc428800106d1068e2a3821b044e060413981b7064a025438e419f88a608ac21480d9122e1f8c238831f0226156c1e480f90c6608c43c784bf1fee040c28586d4833b0adc407817683232814145813d0fa20bd440f885283131da4152417782b61784176884e82bb31145608176826f311c62284cb0d2a2b0409b878502ba05f65b18c45096e105205ec0bd189105ee5de8acf061a302c3298893083105de622869516c6056c2f082ed0f5d0106020828303420fba0b5c95b0fba16120aec6eb02a902962cc80a481ef40643a28fef01ed04de0ad80df01c212ac09b829882b70bcc4ad85e082ab086c176815c80b3114c0168429099e3b3402c807b071e18e41164151927a19e207fc5dd0b2a1de4049873e814f4064053894481ef100c7fb81030e3603dc3148231213603fa0a0c5ed02ce1f24471412b81ee03fc11841258ab60e32090c7e308e2180411b855b01f208c425f810308061d1412390191fee30443c78ef7120504262b08330820f180407c87450462100c25f8103a13e17ca07fd0a711dd03e685384ea81ef429c21040d9883e110206bc8ff088100be101802e80cb220c0324027804e13b200bc70f033900460088017064d01c65f58070819f) (ReplayFast.packedGroup 6 0x379422982e10852002c1d685390dba001c5ff870701b63b3404086d109660a6c3cc85a500a6057c28e838f11ba11a4090406f8aca0ea2034c0070b06185c00983eb1892310c383895b188e0bf41b1880900de01e4562806915aa0d4c0b480ed010e2fb403a862b0ae61cec3b54087800e311c04082e880d30d8c62380070b06310c0378079158a2a94551801307d61c1c4ad857301b620245b18931168e01a45f685dd0c5e046c3e581490cb501a600385830c2e086c030801307d631245b18c4310120dec1b18c4700de01e4562877b04d22a9455183e707d200844ad870701b6020404382ed0d3e18d403480730bb20be435e8082810f001c62380810e0e256c2b98c4300260fac62482fd088624c434183e910122d8c2de88b90dce15f40b486ad02c6017c08f86848107100432d8355001901a6176821b0926055434e85a90dd601a418782a502ea298432b40139886001c10d806108fa37942298df90ce600b4214800b05c21c1c4ad8573188e0bf404084791fb23fbc4048b630c2e160c80c8931027a1b0c2e18f8701d60c7c1d683531892115c2b185dd20fe004c039906b01063e7429c86dd0aa2156c07c8231097e040c20187450c0211c43f180bf1cd6207c38080868107269419b83a880df001c62382fd0e0e1b0c075835309661e64368829b12b615cc06d880916c624c42218683168e058c145811f0732137c0ac88b5115e20ac248829102921f2c2684061988e0bf4383808116c6185c622834112b22694560869506a60f843e884d5112204cc09b865a804b003432d4005916e00140b34007800e13b2008cb63188626941d487e50a8e1efa003cc43002225441ab8617000e0f7422c802502fe086c624833308ae03242ea85db0bc20b941db8386804b252400887091572008c6058c43000e283c22c86b717be05ec567895104360f7430b8357189201842a3819b004a01bc3fb815b0c0d004630b80071886004404183570e161164223809307b61bdc16482b881071c2c6218459188a163c1ee83f70c2d004630b80071892020c0038c4308b20d5c04981a50666086c1ee85bb0af61ccc2c88357012611641c380110ad61bdc1754083843625240cd817d0ad203240ad40238f26008a03bc30d12b1013e1b08746807b41fc090402798921db424989a317d6310c2a386bb00c6078428184c88037310c54e877b0c2e0f3a004c7211095001e30b8c470da2001c49e80090e121c2c38287030fea086c5b1815b0bc2057417681d5051e0a4401381910035009e0ad87f50bc20bb41478b6303aa0a440bb83f9103e0d2417a8be517ae2a8c552830480371dbc0c44009988e001c3fa821b16c6310c624801b153a27f4004805f05da01da00dcc43188e001c624854702a21fd405e821b16c6006c06887cb00be0bb4113818104e6068c04a85e103660c9421183290942136c2b1808303d1006e05e8007188e25246218c4920d63fbc80c8f871dee379422986731bf200b4214800b0472054449e87f5095e11e483f821b16c61b447ec803d1402281450189ff0ac6013c3bd80270346038c00d899d1cfa0c7c19b808902c6035c1be81c7122e3e741bf80f3087218cc36e86010f1e15443a280a7021100f605e8007188e25246218c4920d63fbc80c8f871dee379422986731bf200b4214800b0472054449e84af08f241fc5b186d11fb200243bd81a31cfa022406b891708ce1b742a8803d004d021e62381510da21c4c2938087140a158c027408787a61e5c3cc8c47052224f45b186d10d920a4c09484df17ca2f5c5e2812d0cae17dc0504077834610ac2f0405f876633840ea404f94062d8c3688713010e0f4c14583530fa218f201ec0e30d820c7c36480f30ab62f7c01ac7a5020d009e3bd8c430a8e0f4c0b3853f02de1b7c1878ac5158231141ab82110eae08bc03c816506521cdc0a682228013311c0a88291127a1b442e987130a4e0a4c26f881f104e1e643cb83d302521b245e28bc3025a13a401a4007988e11e405e907f043619cc5b18fd91dee37942298c431cd625241158df9085203640058917047a001c38187050e161c241a9815d02b6178480c8fef08fa0bb473e800901860344072860f00de1f2c1e4865b20d6145c08c86dd109a154434a8f9d1f0e067a004c0bd188e2524003821b0e16056c62187030e0a05742f082ed18920d5c384802106a633cc5b18009140228144ff828b015216842b185eb01d20fe43e88ac50baa2bd422f80f510a6069c3b4863d0c9e0c8c278811d028e07f4283887f11020f0458540099886001c384821b0e161c0c382815d0042178417282f11dee02f4735894902b60bb46248009004e04f41f483e708d5009e7f787030e0a0d4c3848df916c6311c368906b004e00f4148804f09be233c4c387ce809f311c0b388bf0645009e73e8c43188e11f480c8de508a608ac214867301b2002c48b823d08f241fc5b18fd9050209dc1498113004d00f673e8c43188e11f480c8de508a608ac214867301b2002c48b823d08f241fc5b18fd90c4a009e34483c907f2145c3b686dd1d9a03da004c54721264254206833b0a1a0292003cc47000e02f4004817b18922b540a14009988e27f410d8a9d157231245b186d10012030c07288b70f96196c06f8bc5004e10f409c815b0bde0032013cbc516c6196c4fe831d1572)))) (q (q (ReplayFast.packedGroup 6 0x163c4a880251291003e10d800109321854623817b0cde127c38489fd153a310c1ac86d1031a016c0fd800f03c200442e585b909be1d94218843d14ca0ebc14f879b02e60b4c0bc4013800204bc0cc861b00560ad400080311885004605580af015a0bac2c1804a801f311c4fe85a6801b184c10d82eb008e0122003c0510b2d00060018007101200040038c111892310c007888b111a1d2c008835700260ccc2dd8459001a04fc5b1863a8027003c0038001111622341548c468023001c44680011822311455a85df05fe0d4a007c001000e304438a89310d0500366218547126200340218384801b19740ab400b8e0e31142b28066800300041ee8617000e160c62184590bd61de41b1858e8013102c06a4001800e000400487071886160c30b8c47140a10d4562888312aa002c40489310362311c4ff8d19140a0c5c5f586d118860d8c59788ad0d8603ec075828b002e0f840a28c4900ca267425880630926140c09686db0425002e005835b00a9002e5f5857300461ba4353899d028100260038707000e311c00083170faa2554368880916c6185c2c18c430016003400783570036111425986c307d20f9c62484fb00221a7c166816d002602d407386810012189a008c007001620244aa87630be9003e0038c470002002c00688090faa25545b18c43188a003c0088693097a228442b84fb03de1a040c081bc80270d4c013816280232694003831717d6185c2c18c4306a624040ec86490b1231242498503099207843d3801702c61ef40b6802907e9003e4aa88090d2a17d2006cc4700ae002e5f587d5110625542b980710d8214ba000c007188e02043688b630c2e160c4988c430436004c030805306ae00840008a050152111409e85eb158a11cc25986c301f6117c01180db0f321e5c27d800b05da003405a868103020b041628c4908ae17542b581ed00961dcc0df8559001d00365018a0501022d8c145835307c21bf40b38bff189226741aa800c8017379422980530c2e310c1ab8c47000228142228df90ce600b4214800b05c2001c5b1801300c21b444988583027a03ec0548ac500460c7c2f5845f096611cc010821b1d9a020423c8fd91fde406473e8011016a3e1c73583ad00b2119c36e8c4920d6115c2a885dd0baa41fc04b855b031e00d2008c95b140627fc68c8a0516c60a2c1fc83e10eb6059c624899d022d003e2638488801b15bc22b40018002001c30b85830209000600680011886014c1ab80070026185c007844507d20f9c017400f816202cc0038b6300c2311c368880904ea036c4ad839b0f2a1e643cb868f07261cd43dd810b00da20ac56a814f12010036003805316c6004c0308c4701022b4435d89870aba240462481e118122ffc2c48c4306ae311c320800d106a1f2c03a865a80030074621805306ae001c5b1801300c2086c62380810da2160c498806900e6312400780bb0172000456886bb130e151c0f0864100ba115c1f480870ef60042007c053000e2d8c0098061188e00f400d800f0ebe12ca01ec007036a311c5b1895b05fa0f4456086950d6a0d4c20b86bd07c224043cc83d7029620ac098401d9f3a310c029847d000e2d8c009806104363b34623808108f23f647f788090c2e24c46f284530fba0074003805316c6004c0308c470036003c3af84b2803b37e403c867312b60bf42ce86b5005a15cc1a98f870fa20ec421482e112021d3c624906b028a002c2c48e6b075a00740c08127017e01ec29c85750bba1b741438413007901e600387dd188e1b444048b631262256c17e859d0d6a0fe42b9835317fe0f843e889010e9e0a441b3814f06ee2d5c24181e50eaa0cd43674073800e311c5b1801300c2014c62183571012312403c8ad10d76261c2ae854703c22464039801b0d8613ec1c483bd07a101e60378c4680e72b04080400f8fba310c1ab809b001d01be2b286b480d3030c06680fb00362242030c7110e1a0d4c33f4055988a26940408b630c2e160c6218a05086a2b14272869300a901765f685dd021e03bc0b340538b1e004e0038c4700a6004a02bc053188d003e30b8c4302da003a02aca0505162b4c3e8832b0451014e177836304360204368880916c6185c2c1893118861c1c4ad82fd004a014c23a801b088a01743f784b30d8603ec1f483e70f361d9c3af876309f603ac08682a5059a0d4c051829102da05c43e583a900aa215c08c865a80a7310c622834112b20d4c3e8832b1892015c093402585fa256c38383630da2202430b8583126201bc622847500361fbc25980fb0ece1d7c3b182a50e760a42009c00716c6036c383895b00260fac0348bff165e3e1c0308bed0bba1fdc029807307ae17643e5802480c301a4597800717fe160c10d8061002631241f383e918861c1c4ad80db06c6311c0408b6301120bb403a80730bb21e643cb808700f22b1404182f88113001c7c38c49188e020402986170611021e62186c30b7a13ec26b84ee80eb185c1844053800e311c17e806f1f3a41fc73e80890b0602041b1870712b6086c03086171886004c1f5906b00d22ffc23e85731bca37e4339802d01b63f647f7805320323fbc23c8c4308fa379422982e10852002c1d685390dba154455180790dda0c7c2ad80f9046212fc08184030e8a180423887e3071e183c28e8bd70d91014e62384791fb2) (ReplayFast.packedGroup 5 0xdac5f68009002e005400c8707003e1c1c6248001000e083c24c86170c3a17742d180d304662fb400b801500321bb400d401f887e00dc00d401d8562095c04887290016311c078823b0c5d003e622877f0d2a2b0417d85dd0dca08340b18185001d006e5b18acf0fee1aa200bc00105b90056179895b0561002600080091891004e40787f1078d00260038009011500466218007059615142b382db031603040b04009988600440048617018e3114230807d069a16f410780dd0e7a0fdc38b8677009e1462008cc4308c2001c2de8111001201f430b80c506be1afc0d083a30a6601aa004c3e707d21bdc30b80c4800b00dc376844880070b2c37b85668003000c000800918860d7c6248005002500260008613008a0012003c61700120f74623800701020b441f383e90dee034c10d82c105e2004400e8577101200546218461007e0d5c62482710b16151c1db89130cde128c2be84c301961aac0e286970d95002600a80d3001217ac2308c4280133124138801f188e001c00a82d101a615dc62180c108c200fc1ab854708a2162c23784730772020410d84570baa006c025818d0dee002403f8017027e07d40dc401f802a0acc624401d92b6001e6248007002a0b44069821b0cf60c2c2e785a1003709c46218461007e0d5c2b5858a800f005400d8c47177a034c168821b05760bc42e78233000e310c230803f06ae1b446248271018200ec2c58547076e07341da856b1226023c2d7804d00fe059453284b90509006e1598c48802f310c230803f06ae202a00ac01707ba311c2bb8015188a163c4e089c700dd005e62280d3080e163a003c59f000d005662280d30436027c33d8295080e163a008c2c71129003e3488c4280132d8c60887230b660024446865f0d1e003c0ff40098e462d8c60885b302d6272c004400f903a1eea006c46d0a86181416b400b8fea2d8c02f4005800a002c000800d000205ec3cf400d862a3122005c00512a2003c6244005801a0014000800b093e186c621835f189216f41a18499003e17541f383e90d3607ec10182150286004462a858300410036621800106be186c04982030b8207dc2a683dd01fe160c0708749074615a424f800c80173114000861b0406163c4e0800b07fa1f4405b83431891002e0008c47002e002c30d817d05e60882002cc470102000430d80050e161f12002c00118922b3c6238081177a1b4430d820316c6310c00d801500820004624849917be0eac24e8001044204d417985730009006e5008bbd00020c342c7807706822ce444982a2802b186c00a82f6801b310c4b3846f07ba310c000835f0a7606342a9800c802f)) (q (ReplayFast.packedGroup 4 0x27f42f5401384ce00ca006c001000a185c0698015000600243ff800f00160a3c14887390022310a002cc430002001c62485bd0c2e083c00280d305da155c0c98197052a1cf4088808b000600243ff82cb08c2003432587a908a20234622801308e611bc3ba80850876121c29e821c8023118400b4009800231242de820f0021000e00080070006083c1658c4306ae312401d85bd0a8e10ec01c40039886000430b80d305620bcc0f8820f0ba2002462281c1104604543eb86951892003c230800d00320f9c1f583e900062b0404c82fb0bca0a4417881950dca1b7c1368a4d0c9a06b42328363075200cc0b682968033000400481f1188a1a545b580d3041e185c2e882b105e6101c00c82fb0dbe164a00ccac5157610d200bcac1126a1dc2009c26708c21dd4019832f02c215f40c1400f8002310c2c08c48800b001400080d30012185c00a85730e0e147a002c001000e034c00486171892006400b80150026003c1ee83e707d60fa4623869b078e1c1c00d836b019e2d8c02f86c907b2001200dc3c707ba311c1f58015188a186434a80cf02761b22007c6170012000406980151892126410785a30c3a003c0008007041e312424c86170c3a2fb42d180170b7a006416580d30466007462484990c2e0004003820f0c3a17742d180d30466) (q (ReplayFast.packedGroup 1 0x1ffc147800f0022185c0008007189216f4088808b041e158c16a83e90afa0db46218461002500460088c42802f31142b2895880231184008862f07d6) (ReplayFast.packedGroup 0 0x340028003002e000400480050016185c06980150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080100000008000a0000000000800000840000008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080100000008000a0000000000800000840000008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080100000008000a0000000000800000840000008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 86, 91, 115, 157, 159, 175, 204, 215, 228, 231, 235] 0x8900080100000008000a0000000000800000840000008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

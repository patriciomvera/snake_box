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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cc2178ca910cfe2d0434042ef962a0f1216ac71314050b4e064812c85a307dc11f41c7838e2a52167c82d152d034e06980ed02750b363ab8b510eb10b2e1e18a9c859319745a0865a858f0f1c54e4295852a2a6a162c2db05aa04aa161ca950dba1d5a160c1410d761c3c35b42bf84922bf412142bd874a0e8409842b985722ab40f581cd0eb10ae60e881f10eb107060e08a94855f22fc5b088c2855b22a451288ba854f103428742a18a6e140a148c92505210a7e54e83dd078a0a6e1ac835b02550a5608a88fb052324a409d428f8a72140a146c8731366262a145c8d711b204b2144c503050b0d541a9812a822b2a6c47b811511f50a0e28e879e85030d141a0812a84ff2a74170820484f33d447b041ad835a364a139c1ad1b2109c60d68d8e84db06b46c6426b835a362a0a7c14f1949099e0a78ca284c7053c6504261829e327a12dc14f193905ae0b58c9684b305ac64a425582d6324a127c16b192108d60b58c8e82db05b463c422582da31da111c16d18e908860b68c72843f05b4638421d801631a210dc187182508660c38c10842b061c6074213830e3032108c17117e105f60be8be0841f05f45ef418183022f4a0d0c18117a105965e181a102ca2ed2106c1a117610486544812080af2a3402b420b87be2a72103c88d134108161ea83c483f30d3c09541dd8dae1d7a0e4c7630d821d120dec69b0d3a2aba0d9c84515290116022812a835f36944478da6835b361c0008d88835706f454a418995261d145968742830728944d5417b97d22fac0bcc60b152d05b6636814118dd05ae6458c8d0dcd055663d8ae718f9054e6538ca902a305ac0bb8a930e162a520a7cc99028a326a04dcc5918ae2b84616400b8016314c620400b8356026c0c38c15030a301c0c18bf702fa2f9c0a9815102aa05b40bc814f00163d7c7ae8b768017002c5c2414f829e2e4a0bcc179173905b60b68baa82ab05545dd415182a22f2a0a9c17b17b1026e0c3818502e205f40c08c29185630646098c03180a2fec5f98be117a606240b2815317662ed45d78ba301362e820c4cbc3177e06220d5c187030a05c461e8c3f185a068c6128c13180a2fc45f48acb17d5068e6168c1715ae30620d0c1a1173e04f45d041a182a62e8a0c4c6731521061e6048143181506160b8818317e905c60c2818702e205940a98bc5178e2efc5d98bb5175e2e8c04c8ba0830f06045ea418582fa2f8a0c1c183030205ec5eb418382fa2f920c0cbcd00062f3a0becbdb027e2f720bdc15102e22f220a8c15502a22ee20aac16d02aa2ea20b6c17902da2e6a0bcc17902f63d747ad8b7482f7002c5c14179829e2e420b8c15102ca2eda0a8c15502a22e9a0aac16d02aa2e620b6c16d02e23d6c7ac8b7282e3002c5c0416d829e2e3a0b2c15102a62e920a8c15502a22e5a0aac15502ca3d647ab8b7082cb002c5bf4155829e2e320a9c151172a054c0aa8f551ea62db20aac00b16f5054e0a78b8882a305440a98f571eaa2dba0a9c00b16f905465c5814f951a2e1a005ca8916f100260048b2b001505360048b290015052e0048b27001505260048b250015051e0048b1d0015001e0048b03001500160028abf000d05160028abd000d050e0028abb000d000e0028ab9000d00060008ab7000505060008ab5000504fe0008ab3000504f60008ab1000504ee5478a8b155504c65468a89155104b65458a8f154d04ae5448a8d154904a6540800a824b29ec005412392b2002a08fc8a1000d046e44f80068233227400341159136001a089c899000d043e44b8006821b2254003410b9126001a084c891000d041e434800282072194001410190c2000a07fc85f000503f642d800281f7216400140f990ae000a07bc851001503d637f800681e71bf400340f18df6001a077c6f9000d03b637b800681d71bd400340e98de6001a073c6f1000d0396377800681c31bb400340df8d6a000a06dc6b100050366319800681a718c400340d18c5e001a067c62b000d03363138006819717dc00140c98bea000a05ec5f3000502ee2f78002817317ac00340b78bd2001a05ac5e7000d02ce2f280068163178c00340af8bc2001a056c5df000d02ae2ee80068153176c00340a78bb2001a052c5ab0005028e2d4800281431694001409f8b46000a04ec5a10005026e2cf8002813316740014095800e166c0024093800e1664002408f800e165c002408d800e16540024089800e164c0024087800e164400240858006163c000408380061634000407f8006162c000407b8006162400040798006161c00040778006161400040758012160c00540738afe0022038c57d001101be2bd800880db15dc004406b8aa20022034c54f0011019e2a6800880cb152400440638a8e0022030c4f90011017e27b800880bb1014004405b859a001202ac2c50009014e1478000809f0a2c000404d85060022025c2810011012613f8008808f05340024045821a0002021c10b000100fe0848000806b041c0004033815e0012017c0a9000900b60518004805701d4000402980e60002013c06d0009009602f8004804700bc0004021805a000200fc029000100760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x414c840f052515e609f8081067e01f22aec14102de04d4088431d92aa0d1a18cc13f06310ade18e8a90840707dc1014183856a0adc0c141c983922a4a13bc3a304ed00b6019802d072d12b632f8b370cc911e61208af10489055e54b87a716721e920a6c3db029a12b42ae8578825f051423c812f039604740ab450d8c0e050c3f8893b0c69141e551850d15fa141a2bec75b1529142e2858aa28a07140c551457b8a1a2a8a2bbc7a3152d15d63d08a96800f001c42a45738ebe2a522b8c74715250db61b68a9a8ac300044354149829229120a5c14b14e5155e00288a28aab05342bc43cd879a2a721e5c3cb1539154e1e48a9c8aa3050c31a454f91f22a6a2a6c0010525152e47d8a9a8a93000c2f64147828e257a2a3c14102210dd61ba8a9a86e70dcc54d4545828a1c022a1c13f00f900c609e80308a8305140ab44fb829213ea0dfc1bf152906760ce8a92832f065c549419383262a4a0ccc1991525066e0cd8a928a7f050435b4287800e0a1a29ec73d152514ee3a28a928a671cfc549452d829a29f2293c009150914963cf8a968a0b141455145238d0a2a42290c13f0bf1147e3448a908a3b19fc548451b8d0e2a42284c681152114063418a90844700242c04181844606046308c5718b21a545484181830231021c9ce490726392a0cac195152513fe41186090cc113e666e876b19bd077654a876303b9127e24f8bc0830306046254485890a3c9227bc4851e4505ee0bd8bec88fb11f45fe44f583a61ddc54a44f3952e181c27644ef8eb22a52276ca970fba1e8a275ceff14523c02193cdf7064e37e2274cd310fc234ca273ca970fb61b043d344e3952e1f6c3d380e10fa51386724892b1c95133e6b683a31ad5132669f8d311a662bfa261c937155d0f0e54e83c315aa0f3225ec5cf152111665068458896f2a6c19c83d506e907160e28a9489670ce41e444af87922c2c1e144ab945a0fdc4fd44a7924e248c55743e991b60a861508aa287a32a741e883e90799128e26a815f09410fe6387871502590e8e4248a90873f0944120422584a2090410ec20103fe04aa10cc3f91522084630e867e83472a5437083a0830f1c8c392812c830b04f42d641718e3e1c64096416d952e1e9c5a587a282d71afc3cf41558db21f6c3e7414f87460e7c556400b82aa08940a7816b02fa32240b682190422002c0b88185030e31a463581a3043a306462c864917d508765f88c05043a306462c8bfb0cd22a4210ecc13180230446138c391882313a108c2111842087404d8c348433087404d8219187231440058c6a844b054c6594155998e33141128cb502aa32da112c17d190a0964133821582a632c20bec225042a0604628817d043230ea10acc670302312c620418182fa30dc61a81a302ca30720bec1650422308a0b2c2150946129c0be8181093e0592253c17b17dd128e23e8bfe893f2a445de85cf177d123e6bc80071af512366d980051b69122e6e08dc305ca2a72244ca911d0625547424487890e3bd45088ef6890f2a4c77a84bb1ded121679084051e3d120e7a0814d1e85086e7a480091e9508661088c27043611f40c28c0284230864241817b0421120e23e8c0089031b1c3cf447f825e072c0e2447d97f20d545fd447b98ae316435486a3027511de6f88e051c0e37dc6fc8deb161e378a23aca9b06760a5c1ba44738276050c09842e985620ba414944718dae1d72237c4050a19116e00082dd08b511b64688aae88d722ec46285c308aa04ec4648aae88ab231c22a445b85320a4a22cca0316ca27f222bc6030f510f7e3d28a9687170f7c1ea838b0cc11156466813a88a72834500440b8816111a227c6390b6216b2226ca910802112631b8639025903e654d86050c7223e407c812c85872a5451682c3089a2224224444d87ee22ea224c2c30259111e45482fe888b2a5c05c813b01d603c43d040e5952a1d6c07280b9027503664c68b5d131d033e54880cf01b21a02221c8f5153511063ce8a9683e307c455640e5952a0e84072875a88730ccc1958130886f2a5442286db074110d654a8a91108a0e8417886d50c2204ea218c091026110be7248e4b06ce24f454d41f9869607e2216c9fd16ae2812215c5091545109654981690962065a20bc96712d204b220ac7411525102e1ee8a9c88130d7454e4407952a03840758758880b294c54b440195221a0c06683ff8d1e04ea1fdc3dd0416198a1fbc8a5114e04b21f9c0bf018604aa1f6c429084e04aa1f5c4a7095e2ab21e3c95515210f1654d88fb16ba23f2066ca910d06033433f43bf91ee2a6a1dec6a50d4e2aba1ddc9b5136226bc4d9813b0d3e1a8455743b99db226dc76d43a5927224fc09d43a18eae2a521c9c931125e04ea1c6c96d12d604b21c5c60515350e266718cf8870b2cc4344438391fe2a6a191c40d0645070654a81c715d607021c0c9a516c226a21b8cf0902923c2a1b7caf904810dae13282d086cf39241d38e4a86c71b0c4c74357867a14221aac61f15210d3e70d8e3086933a440a38e92866b3cac19a4347953a0d341e14345883a140a19bcb130a150bce1798f34866b0bcc7994329936226bc55743238a321432190c685165e1a1a0e1ca9508c211740e1420384062a5c18fc7db0fa90c764aa85cd05e10c6631b85f886271b0c09d42ff878a2a72179cf2f0296) (ReplayFast.packedGroup 6 0x19b22f9caa3153a031c1ee86870aa60bfc281846b0d562a8c1a682e305ba17ca355c5351522299454b8a250c66183409d8883118a047c4d589608d4f11ac45f86a58b9a2a42319c7db0c651a8e3638a928d43153410e40ef81de0f7a34fc13b05222204490469d8fbe2aba34dce411cad1a660468087015a039234bcd95054a365a344c0af014e1422343ca9d018e0f7417f82e305ba0872342c3d905fd1a0e29980b10a751a062ec8eab0cf619fe75e867d9da23b8233dc59109120bcc27b8215066a099a33bc0ad016e1422338c7dd027519be3ee855085db0bb4173821c8cdb2a742a98b0d05fd19a66878d248ccf171451688c08cb3171451688be8caf2a444a78a910c3a173428e45218bfa148232aca9d018e0f642a94651931203bc4c84245847e2bbc122464f95221a343098522897f12fc250464d8d1e034a324c609105a19721c5c7090e420e7c54942038daa080a068c52501a20f7a062c3dd0d1a0e2a060c0c1018a04aa152c875054a2a6a31ac4b1007a0bf2319c6d90fa518c60fb81da8c5f072c13e462d9526065c572819c8c5721cc4c3462994a22a5a313ca951462068a312c3550a39188e437887d0ac1188645d88bf0216039230fc6050d1a198218fc6d9063d186e362813a8233263c08c89888c2b1b142ba460f90421c4c40e460d8c221f742f3c7d5169e1f420edc0c70bcd07560ea81db0579182e4d985fb936a04ea2fcc2970a9917de15a854c86470c8c55145f5823a066a01ac03f006a140a2f9caa30a72140c2f8c1fd03f604aa2f4c0390bd117be0e581cf057917b621184210255064e0c98aed032917ae0e581cf026117a615184b505f9179e132825102b6092a2f2ca930076073c0cc44598e2611622f1c6430a41178644385608b2b041c08089a08b1f395c72c83671c7a387c714426d9d4a39e4136458d9c9e398a2c5c26b1c7d16267128e3e8b0f389471c45859bfa384a2c1c1af1bcd16066e98de6891f374c6f6448b891e122a2bfcd371a95133e69b8d50893f03e4690448d9a163482243cd0b1a4d08d611a8cf8817f02fc66a448599763352241c0bf199d11ce65d8cce889b100c2c78e50880709ac2c68e3a84d709ac2c58e2684d7093c2c48e14849f083c2678dfe841f06bc2468de8835f06bc107824f04d636720d7c1af1ba9083e199820f0b0e358a199c3330b0a3532199c25b0b0634e212dc0f90b02348a07cc0f90afe343207cc235093e33ea067c093011e033c54884010c6e113408080f8846b054c12d8ce482a702fc11a8cd0817f087c0a98cbc80fb04fc05f808103ea01f213ec33311962354195847284f709f413d4059880601620b2c1650b2906860b28c470342121c62f421f82ca087c2418c4886e30dc424245918b2212122efced71dcd177676a8ee68bb73b5c77245d99daa3b922ebcead1d8517567568ec08ba739bc13945d19c8e39722e7ce451cb916f67238e5a8b77391472d45b99c3638ca2dbce1d1c6116b66f98e088b5737d470445a99be6382a2d3cdf51c1516961318dde835b355c0d645a39ab206b22d0cd2f1a85167e6968d428b3b34bc6a2459b9a02345a2cccd031a31002e0058cf08b2f002c6774595988e087a0b2c59502ca307a2cacc1b1865086e79c821a84cf3cdc10d42599e723cf210acf371e7905f60be8cd8841b05f466b400b82fa002c66d4181841a32fa0bec595042a099c12c818102fa321a2cac20d1985164e1068cc084373cec10d42f39e5a0bca242cf1b090913de78b84f686e33bcc1b845919de20dc223eceef08f91226776847c84e73a0413942719cfe09c21a4ce7d06921224745434986923a622c7ce370b1b388c2c5ce110b1337ec267cde5091b06bc6e842639b46098a130cda104c109566cf82548917366c12741af84d6122c2468d99035e36a2246c48d1b6d122e2458dc4835b35a40d642219ace0882109cd650425123e6b0820e84d7161c135848f1abe133c6b7448f891e35f22c3cd490b0b34d42c1cd1f0b0334242bfccf7093f338412dcccd046b054c65c421f98ba06820a9c48702a6096c11a8c7f18b6087a0a9c1531955121e6228483983630ba0bdcbaf02f509e65d6817a843709e410d84831e8d086e10d8f4e84f309e424384831e89121e10d8f4c86e30dc478384871df90dc61b88f1088fb11f478284871df511f61b88f0e84e709cc2448e8e84e70d2474e427184e21224746427186923a6a136c26d09123a22136c3491d2d098e131826d035e36c2136c48d1b7d098e2458dcc84c3098413181af1b5d098e2468dbc84c3122c6e5425584aa09840d78dac84c312346dd425589163722127c24f04aa06bc6d54255891a36e2127c48b1b8d06b60d6824f099e35da127c48f1b0908861398221099e35d2110c48f1b05084e1388213099e35ca109c48f1b01083e136820f099e35c2107c48f1afd083610682630302320c12a420d82a632ba0d0c1a104c2093c1108c808343054c656417b842611f40bd820f0342083424f44c38d962a5a236ce75041639ca235c955152111563ec87dd0fbe1f6c23588830276170c45f845508d90a265518535051110be7248e4b085e130a238ca950ec611c2208c7af0f5a26821e4ca9d07aa12ca1e3c3c9078d0ba600082e88223050420881170221113e1ee838a877b04f422743bb935e26c41de83ba8527))) (q (ReplayFast.packedGroup 6 0x95a42ec5af03090b0603f80790f060b0242dc5d30ba90cc66e78dd6865b0cb41988aac90b3054c11a83890d6e33223e8ce5306931f4473383488f27198459686628dd31d9c37447918f261e44096485781e604ea3bdc79b15211d5e7578eb91da6177c2c882f30eae0cd427b877b0911215641e8a908a5b292c29643319bee0cc46fc4853882e21c42b0432d9bf20cb46fb48519bee2c3c6fc458d8b1a09b2427caa30a0a2c5c285484d8b9a22fa365c5931996334c3658a948ad315a454e4207911a0ab20ceca93033a2b140cd4167944a081a0b1c16302ce04aa424c6c7141a262241fcb5b0881016e02d8130904b346c2748d251a7519fe3e4867e88ff11fc54a44c99a82132468d8d249027091c569823e86430c8454847078b961c1c2d881848cef1b3c33b813a902334c43db8d3283db2a4c128819683d307a40f68aac901739ac7688271100f1f2475e48058c0a04ea401c4c3130d1ffe41e87ca8ff726ac5a689a48ff3208c54b47f79046182432e47f5952612c43f747f193162d244c8400380060ec409847ef807a06523f5c88b0ac10b4e26181988147028c08182d28fcf378c7018dcf0b011f9655181f7051d07be66e8cdf03ce07bc09843ff8d1a0ffa023c195008e065a3acca910a022cec28d46ed8b9a140219dc33b056a17e2299ca930d8e2834299467b8c7a19822a7c03902ce06520a2c14502750e0e54d83830a9d13ae2758ed30bbe1dec33d446d89d611b43ac8e071c323804376418184f2332c54a8a93196e1adc0c08cd319cd1a06275846d0eb21a023f1c4eb0cf5174e23685d284db1d64236826c869311b41a4459384f2164a245c697091506be13c869702f606bc6f642558d2e0952130c69704c1169634b85a4841b09e410647d784f2060205fc17b04f202fa0bec27902f909ae0bd869704f209ac71c420f84f21a5c0bd820e8b0705ec13c86970b05127e13c817b093d096e13c817b04b5100e0bd869704f2100a127c17b04f21a5c1278e12890705ec13c8482866709e40bd8332846b09e40bd823482a709e40bd8152843f09e40bd821e813709e40bd809a81f309e40bd80f91a4d166e005859a8b33002c2cc458b84f21a5c0bd858a8b2313ac2c8437189d60dc223ec4eb08f9122627584888baf1d642eb45d58eb21752138c46d04e109ce2368e7104e51f463ac8ea88f931d647554137826e151a3d2c8230f4909261238adf04911f0654984b5032a00f402082c88f7b281c5058aae8f772a4404685c108011ede3f987ef02751ece54b87810f5b1f740b647ab8276182c44189a68f4f2a4c128816903291e96420871d103915c65498571169210523d1c1bf15e6071a3d0cdf704fa37e21d9c5cd146222ea1d5c3ab07662ab23cec2dd05c604aa259ca9d07b212ca257c4af15391e6e62c869518ad1e3e60b863d18311b2654d8e2106ce1b223c6ca9d0ad609fa3c3c1750eff0994123477b9dc20ee23bcc17b04f2054c1c4823509f2332a3bbca9504ca04e40e24773807a12d40cf477185e613dc19a87568ed71f345ad87ca82cb20f43c981648ebf1e1c54b475d953a0b843aac3dd05df0bbc163459790e22622005c2790b2e1d74664875b0eaa002a3aec20d00151d6e35b8cb48eb33a7c4b78ea084f331ec2618c7c82f71d640bd85b504f11d665498279008205ea3abcf3f04351d560c0817c8ea705a43a8c4cb09411a8e27c8cb684af095c35185248d0b2a7406386848193032405e851c8e972a8c29a83228beb072c2fa474787ce0f3a3a2c9d513a626aa37ac6f513511d0e15d83ef07390b06096838d0dbe0b0205ac0ab016a1422342c685153902a629180a90a391d060bc860906e51cfe59a865e8a43185c290473d8d221a4c557473995221a34308851e8e6f2a6c43a8609077d0e0e59b83828e671c3459a86148e532a4409d85c308011c9e54a8a2d0b9a05c4310471b95221a3430885228e2b133425047118c2e0c62387c3ef145a1a9a30aca970fb61852386ca970fb61b141ef470b911a26b2382c69110561992381ca2d0b9a22ea380c16715251bfe419882d0486056c54940ed8a4a03b42bb42b3856615321f2c3e5128a2a6a37eca910b861bea32dc039006102de05b80b30cb51bee548861d05e10b361668a948df3222409646f781ce13ba37ac10f13411bce29485110a1d1bc61f783c28ddf170c54846ed9c2e1a067178e410d011bae30e87d68dd31d8c09d46e585c60b740f946e390da1582368c61702e1078666e81e119bd1b3e69887e31a651b3627c8ccb08e51b2e6738ce90d6e32d423946c99c5238f472941a1952e15d45a3857682cb185c3e5409b82ca026c0d046a384a21a8c54b46bd9bae37aa35dccdd0ef2337a35bccdd03a6337a35ace49076e392a359ceb91d9915ce2b98a948d63085413346af99ba1dd466f46ad9a0e343a33bcd310fca34ca1d2ce49074a392a26ec5cd152907d626e8a9483e707cc0fa812a8be733743b78cde81cb2a7406385f301ca1a1c55140e581ca0f7433640e5811a021c54e80c707ba154c17f846b055e19dc54880b9015a02cc30b82ad144a2224072825704a22a4c1fc84151419039623c8241152a1c8407245738dc2289c0d180ab0ae50abe23582af0b862a42340c5d10b1e174c73585d504e21a02355c35507291a763ec869c8be72a7406385f307ba) (q (ReplayFast.packedGroup 6 0x1f6c3c08823092212645128521107a277c0c3881d13ea29dc53a845511062cc44a588c111921a72504caa30a2214a42bd41a3953a125c24a84990922128c54a871d144a20ec0d18aa3069a0fbc1748a971412191c1a34a098f020b2c4368a910282171c290812c93832a5c3048a51070627024f7c5c7118527b61f2898293cf045406949e58dae26d44aa46718fb619c24efc609104618ec1ff866509fe276e04b89d787ca0bf24eac1170a8d01ee452807b1112020a327ca910c76253c327872893a30f7431a49cf937e0d443c7820f0b0a1664127477183ae0dc43b849cd83e6076a4e5c0c71539200e261898b16d6200a3f7c8f9141a1fbc54949c9937e1e3c24183890eb608d22beca950b9a28b42be44cf899e084a1fec3fd044516664288de283af3c9c5328f2883ab26fc67f8598829f34ac26440f583aa075c0a740ef81ea03ba4e3c63b1521270e4ba87998a6a299445040d38f3213fc32e80af01a5058639081611529270629280d30aed26fe679875f19e926f65518519068614124ddca9d018e0f7417f49b995460d3429c8975954625d428149359ca624d23fdc7fb1521267e4208a90932b12ec4ca47fb8b9a1fea4cec8071da12666049808d0c15265e04b82fc932b12d44c3c9b313210cfe2bf848a812f16d40208a9280fb025c19f807c9307010432e47f193661fc21cdc39b15a20e723fdc46b07de28c444187fb023e22f2342ca9d0ace1a124bdc4090595054e3c78a9118821e6c0a9421f843e1e3e3c78a9086af14e41ab497790ea37ba4bacb1f08550d861b0839c92bf1e243c5812c92bb2a742b188e4843f087c04d879b1885256e30e892092b32a741e68adf079515762f6855c92af1c8c29f4955934e2d8c4d4494d8cc619843c980411066065244fc3d3113d05161d88939028910e66fb84391bf1252670284771bee37e442b8dd7119620444a2c2131a76353a49ecdf712771e8c6fc49378d3a1f5249ac3491d7124c6261819486230c541888300925f1234495c57f0916249e24785a091a713b4469403386da00cc1ba42138f92084a245c7c9091508863e482208b471f242d141ad8f9206b2107c7c9041d160e3e48582849f1f241274925953604c415e829d06e5248e36283fe828b0514098491f8fb604ec3ee45df9d8a098c76885df0fc60ee4770491d953a0d0c1ea84469237099411f49198a26145c47845558a2e1552486c8450dc218443b5467f911e0ac41d9402f873a00bc1ca45b79bae37c423b85a71c3216dc71685bb1c82216c72b85d910ee19fc3f147a7952600f43d340858c76208c40e407f810a01fc54a85cd1185242e4b488688d5b34fc26484e90d59241e2b48a9d069a15ea3dbc7b7152d1df666e877d19bd215e6fb88d51bf114ee34188570a75195e32b88451521240e4d08b69134520164028a9a9203001409d46e98dd21b1c0c448ff8c321472402c805052923f62e3889a87072a6c492838291f7182c44289aa8ec71b043ed87630a8923e625d8a0d152523de44b8b2d0c3d1f3e52c87df0f9d1f266ae88331ab505f63e4817d11ea334a0bec17d19d523d666e8cdf19962bdc66443519c1e0d44706462b94a21f743ed860b0c5604ea479c8451521191654988210a65190e3218645025923c60e881cd155923b655787df149215da474c21d107e151a472ca9d06720fbc44e48e3996e12145498ce719d21adc664847286df031c128836e8d4b2a541d186a50af90dbe1b782428a97082c2a5489d953a0b5c44e48e194ba149a469c0ed0275234653285351341230e54a8171074122fe54a85cd113522e641e863b0a4522b67298e5509c238d42c340ab952616cc05548a9944e1ba4384876091472a5451382cc91431b8451389a0906f01040c24571952220dc348851e86a30d4454e438390e60e0a055c0ab0ae10ef603d83bc8e0f0fdc383489f87b62ab244ec3d50799226e54a884503452266063875c912f181434686628df72a444a786fa83bf00fc43641d783ae077c15e43bd87f20ef22d0ce01064e1f9a2cec5a10b3a34c46998d2915fe346a44ac56507da140a317c83f0a32141a2ebca9118821e3c04d45d58d8e2a4c26186c50c5e06622e9c5d30bad09ce13985d684ab09cc2ea421384260952106c20d19d51f260be8cec8baf1f242eb42638f923afa130c2610d2e098c6f0489384c2377243ac2611bb509c6736827090db0354436463d8c7a2a420faca3903e920ce4198a968c8f191c548486b811221aa437c41710e9214e00a886e8107020c42947a58c761e92433c08310cd17d62fa8a928f7702243dd47338e662a5a37fc8230dfd1c064118833105a1c0412146a787de1a9a157c3ef055d1a1e57e868687171c741c546318c7620d434885008bc7159c318441f8f1618042f142c1810a0b0219dc2df083e0cea3d1c8cb087223540a2440f8f462a521a5c40f06960ad422d48918ad2101421544858b261212445c329077620ac3304887929e2a4243ecaa307da141243dc0d705fd21e655185650a0921de735827090eb04b40b886db0f0621a2437c5ed056521b606b812a90d7182c362898a90d31afc29f486780f6235c445885290c72a54431870290cb2a8c2b3842a863317fc18c4863910e1c9a430c3a30489217e160812c907f106420d812a905f2a5c41f852484af2a5c41786c7107e) (ReplayFast.packedGroup 6 0x125424884990936067c174821c861f227c556830500ba0f3a0a6c243029a097c14dcaad113e1d1a143c49709361264248849500f62a5c00489d1007200c417e830107ca0f6c1658071050e12640048497059601c4551807b092a126c0db82bf049a28242db4287850e28242db4287849a090c1d1804b1522065c32487310e5615f20cfc03900620c3c180400980122a720c1c58d02f604761b38e1e820b223c4d38b4f030503763ee87db0d3a232409d40658f6a1ec44d0400989320194004811d0986118c114822f15462a5c30481ff033e1254248849b092e035c436829b0a9a0ba418580dd07ca0f341c38507087903762698a9715221534551814d0c7a18242608a0905521cec0e680dd105a065c01d80410262198c08282870fc215d452840dd952e18240b680dd0cc10c2e24c84950a9a223c548863d092e289454a88f30b9a1ce42fb88bf0dc227e44f884ef11821e644d3811f08de111215cc59b0b3e06b42d2821f0b2605f44fa8d131a5234fc6a9822110ea378c6f785a70b722724246857f09161f9c5098e2f1c8217442c7887704e6093c7158e3d1ca60d242ec826309ed03763f08695050d00260048a9c80eb172c41b406581ba18d2004c491092a2a8c2318a97045208bc31e81f703fe067c24c849b092e28944e880d710da1dcc548829b00021534032814d00ea182424884990936125c512800900e2134c1e68a9507ca21142e686e10d2e253445184ef11861a4c22684f50c2e20c449b40758f9201d418583e50d2e073454a88450b9a0ae4370430b911e124454b8a510932126c24b8a25060a0bf41e6830b008211ac225882d033607ac0e68a95108a1c0c4fc857c88972a5c304816d0a4a12b43f0864d0d2a0a1c46581cd09ba22f20a6c515029901965518511089601942834463892e01ec231849b048220cc54b86090922125424c878f0a16094c122804900e60e7c2db8301060a01041f282c91521118e0cf8aa300f6125424c849b092e289454e80d7152216d4126824704be012c54a85df022e21b414d854d0a06223c23186e114ca26844f888be8bbf2a5403d849b092e091c1d18491152e29440cd86090e1220b4292872f0af916d654e863d154612542488499092e177c12985b500de0d344ba45b590662a5c30486b1098616d2358ca9d152e18242128aa30a160d3402f45df80f62a7406b8aa3092a124424c849b092e091c03986b1022e21b414d854d0a0a177c28885150f911ac603d849b092e091c0398a9d092a126431e8aa30922142c54b8773113e0c143588515069a017a358c497092a213a27bced11d723b8476683711dba0bcc23e86b1066b13dc19a419f954601ec24a84910932126c24b8a250ebe067c08b8a970c121e3c54e886d00020d642a68a910a0a140c288851500de177c3e487cd049a09223e6c3a304be2a543c187850dc227bc09647c9953a017c44f83048bbf125c4478a91154628942608a95138627c445f405f953a017c2ef478f8986090441985b5952e20bc528419f8ebe2a8c03d84950922126424d8497144a2a5c304850b109e145454e89d1069a26e4281806f14ca2d6c3c78a9d13a218f454887730e76093412383a304be012c54a819b033e1b8441685b5059a1f3433584ac8f1f091412082ff009220cc54883e50b6e0b2404b83008ee71824030805f060a10941f288330d2f1dcc0cd819f0b6a19222dbc05f0b6d177e44f8aad00ba0f32285caa30a22112c032850a8b6f2a7444f8aad00ba0b1a2c1c5110a2a2ab2226c1950fea260a1a8c9bf0f1e30b45488c410f36160a0ebc35103ae16da13cc1d70bbd09b64df878f10b105ee1a8878f137e1f24136869702f609e42268e628eaf075c3ab44eb83ae13aa236c35103ae11b23bcc9bf0f1e1de2340c1d70d011f8e0eb87e28b0b0d442c241af937e1e3c3e481ae8b730d442dc434f86a20d3a05fc78f017d09ae1a8878f137e1f24135420f8f1e26fc107449f8f1e26fc24f425b8f1e26fc12d440386a226fc3c787c90805093e3c78351137e093a241c78f09050cce3c789bf066508d63c789bf0469026e3c7809a871326fc1c440f9937e1e3c07c459b937e166a005c9bf0016340468c458b86a226fc3c787c90b150bce0eb82f2866b075c19a4a1386a2385a4fac9bf19fd27b64df8cfc8ea30d4470c473b953a227c55683e70799038e04b873b032901ee2488499093601ec030805f152e208c3048a510f02149426186c70332066c0718a1713da0c12212c30507ca27444c1830080f7285c24a8a970c122a8c03d8409092e1e04411816d0ea228243ef87e10fb62a4424c8491153a27444ed8409092e1e043048823144a277c41e89f514321a5454e84910932125c04b82fd0602232c5098a950e3a1e94387857d14ee29d44bd87310e7a08b427a842494330b241f28305079a232c23588c51105285e31d8a9094270f4c1ed84d311e2227c12f8a1293eb27e44fa881c942b02bc32e4a13849a0a1a4edc82309fe276c25647518922125454b8609154601ec20484970f02208c0b68499093628942518751152a1c743ed87dd10761b842b9813b153a0fbc4bd863d103a08e44f5850314ca1bd2508ca91107a0ffc507c3850a4514861c686df1341068e4a785c9117501ee24c807b03462a5c41186090f0205b454e89d10a4218ec54845219522)))) (q (q (ReplayFast.packedGroup 6 0x7fc2f080390cb606540238197097a130c0908025024e016402b427d892e125424c85e100be125c54b8609053629442768411152a124424c8a250a2209f435382ca889b258437086b1089a1b2c41982cf04860e8c37a821d0a9a04144d9830f05951bd654a86e1152e294401c865b032a065c25e84c309de15d414687750ce11b2e4b08a9714a21ccc30484910936289429284ed09861b1c3d587a7142a2532358c3e505fd1a8638c86db1215178655185350bee172e10e85028a23126424d8511097a196a208c05f07f6125c5518a9714a2182414d84950922126424d8a250e2a258403185cb07461bfc292816d09861b1c208888f045e1a822e5c0090922126424d849712c2017c551829b152e294439985cb10660b3c37f81a51522066c18e84c3051a1c422e5ca25092e1264248849500be2a8c14d83fb09361c5454b8a5100c6258439986090a4a130c363822f043a153408289b3061e0b2a117c0390cb6069c0cc40638a0a140c031822e8b6b125424b87e48ae7126424b805f15460fbc1a3444d8c120e7c12282410a060e8c4198a650fa616d432e86f5015e19c21fdcaa3069a0fea207c3f705710fee14d805f0922126424d849707f62a5c3048a511046149426186c704560bfc1f2844c87f7017c14d8aa3092a126424b85050a06101454b87331046103c38e883b103a27ac165853514ca1fec1fd440f80be125424884990936125c5128a950e2a2584532872b07f70b2c42a830f88d61c42185c4830e5d0a6e551834d12c22a5c14d8a950ebe2a8c02f8495092e28942818781048a1e643c286e10746222443785cb11850ba61f282c6857321c44b385e0855321c42f0429b95460d3454b8491092a126424d84970ebe017c282850300c61e04117c4d30982090403d8253061d017e02f834d1545017e0048a9714a2182402f863d092a124424c849b092e2894551822f01ae2a443c788f30c2a0aa4114821d03fe0ba42a6829b061617340d489610dc2183408287ab13661eec34788a908d6065c1fd83cc85532a5c3048a510f1e18544798a91018e18f424a84970a061dbc52886090922126451289610dc218342328a650dea1f4c3e5813b07fe185c2b985b502e227843cb8596845f3c545518009152e29443048d0500be18f424a84910932126c24b8a25152a332c38a84d50d6e3b146f1820d12c227d4689876f0c2a031c06b8239045e08740fb8a911882175c6a38dcf0a9a346c3cd86cb111e34a408282a913da1ab44d98d0f1aa60ffc6928825044216d46a78875105620c41098def1292375c3a88deb081e2a5c304863d0b6a20b465b8831105626bc6e78c2d09d20ee46828eaf14c2297471a842f1cbe0ae2207c9a10dce1dcc3ac84bd0b861ac4207478f892a125c3f24787910a26cc4d5477392a6252c194476f8922125424c849b092e1c544b08a9714a2182431e8a250a06299434b872b018e2a441ff85b51066208c4158831105a091c1d181a50e22066c59889531296130c28f83290aea1ec44d447478d6a04c41d8ce490762392a397c3890d4609b2293c9510a4d1cae046809303191c4638d87288def023439446b1831a050c2f540039c92392c35a800307491a5e044808f031917fe2ff87108d2b20cc123467f90e6261a2b0c8711112158231ac383100916fe43883be821f043c231457d8ede1dd409d405f8ebe125424b805f080a213a2a3c5c702590abe46a82ae871f024c04783ff0a3e2cc438d405f80be182454b4387967a147a1c0c889118106e62df818710ba04b20c6c60b13560e0444186d90275017e5518a9700be06e4551875f092a125c1a6818c83730d344b08495092e28943af8503152a2a442e688f30dc21e1453288a11112230a0d8c3f70af9063655185350a05017e6828a9715221e6c551875f00123abc24a84910932126c24b87151d8a0ee431a867f07ca0c1417e8dcf069a13546f185d70b2605f44fa8d13018e30b462080bf0d6e339c4f68d0f029e351c6a9822110ea37bc72f825f09a63c54282850312b2018c02f8253048e1e1c0d881b91a36209466584e91a4a353c1c38379071e2524109854d1c9238d43a88dd710da37ac2a382b9031a32da33fc49709361d7c12f80090922125424c871512c2134c2608a91018e2a8c31e834d0ebe141428180630cfe0b2433188970f2a1a3c146813b0c161b64326467f913e265a326ca65070118d654b87808bbf29840b345b7929a04541ff4441867209fa203c407088203c437b45b5895a025c290457d952a17344a780cd10c514864eb8660884b20c44158aae84fb03b4212827d00321e8a1fdc04107f5144654a8499092e28944fc82cb1522211421b82b70c2e0fda285c24d04ba091a27bc52102591376261819a8997185c18f446391822cc4462444b94a21cca14dc4cd09960c2c436425f849a097c12342878f0a1c42004c00915390536465813a80f7093412f824280132a8c1a6807b15460a1c24c800908c6125c512844b1546125424c849b092e13042698a09029a094c126829a88972a54370844b059611ac5488637108a173445f88c313f211ba143caa3069a00245518463092a126424b8a25050e08742a682cb08d6137424c8009092e0b2c03882ff07b62a8c03d84950922126c2608a090f9209340a644dd952a2a4445f89f90cfd11be44487028897) (q (ReplayFast.packedGroup 6 0x36c31e84af009209041f3883304a62ab4164882f00c2010416940db95460d344ba8a65096a036c219894d0d1a1a3c0c640db95460d344ba8a65096a213c4de843d077e16dc4be83fa816b378c24d405f80be1972025ca91152e2a7455185670c120a1c05a834d0fca036c2818a65109e25845498161144a10f42a48833049206740d2804a81b72a745518567016a0d3428187e512c22a446e78cb70fae05f40ea89f51a0a344c2ce8d47035a169454b84e91a3634a469f8d53044221d45498161153a2a8c2b383b5185a087c47189ed1a1e20946a782131bae37c42d384770ea216e43048287069a0ee47578f151d8a38d45128ee914ca09dc2b08e5f02e22a5466586b708e60e24246857f0916123c35887e708d902d6548896f152605845518a97144a02d429c8a9d069a159c432836f080a1824143887f01b621fc1fb40db940a15840b8812d08922a5404e82650e0a092441982c90cca2504346868f112d02d64b78a9302c22a8c54b8a25016a2c7c20c841b153a0d342b3886d10ca090453288330c120a1c2a440b59b9e351c54b84e9196e1f5c0be89f51a0a344c68d8d291a7e354c11088751526058478a8aa303aa16740d685a51d8a38d45128ee91d5e0ee454e834d0ace0ed46168609043e0a1c47189ed1a1e20946a782131bae11dc6f887510b4e16e472f86b114261b6c54b8609050e0ee45288eaf1a0a277413b83f70cfe297406d80df01b220bc3998575135e20ac41883ff0f5e18ac3da869d0ee61bbc466868901691b6e2b08171152a332c35b8473071212342bf848b091e1b6c2364897860a063243fc0db0e322a54417826510660922434ccb715262a5466586b705b5152654b8a51105e26144bf80db140a26ac05280ff025902d605a85488fcf284c36dc8510fcd0ed6063839e84ef373c65b87d702fa07544fa8d130b3a351c0d685a509d23b1477482e5114e22944dd8e5f185a182410f828711c613dc4f688b11156343c6f18df904ed0eb636d807e823f392472583ad076a2ab2087c11f021d218e6a98220876f035c0fc8804828b0edc0a243858e220ffc1c24495807a125202dc02f004f009c02d485d99ce27b242cc9ff16d627ea42ac4af07de0192402c0d510da1fee3ce85f6833f035c0cf47d385ca1f4a3face01142507b601e81ec8eab0b5c3aa41bd837a182a3f1c2e511f21f4e24a8a9c85b711cc1c4419f85b6067a378c6f115390b961728a9c83d339247258747076a0eb40f447cd94022d6450245458db226d436287db0a891e9e6f785a7069e373c71a8dd703ae37ac7248e4b08da24fc3d38df68f93216c43b86588f4f37bc2d3834f1b9e38d46eb81d71bd61ad449d846c8f4723e406c4795871234423c7ca9118821e6c07c444d8e4611340c3442f885e075a3bac38909191dbe7248e4b0d6a0512358cec51d5e0ee4358472f917e2a421c7c611071d1c3e2c0893d0b091c1e6ec8dea828b24fc0a246f58c0a24fc1e246e386722562278c8a5152a0fdc36e88c289cb123419f40739c02284c714404b80e62894025427b99ba337c0f781430af909de71a8d290d5a354c11088751a4a34ec2d58def1a9e381410987511bae16e46f5846c8097018402584e504ee09ec278454f8a9e2a4a358ce351c5e1ac2369ceb91c7a1f42218c39d07320aac21843959a9e084a192c3891a223492158c2b107290c0601d832506011b2e6168a9118821e6c24f46b19c8217442c7885b10ee17644038ed11dc212243b846a79c820d242e8858f10ee09cc13c408b8116150a34cc2b10a990c164b08b4f14ba19f2181c305158a0c0a33eca0b0f7a0ca452c89a886670ccc24546598bb2201c33e87e28c9b25d44bc864c85df0bbc54e45b59db226dc76d411d9c5638f4456811d1ca515ce36f886889bb15dc2ba883309b914fe35c86d312ad0f3e1a683dd018e0f3a288c12d09db186420f41b195222a540d885cd129e23fa24dc32d093316042c244639196118a24bc7830f0a04b224ac3dd05f91246439899289030fdc0d1446f952e2944240423f9a621f846994049847e0124120444d87ee1582174c6b1162a0ba2201ca91129e1874291417b82f6100c71a84e10b1910de235810b8e1e042c38144158b661a3c256441190fe1b8a1fdc6d91351018e34b8062859f1b6c29f400980122a4c1678a970c120024549827c861701dc383429b8226110a147c34d051d09f654b8a5102d71b1c417412795261d9c2d984148013002454e4121969e1caa057ccc906162a52032c46b15222a540b885cd108a0adc21b861107ee1c9a031c72b0e21017e057866080b31c0c085840080132a8c1a68008808f182401cca5102d5002601c829b1546017c24c8497008e002454a8a970d42016451289f9117e2a4202cca91063a11bc2244057952a1a6432c400980720a6c551805f0012125424884990936125c512871512c2015c1b58a970c122944399806300b220cc16786ff074606940db8a9103360c7430684c30aea0a3432d813b043a1bbc2a682f1111e019202cca9714a2182429284c30d8e1afc117821d0002112454840578c762a42023c05f0932125c1f782ca80732a8c1a6800900be125c55183fb152e2944304829b092a124424c849b144a16d43998411152a1134208805f07f615cc0048497154612542488499093609f441982cf0482) (ReplayFast.packedGroup 6 0x208c3048a510a6a1e04386882f0d7e2a443c0834d107a107c31d8085030e0fdc39289670106188c447830f0d560e12340cd05152e16144e78df71bf2215c46588108c5713a469d430787ba0c1a30dca9519961adc4e7405b80b60e722f9ca9d06720f541e5457f91ca387a28fc755153913c63ce865a89170ffc224866280c3018455140658c2e01921d6c355056d084e54a8845075907565488845056d06ee2e0851e81cb337466f85f303ce1e82030c04100c22a7422e8567069a1f92030ca9d00c22a4c0208a971522031c2b3834d07ba111c128845d144a0394343847881cb2a5427888450f0a0392030cdcf1a8e2a5c6828c2d043e238c4f68d0f104a353c1098dd709d2346c2a4848d0afe122c0308a131c6a32dc3eb817d13ea344c6948d3f1aa6088443a84770ea238bc720858f03aa16740d682611be2169c2dc85d10c122a441438c41153a010422e8a93144a3ba40dd8567069a117429a82d70a06178406b85b68377378c72f887704e613c426286b709b2186c51284f102b611740dd85fe8c37332c127811d0692098c28ac15b0ace0d3429a8f150a0e140c27581ff04023ae4402879d1d5e01ec50485150e7517fe2b3834d0a6a140c0ff8201100a1e7432d85e089e3258454a88bf108a17340b884f10ac1000e71a80030f42395c70088771426201c71486d309d5067e0cb82d3033d093e6e7824f0ef5107e30b841e8bab1834319813a8b6f0fbc17683468b43299415f457391da2a5a0a3c933028d0afe551834d12e9030e40982bf01860872231c883021e26aa222c88308c50b0e22284ee81bf13c406f82c28a9330b465b8a93152231043cd826c893726cc44189aa88b7186c06c444d954607dc2b389748867025404680930f550fee50187e310b10f3e1318ed0834b0694125436f87de0b5c1e743118c762a42020ca970c1201044118aa30f0229440b6882f06222a8c2b38a9c86232a741a686bf14a225844118781144a2a4441e85ff0c760dbc548863b0c12208c1f782d711ca1bc4188895886df11341fb8a01103a282c5038a7706571a744a584548623082c4f3404987ee2162020ca91152e18241438a93144a012454888bf02b60c445518a9d069a2a5c4b0806f07ee21645008561008225e4096820103fe04f441f812b020a116a188ca970c1201244b0806f077229447578aa3153a159c1a68f151d8a341471a8a93144a3ba45488c410bae1e6c14388bf11c60fdc4f68a010ac2343c47c8449025a172441b81850b5e0c446f1832b12c21a343498691112d0cae3ac846b1cbe12bc19580c718590cae6e78cb70fae05f40ea89f51a0a344c2ce8d47035a16940a78d53044221d46f785a71526056c54b84e904da121c69d89491a9e1d4410985b91bae37ac340846d142637dc6fc836f0baa346c41781f704ca1a5218bcdf7119e37e213bc83f137906ce465832b091609ec3ba857e816b08040ff821d107e02d20cfc833105d01be3c185728093351c551804903ee2a4c03784b5153a07fc100879d092a30b41a68afd0ebe058478a8e35144a2a446208e5f033e378c6e78a971a0a087c47189ed1a1e20946a782131bae13a468d8cb715261e6c136848d0afe122c0308a131dd21f5c0be81d513ea344c2ce81ad0b4a34a469f8d53044221d46f885a708ee1d442dc8e2f1c8217442c7887704e609e41a4811d0b0216146fb8df91196215c338848f0c122584528873309ba09dc3d0860d039606ca0cfc4b504020c5c0cf821d077f20fc22d436f996e2a4c030848b0afe12343bd826c84ef32dc3eb817d03aa27d4689859d035a16946948d3f1aa6088443a8def0b4e16e404d8a93036a38045098e2f1c8217442c7887704e609e41a4811d0b0a1604245857f091a09b44348c5918ae1b8435487aa836b37dc6fc88570299037e0b880db91120eca05ac2850d3101be0248e3507723abc6e78d47152e13a465b87d702fa27d46828d13154607dc68d8d291a7e354c110887515fa3c540ea859d035a16947628a931dd22a4462085d711c627b468788251a9e084c6eb84771be21d442d385b9153a0d3472f86870d0230b4509879b04da24ba030cdcf124d012e2e1875880932a4c0b0804b13d22a7402083b91d5e373c6a38cb70fae05f44fa8d051a262a4c0b08aa3009615a454e83b5185a087c47189ed1a1e053c6a9822110ea2a5c30489f313d23c540ea859d035a16942748ec51c6a3ba45488c410f360a1c13684871a76353c1098dd708ee37c43a885a70b72397c3408a130ac205c454a8ccb0d6e096c49540419b9e32dc3eb817d03aa27d46828d130b3a351c0d685a515262a8c2b483b5185a087c47189ed1a1e053c6a9822110ea2a5c4dc88251a9e084c6eb8df10b4e11dc3a885b91a363c542748e35144a3ba45488c410f3609b4246857f0916123c2d08a131c5e39042e8858f1cbe21dc13982790692351c54b84e91372346c6828a93076a30b465b879b04da12342bf848b1b9e087c47189ed1a1e20946a782131bae123c2d08a13023a2a8c1a689750a5201bc3048a510082082c02489b91a362a8c1a6897515260ed46168d471b9e32dc06a80d7107e213c4de843d1c3e38a471e8e531c921ad41d8837906fe07bc4ac845b139e1e746658cc9036a23a2024c049048219b412980b480832a8c1a689750a5201bc54984b5076a))) (q (ReplayFast.packedGroup 6 0x3260fa8a9104262a542e688450ace0edc211842110da12bc23580c91022139240fc42310d90ede54885cd108a14d42b38503152e08040ff879d076e178418e813d019221bc408c3f705db040445d422f87de159c112822f03fe0bb4436897a89cb2a7442a42e789ca2a543f1422f85ce08ba272c00900810eb668d84e484b30ce41b2839d075a0e5a10dc25904351dfe3f081a08007216c0014575952e1f6c3c186b90ae91a063408a968e03253c054451d8c2e14721d9c88d129e0eca267c4cf09d100e600480388dfb223c484839c8d9f21b41b5447b8d9e11ea37dc81f0cc11a9e4498dee84e3395413846818c12208c07645d38f2e160e08e86a682af1e0433881568a2b1824411882e881f121c31543fb90e21faa133c7810ce21ea210ac21504cd0b4e169852482430484219439f8f42072c0d043898162001a1adc31d10da2a720d9cdcf0fea01846fb8df9036616020f3c5a71d5e3b140eb834f099e16ec246885b0712196466e8cdf10ee079c72b87a1009239021acc82507290c66232845d0a050ae63ce856085532c842824047952e1e2441180468543259c1544243813611ca0a3c78510dd01267028772807301243af8a9d0d6201043a88a93040207fc54b879d0c122a443f18319152a056c0a384210bda21b409e865b036e1bfc01c41478082012454b87510d622a743f18a9115262a540ad875f063218240ff82010f3a0d341db85ff0bc206dc09e8701007300e41fb82b9025901260208a91129e2a740248a250d621d44549861d152e29443048287044a25bc210842302c629dc5ac8a75107a1d5441187810dfa270428a873302da0d0c0a34163952e182452887e3152a2a44436824508f20e8c41986fb105e172435f8162844b0d344084163825a0fdc154416182b61dfa072cdcf196e2a4c2c280e50d01030e33885748143160c75740499526012402080a1152e00f451280c309da2a42061c40f07f50286549804904a200f451280410ea22a5c54e80c70186216415c8161073e090c10081ff07461e7424a88f9140a25a454886fb050e0282061c0c704a20b94205835906b6058c11280c300620e8c25e86fa809328940208a9105422a5c411860909da012428aca970f1200e2264c78101090a86358845d1b9e32dc3eb817d185a087c24281530c9a34542a48d111a5613246a3886310ea2a5c68284870c560e546eb8477001616741798df10b4e16e4548879b18822a7402084e10d623ba43a88a9305421ac402084db152a1f8a150cde31bd6397c3f18a9519961adc26284d9054207fc0fb82011a361e7427489cf06a201843cb8e2b0b7a390c72b88770ba614541a48e530b12387c1db8560854332dc6828a930d6e096c54b8a930d6e373c6eb8de31bd611dc6a38cb709d20cfc2c080610f2e16f4414824f1a360d3415048299cbe38ac7218e5710ee174c28a83491ca6162470f8343102314d4281451584c614523ffc7f500c2215c2c08811067d1f8e54885cd108a1bea024c40f0091139654b8d0509d213923daca61111a240a3d7ce431cad07ae66e81eb19bd0fee42c83fb114e105a207c723081e061a1e5c3d30796017418147518ace2a722dbced9136e3b6a1a3ccdd0afa337a159ca9d07de0d1a117c35905650576549815d045d06e632080770371169654e8afd0b6d0e3e1c78a908abb07fc009855c8a7f25b43c4853e8b472a742b5889884c3168c13041ad835a0982179c5a30b4909661798258842b0bcc10a45b98ea216e23cbc7511c5d1dce3a88e2c841b08344fa417d82fa27d2110cd550441193667489ec89bb25c43264385870a2a42069c79701a509de13b8aa2820b0ad408241a183421372317c62f15451c9644a8aa28da71c9454e45618da62a72220c441153912ee4b185608553235c154430b80f20c2a071c4bb01c50d5e1ab8aa28eab22e454843bd80ee0ef2395c08f10d51c1600888528d4b0994352406f92ca01ba350c7830d410a1e2fe82868c6318c4548411d823a1b2236fc8070ead0c3636f870486130c2418683c28e4b0d0c1ec866c8e0b18743ff403980722a5a2efc6df0bbd07f60fd81fd0f391bc6548883d0c9d14b64a1852c8ddf25543e346dd9052207c194429190761e0440e414d829a0a4236dcd3b099d1a264a087bc85230a44305868902751b4e1a1820480ff1b7403f46b18d622582240c88d09011ac654b80410d6102a6548861d14c21c6c29180a90c1625544d586d9110a0ffa358c60914c2289454882870d6218e444684f7114a219a358ca910c3a2984446894f0e561a5c49083ff00960a422bfce430afe38a2050c0a10259186628c884e8aa3184c2a843198c320c621c3ca9107fe0e1c20046ab8b76390442d8e5710ee19667628eaf07721962354c389090d1a761a1889c8d2b18f42574689910a21cc2ab441f94c2187442286e10ed506060c089ec8107238c4f640619c06284a020ca9d010615bc551834d00c2010429a841f0d0e140a20fc04108b9018654b8a51153a01840418aa3069a010429a856f0c12208c188841f0082117220fc7810a0605b429288230c120d340ff820104721e7417f82e907aa279a0a3c3110fbe107c41e87d907ee21b450084af140e1ef4235830f0e7a2504463814681072a8c041436f8ace0dba041c04100c22a740414623930a25cc3e64083952e) (q (ReplayFast.packedGroup 6 0x37c42dc83271dd2397c54e8eaf06361a746e78e1f091e1dcc3fa857f0ba2216c78a83b91d5e3b1423686591c6a21dc2708e56813b029454b801f1d5e2a8c1cf84091a8e2a4c06486b7196e175c242885d1a3634146878825072a02740ad83b4813b00244b08dcf1bae3ba454b81211cbe01bc1dc8d4715261adc65b85d7090a21743eb817d1a2a34a4356886311263414005859d04c23b1478a8a910a92123407288d909020272052caa3073e029454980c909be131c204849e814b00247748aa3073e10246a38a9301921adc65b85d7090a217468d87d702fa345469486ad10c62a5c6828d0f104a0e544498d2500161674130801f02b6378c6f785a71b9e0ed46eb89491bd616e45488c410a920eb42c080dd1e2a029206ec79b1bc63c5406e888d0346027206ecd47152e2a4c35b8cb70bae121442e8d051a1e20941ca8dd71bd6018471a8d1b1a4a1f5c0be8d151a521ab443188931bde25243cb8e410b1e002c2ce82610b4e16e42e88e5f10ee09cc204815b076a182461684b51dd213a4107827914a22584665834914021b8408e8a0b12f213742c289a90ebe297406e40a5914e027471a810315221e6c6208c2d1cbe2a5c2748d051a8e346c65b820f14a201bc4b0812119960fdc2248845028e02f43998384813b235c46c8a61111a13da033ce050b71007e54b801f1d5e2a7455180a506ba351c54980c90d6e32dc2eb848510ba346c3eb817d1a2a34a435688631a0a343c41283951126002c2ce8261013a136c6f18def0b4e1334774815b076a058c46b88d902e2332c43483ad1bb211dc6f585b900cd058e5498aa3153a02941ae80c902b60ed400f8eaf1a8e1adc65b85d7090a217468d87d702fa345469486ad10c62a5c6828d0f104a0e54449800b0b3a098404e84db1bc637bc2d385670a920eb46ec84771bd616e405a807b00061172033cf1511b213846168a9d06ba2a5c2748d051bc6159c72f8d47196e2a4c48980b506a22a446208061049e1e5c71585bd1c86216c72b8877100e13ac75c83491ca6162470f891d0ac2068c17182dd0516105c10e814102c5000e54e80b51e2a14d471a8a970c1229442668ee909b2131457585671cbe056c11285ff0af61d7c0ff8201036e069c399879d0dfe1584177816d105e387c44f87e109861dcc03385411c82174400140b58ace035c06a85ed100a07fc112401f813a2a8c05280c9153a0d742b3801e814b2a8c01c409d9a8e2a4c06486b7196e2a8c2eb848510ba346c3eb817d1a2a34a43568863152e34146878825072a224c05a8961153a0e7c1ae800b0b3a09842b38e5f0242029426a831b062a21444ac83c30b562a442a4860907ca0eb46ec84771be216e42458e3511ae2364530888d0bbe1a5c04e84f689173ba442883b91d5e3b146e7848f1e2a11b2052c39f014a351c54980c90d6e32dc55185d7090a217468d87d702fa345469486ad10c62a5c6828d0f104a0e54449800b0b3a098405a896102420ee47578a9d073e0d7476285671cbe056c1da854900120eb42468ee91bb23c5407241078e022a4204ec09d091502d65498aa3153a0e7c1ae80c902b600242b38107098e137c18d82d7095e256406b80d50169041e7748a970c12378c052896114a2048478a8dcf020d127e54e82d70ace056c1f782b312b2035c06a80b5816a20fc12f86f3113d029646b88d914c2223427b80a503462a42083cd4715261adc65b85d7090a217468d87d702fa345469486ad10c62a5c6828d0f104a0e54449800b0b3a09846f785a71a4a25242dc8dd71bd62a741ae815b076a30b425a84e90ace397c71a8a91188215243cd83ad091a083c2c087ff19961e5c3a6871f1c8217442c7887704e609e41a4811d0b0a215c33881070ebe160c0a343178d9609ae19f84e9152d037654b8df910ae0c5c06e8106830709ac0c1420f939e083c03085d2873f002435841ed952e127c0f642e78ea22a8a0f6c4e9067d007e55185351526056c20684b512ea0d2c2ff857b03fe0874436801f087a0572083c733073d03966f18deb08ee37c42d385b91c6a373c3d387ff1c3e1e5c1b38e410b76163c3e440cb83da2a4a064c0c9153a159c55140c985ce03240728a95146a2a8c204872f11e6032c51a86e102e2041c0808595134e1efc4d989b5070a075434a45838b421652272c8fd152903960728a950e3a28d445f8a908367191c4b08a93152e294441186090fee08ec11688d3105e025c4398995126106be11c80d70e4903960728a95146a1cba05ac1ff04020b1405a40e5952a032451a82e719922a4c3908aa308120024774871f0e320a2c78a8a91076a1394548879b0a9230b465b87d719a6310404d84730c9a346c0be8d151a521ab4005859d1a8e218c1308845153a159c71a8e5f0dc23b1454b8d0509d218346878825072a224c1d68dd908ee37c42d385b901ca0b5c19382b301ae1b4475783b912c229442368733035e1abc3d540e59a0a2a443cd8c2d196e310404d84731526378c6f58dcf036616043cb80e50b051b462b380b50b41139642286e10b2a13921daca9d0ace1a1c1da44e58da21f2a184ca9714a2182441188d302da231c06e4307953a0b5c01e8309060d0ede04383a4845f2a74112881f056503265518a9d05ce03220fac20103fe08743ce854c8193159c20480c9062a08bc1598705103d) (ReplayFast.packedGroup 6 0x126e51283f7140101b6512849a809b0134035806d155913b654986c7141a13241fc81b889bb2994370876a89b710142bd44d99546087415444cf952e180c3d942eb953a0bac15944c98d8e283408c4307860e051c549401980321e82103c2d7040d131e3fa87ff119637da251c34906ce394a150c8a505410aa655182a90855127e532853512051256447888d0735122e04b866488630fc411143958a7210c2189c15f0e2902be10f80ae84db1de41368a92848320cc4118240841b083466e817d0fae32dc65a8af519bd03263c480c8846b2dac33e420f86262a5a0fcc20f152500e60fc803881f308d407c42b5846a0e5204ec0950139055e0ab8a9680ef01dc15a40e581ca2a420a3c2d9028d01062588040844b089455141fb907a132209bc42303f604da19bcaa3066e140a0dbc1b71521120646c84ec88f7003c2ae43c787ca0f1a23bc3d50bd1119e0fb850a8033007400c81a688cb1c24229445d952a056c3bb40458d221bea011c053004601120c9c19315250b6e3af84050a0902be05782da888b28340de41af81aa06ba20bc2a506d9103e049808d144e23ea1feca9107fe04ec309851a86e72a4c4168532856b28942404293854a0dca012c1c5004a06aa0dfcaed037d04f615a8292810704f404140278066009c1ba43fb95460d3422643f3821a046c45e42db99922a545498cb509f20b6a0f6c1ed08f60cfa1e5ca9d018e1b4a1e1c88f111a0e5a1d6c62b152d0e5607c8394873f39541a4439989861b1c0cd40ef907a1daa068c0d101de04ea1b0caa30a6a17b4283435f9066094432e42cf8f060b3a09ec593152a332c669813c86bb343c69586ac82d72a5c416816a86a30d7c1b0431b8c7a0b2a15dc46b0aa500be1f782bb005d03e610f859319a6217468880f90c562a5a0f7cee1091207ba18aca910e7a1d52189c25b099d07be1b88771066a032c10a41e1952e180413e41a799ba337c0f78a9309f22a540f081a684eb09d454e430d873211ac45d41f390da07cc48d430989621d4a183ca9710421e04304846e85db21cc3f84267941a258413342e7869e16ea157c0c5079909d606082fe84cf1b0c4da80d882c709d40b1424f8c0e099a108c96307f5083e54b827d0d8e294430380d9023214ea0f3c87110910766062846b079906f6305898f0cfe0c4a0dcc53b131d061628080cd030906de28d8b450a1106ce0ba856b0941069e0ec8130834b0a2c288413d827a1d6c42e41a3916e22d400f411d9c563abc08e8e3d0692396443b82550dbd06164d789b10379058e29883fc828f12c4251413d890a2174366864c81cb20f410840d39a0a343c2078a96819715a455140c994a21afc30488230f3d02f628a8a968177378c2d685a91bee37e442b8def119621d433b80479a760882020c8f912c21f3201cc7fb0255007e4d58b4f134d000e17380411546007c01c88d9144a000c1fb8046816b2984186401f8012007c47c8a2500061f344b04041801202d45128003003e23e40208103114e2a4c25a80c9152e2a4441e8a510206229c3c889c7017a02ec30a8a5112c219fc1c240c9808e04b205ac009144a007c47c80030f9a2582052c8010ffa27ea04ec0890d8a099a00fca9d003e02740048a250006032454b80470f02294434080a516ce235c46c828b01ca136c16b80cb12c229843c340a5944a000c54b8781003e29443408a9d1546027420480a507de0b5c25780cb079a02341f281b2814b007c54b8609144a000c4118a51105e130c3c08681008e2a74551809d0812032406982e507ee04fc06580dd014a17b405a815c814b2a5c411882f0986029411240d39bc62a4c06486b7196e007c616821f090a217468d87d702fa345469486ad0016167454b8d051a1e20941108261144a000c3c0882314a21a046e788751bde2a8c54e831100120274304882f098615dc20480d308ba029418c40d39e2a397c71a84e9185a3ba465b8a930772258409087cd01a6261447388dd1c3e392c0f3815281cb061c54b87811046182452885770fb213cc340804707ee06e442c813b14ee29d44398881061223142ab8947138a15ca06ec9610241032e4ef8a90814b2a4c0ad822b0bfe069c0ce40a1902e206c4fd401f954602742048a93060e2a4c1288a2500060324551809d0812028429a8a9d1526125416e803d014a1e740ad801e814b2a4c0ac8035032902862048a93007a2a741ee82fb0fa62a5c54e8a91107a258409087810142183406384af08d60abc305818d0ce204ec5a785e70a7e269c05e8101030e029409640a1888a20f43c0860d0c8e12bc23582af027614fc18f86430ce60bb204ecaa3007101ee548883d0e21007e5498251019608041f981a480070b9c54980c9003e027468d8d050d6e32dc2eb848510ba343c6928d47152e20941ca84e90fae05f46898d291a7e218c449800b0b3e098426d8de31bde169c06e8aa302b6102454e84db1bc637bc54b84d9098a351c22e846708ca01bc18c857b1b9e07fc10081f51bae25243ce813d01ae37ac2dc83cb051601ec050800281bb2a8c01c40a5952217240c286530eb10276551809d0ace2a7204eca9301922a8c1cf809d09aa029454b84091a8e1adc65b85d7090a217468d87d702fa345469486ad10c634146878825072a224c005859d04c2056c1da83270a9216ac1d68dd908ee))))) (q (q (q (ReplayFast.packedGroup 6 0x65c26187a281eb2a444b08827141a0b5420a87cd101a06f417284a7055d010e2a0823d047203d40218a9c81eb140c5328647152220f42a840d3847a08e42818a650a82191c548883d0aa1010e2a0823d0472191c548855701aa152454d8aa3152a05944478021047a08ec11984fd0a2e10c40218ccb041a002c0638c2d043e020c68a859d152231040738d11029e034c1108261152e10143cd810f12c23ba42a083b902ca008471a823d0476191c11683e71cbe28946e78875099e283416a86c70f9a203453a8a77131e22bc0c24043873a0d4407a81c5008614844ac45578856299441e85508a93059454b88230c12294404e88830a9115464b08a2500c515263238a91107a1c6c3944541954608f411c853f084610844368a9c8a7f089454e453b81121bda296c73d0eb10596548816483f71ef40ef416582ca2024406853a82cb07ec54e8aa301ae03542f681648a4f1c6c27ac60b003d133e54a8a930d6e32dc6658ec5080a3c545518eaf06ce2464682819d041e130c0eb8e210179129e1768267061d05960fd816512de007c51241658c8e059216aca0d05a906160c28a90868b0d1455144939546140c370849e87bf2a8c29a8336870f0d3455141fb847a08e43238a9d152208944b08a2503f50c0e14b803883f720f400f8165936605920c3c28f154505964da871081df013c0eb4021804208f411c80ef044a2a72077c96102ca03bc442801f144905964d980ee815b02b446240ef81de1bc20abc823099d03be0778a9082971b644da8961134903be0a5861d14c21b640778a968297059404a8089004208f411c814b024a2a6c3fc815682cb26d44b0888d144a26ac530414b8d8a2a5a0a4c83d0dd504965518537066d00860108a96822718140b240e38dba0ca430f81250a5901b616b83cc80bb124c17e40218042205402e896f101e01b44af88a513f62892070c99116962632036c05d0042203c40a896f144a229c4fd405d954610a4213886d1539014e3638748809f341410740278e4601ba010ca9d01ae035401083ed1545008654e8a9101aa035c010810f047a08ec11c8647045a014c55185ed004e013c02e8053152207ea02eca9d15360d0c1ea83cd08d62a4440485230c39013e548810f0152031c010882312de191c24084ff095a250c4a0804f00ba0ca441a808501c621c40c3405d94a2120406c89910d7e21c40d28187013e27f2027c8f9141a013c5494027815225bc346868f0d221a4c013860b14a2077c5058a070f7a129c52b814b0fda01b41ff40278d261a44411896f0152009c3de8a5701c201b41ff402781521a3c346860b0f4a2a544b7805d149a263c013892280bb1a3c346860b15361e9454a8a9d12de044c347868d0c162a6c54e896f110a009c2028a4715461cf41a18a1d00ba2192089c3ff0d8a263c5518405148e0d0c39e8865143a299444689aa81c3291c36287ed07bd02a652d88431446149a02eca651355009e3058a9b153a25bc5518987131e13241a182a509862a4c1ea819d079a0c0c0e5805d004e0fc448c4053953a2a4406a80d712de043c11d8239045a29d453b8aa30bda038402989e301520eec0ef8a9b068613d444289ab14ca295c448873d130e263c264811309862a4c1c3814889eb0eec1ff86c5131e2244532888d135502a60708053153a29dc53a880d1522031c411896f021e191c054848109fe12b44a0809f01c603ec064812c8153038402989e3153a035406b8aa30bda2034010896f047a191c54d834307aa0f3423580a8870f13d40ce41df94a219fc49180d881c7294433f8609152226443288329070e029c30587e902c9038654e80d501ae2a8c2f68a7714ea20345488021104625bc11e864713a623e45068a9301c6281c4e983bb0e7a25545238a570e8a221407083fe81c7013c54d834307aa0f3423580a8809f031c11d8647045a276c256804f03be038a029c96f144a1f32010c02100a625bc3238a9d01aa21b42a0880d154617b429f4541893a25bc2a08423154515061728a2513f62024083453f944a041a087c10f1546106420d886d153914ee54b81fa8a43014c010812a87832a4c25a83c11525138e38e8a2713f50f062fa85ef057a00ec316410f953a043c172823d04720f0417089bd153614ec54b88230a0a10143c08525144a188a25bc61915450a9e28c82a6821f043c54d823d04722a8c28c884e88df122c29042c9854612da087c10f1521059634689290aa1043e11e810f153a08e44dc410f953a08f411c810f14ca0afa087caa3153a272c2378a970f021824411883d09c6043c0a0853f10d9043e41e89cb154611bc11e8a9d152e1e04411860909c60d3411d82390c8e08b42a0811713aa1b9c0b28225109e101441782c907ca0f341f7830f07ee2894441810f1345150641e89cb154611bc54e8a970f02208c30484e30a7e21b2164c2c90e6a1f0229fc34d096a0a6409e89df144a0372237c53f1526209c54b878108dd14fe3048a968a77182454b40f187de0f32073cccb152a30b43cd89c881c3038407340eb81d603c43d440e781ce0f7a263cdeb0fea131c6fc41ef9da2176c0f745159522253c0724511907e04ac14282990d310a9e29a82a6868b14d41a2450b92c221220e3ca95038a2b240e34509953a0d3434344f780ee0e3424d44f38e261c240a8891b1529) (q (ReplayFast.packedGroup 6 0x32d20d1c59b034506b6005842f0b3a020c0d640bf83d202fa253ce070ee512867038796891b381c2dc44879c0a1e5a142c893050912164498df088e721d4142443190ea37c20bec17d1a2510be0be8d14801705f4005426d84da121a210c26d09190f861368d10843f087c24243cb843e164a04dc09b09090c0e00a8302845f0a241178aa2858b00541e540858f120212107c2c50a2103e607c820e855b220c15643b192d60ec20a5c14b152100360068a9c81ff137c07f42a7867a0a9a1dec34d15390c4e1a68aa282b314e426e411182b20442147ca0f152102a61f0828e80f329dc054407780f201da108c8d704210b5604482d4834716740d141ad90c606b20d1c1a30359079645381e483d3026c2c941e58b920ef20f1c41d0625020e68d84e90105047e3ee811280b707a40f181e5023d015602a805a879717b42fb426b87ca19ea09ac7470b19044609a811084b7096c13543b1914a1faa1d6c56707950e6e31d8a90872f19d433988ba871325bc0c3422d845a2a521c3ce350d910d8e2e58aa2815b02b445d4351952e181c13e42818f0220f430642058d6e2a52069c7e70fe9004e551834d10c90036009800d05020812007c017001e004c55183ed01a501863fa80610b321602111c4d70445021638b808483270bdc17c8192814f0b7c053851a86472584229431594c2256a014c40500520aa2065ceaf1d721d5c06584ea860f0b842b184a085eb11ac4ac42df8e7e198a10dc2150ada086a16ac0950f6d0ac65498a0d031106fe1ea8a9c835706fc0d541ef900e07ba11ec6e10ec108d654a8cc909f206520d1c35d10c5052e349894b0a3502be1f2866c800f2a740578007144e00ec11c823d15460d3445a8492815f08f4472803b1166001c11e8239153a2a8c1a6850314ca2a4441e8a9b05622a544b080c7007611ac32380af079a0f9418388b5116e252c4a9838f01ba068c0a588d10f9a02940c68a1113620ffc3d887bd0712197a057c2d7153901b6202884e808b02bc24640079522001c0638a9c800f08f44728a9b047a00ec235806d07ca0b5441e896f0562191c45b88b31296068c4a980dd071e1f3405289b51362182c1ff8045095a28443de80b10f62001a022c235008a182454b42d59546109c214886d153901b654e838700d90ac615882d48513005c0088aa308420a2216ac239047a2a8c16a8423044a2a7216ac86d15390ac6158842115450ac654e823d04720892157c095011e15f40e98a94851f094c2ad84b90aa90a162d385ab0b3237ba13ac6ed152108ee44488ba8467185c1c6412b82560a14158422d946222fa110c21f08e5083630e894f0d15075e411860914a202720e2c34306450656669885c830b2a44321851d0259059654e879d07ba09d20b1caa3068621920a0c2df0a9904260fb816081ff157c0b140f5873a0e5c235862481df25bc3f240d39546158c2f8828e810734a469f404f8daa1d8a021caa3067a1d2a01dc0430076191c54888410b9a0332021c03b047a08e43238a9110821eec077896f0076191c0418aa302ca043c11c804308462a4442087bb0c16050455186e101a6299452c8a5d009e205453a8a9d069a224407a8a0713220424399813a81eb2a44420873d0b9a1402027ca271522210438e84e3140603fc5058a07062a1cf430b85470a01010e07a896f152200ec32388410f76020c38e8aa30842289c30586e101a6296452e818500762a44420871d02ca191c53a80430b9a013c29641859406282c503873d0b9a140207ac86d153903be29f860b153a2a8c1a685030dc2039e53280d281072a8c0418427085221b454e4083954600ec11e82390c8e020c54e834d1522140c42086e10e3629943dd860b01a7258451389a8810708e411e853e809f1b5c510876d0ec1010e441807a807f24f43fa403b8c8e150401d803f153a06bc5328a91107a154201fcaa3069a2a7201dcaa300760d3454e403b9522150411e82390c8e2a7401d84050856299441e85508077289408781650c8e00ec4b08a0d05aa1f344068a7514ee220c4578401030a0d8a01dcccb041a002c0638c2d043e020c68a859d0f362a5462089c91a22053c54986b7196e1e3c1d6822104c200fc710803b00420d9c0878ee90a823b1478a83b91c6a3abc11e8dcf10ea34141078e5f03ad00fe01d80d30086043c4b08541152a059444780211c6a08f411d82390c8e08b454e80d5018e2a446208c2d01ce373c1ea803f152210142158a65107a154201fce5f110600fc1f883e7009e099c03d404f99960834620809b01063454688814f001616741798a910f363ba41dc8a95152632dc35b878f075a088443a804f099e0d5a027c961000601ec152872b152d00fe51283cd05ca14843e6803f141a23e40ce8a93032a17bc17a839b000500ee54e8a9b047a008408786291b9e332c106800b1882026c0418d150b3a2a4470f8a250a823b1454a823b0c8e08b40638c2d01ce34440a782f301ea2a4c65b86b70f1e0eb411088751cbe2a5454986b7196e2a443cd8c41144a25847748f150772332c71a8eaf007620244068843106a280c5058a07009e10ba01dc03b010e14ea01dca9515261adc65b8a910f3631044b08ee91e2a0ee46658e351d5e00ec548879b1882023c1d280ee8077182c01d804f03ad00ee54986b507621dbc2f5803b033a) (ReplayFast.packedGroup 6 0x12bc23586310eb21a3434786930c16077c5038a0b107a1e040c9857280d70d3454e404d84ca07dc0ad824b04a62a741a6863b005a208c09c8539095e11ac1f883e70c4a0bc410b87c70e1a01ec30b806b009a242c1fb88f1098a10dc22e405592c21162023c28503720d3c0f740438e3a28b442c403d95461e045128a9d069a00f438982c10ace010c0878a9d1546159c01e82c1069a289401684af152211ac41e81e5030a229411d404392c22834191845909360b944e3880d1522185c18f8385005a0bc409084c9063a08e428e403d817a3abc72f805506ce38d40528e21196e1f5c5518c41013610bc0418dcf1a3613a4005859f05e62a443cd8a9d007a2a4441e82810ace0c444b0802d069a28943c080c70caa1a143438091123a11ac15680890e661f344c0857e807b30b41f08d2501760d3c2dd885b008e0a044118567069a1e046f18f151dd2341421086db1bae06e46f58e41034a395c29a847b10ee00f4021851d0fea1c340da40bd814a2a7402a8aa30ace043c28c8a9302b60d3416483c1045625d41bc83c8814b2a8c54e8567005a208c02a834d144a009c0eb83d506222a44140883d01220294551856706220d3429a847b007a0aa41ef836508be03d2052c0dd0a220ffc1c2813b05ea122c256861705ca12ec2d7812c8123159c1a686550d0a11ac156830e80ab2a8c54e8567062200b454d878112c2009c0eb805505ca229445383f7152220f430b81850296284414785e70ae2254c18e89b30fbe043c0fd4055953629444b08609104628943c087cd140e282c02a8a7715220cac2bb4055944a2a4c54d831100aa294431180bc80ab056c4118d1b196e1f5c35b8f15046e332c0c0842f010613a43eb800b0b3e373c1798a2512c21f3454d81d70c12387c6f18ee91c6a34140ab80551a1e06d42618d250b5a011c1a78977009239042e78091185a088472f87751522310436d879b0666034c08e409184a21fba02ac96114a20294417403d8ace080411c82b8800b2a6c31d8a9300820af413c8355012204c44928005053a05e407683ff007a0b4c0db82fb08d6015213cc3c3061908de38e829081a737646f580d284630e541d583a8803b34cc16a8d308037007400d8438810f021c04481b48387024c04a81b48373373c25341a59d5e38d41b386aa819724040d340439e2a2a6c1c3834904c609e402180ca832729dc47040ab899a107401b408b8a66349202ec52b0a1d00e64b78336806f057c280403195261c4c50686c7099206e2016c3110f022a741a683050a6a01743048823097a11ec0168237040208ac11c879d05d200c41b085ed007210142a982a50a4a142c261819305dd00b61828535153a0d342af805d08f612f411282bf00260a2418c896f08c2117c202886d0156009c0eb815b005a017415081a5152100b6548838f0b861734222860b027606ac0e180050cfe21cc11385eb11f2200c2a7802d011617b2018c79d09e200c45498097006e192202ec78104622a6c19e83050a6a258454e84bd07aa2a4451285cd166200ec2b084af123a0b7417183e707e2087426c83630a2e144c02e815b11e2070a118ca9d15360c142af8823097a103428c82a70a7e0e6c40e860f0e9e08c45498549059111ee01a847a8b1f1aa4229457f827617542bf872a86af07dc1ab458580c238a226bccd309ad0c161828a9b0abe075c1888a91144a0e3c2e180dd0275059e16b8007056503a64468a25135603a40b3453387c21d6c3ca4305954614cc2af863f153a0d0c2b38a251522185c598852300761a4c348878d123a258403183050f99115e33884568a670c442af8a2515222cc42e185c9071a009c37c852680bb10ac4118a930e26212429981fd054a025c170805c8b07203c40a89fa888b2584222458189d2011a2bfca65085515f6215898e88af115c09d44c78fea128220bc0e1080a105a1f1c2dd0bf102ae0eb860910462a4c38980ab0ab50db615185190065020654d83e301020db200ccdcf0031129e6eb84a68033006426386bb0ee900666e78deb098e1fd400c8774834b17240d2456d8f2a1aa2245c8e709fd0b4e54982d3007b00f4245455f952220f22aec535081a15ea2adca5112c21b1c50687a90fba1242253c485094d14b607e852c8aaf1f143e189028aa714d41a583628aa32a8c29a841d0af5153654d82a30a320dd20b6c5fd02d90db654d82a30a320db22a4ca9502b617bc0e041ef9c8216f472b885b10ee07ba2a3c8890159141e29485130a0d15060418d0706b914fe5518535120d10c66eb843082af055c54b453b953a158c175452d92c6262a247cdd9091d1486210877a8a3b10141544511952218ec200450189620c1a033c06709fa123211ac21f046a32da267c4cf1539129e02484a709fb16646f544f38c7623da271caa30a720fea10fc21f10ba193447a8220835706ac54a4453952e251427441fd8a0625bc22940c185ba03040fe8a2509c62a542b38a91071622fa271c56705ca07f417082dd05c6030451284e3139a2a4a215c405085513ae235855289c713cc19144df94ca14dc4d544918276182c24844dd952231043cd848289af21743ad809a899f0fbc16b85f2875f1dd43ad8420875317ac1d483af11e1047624c811c89732a5c3048a5102d5026e04d885d0c9a23d4121420587c21e5465b84f9040a))) (q (ReplayFast.packedGroup 6 0x388401381bd1a8e2a7472f86850ace031c172849d0966341423283231dd231040be8ccb02a2020c26b8863035a343c0a5835901820d3c2de885b1b9e14241da82e31bae32d412180191c521ebc43b811d01d6085406584891dc2267476281a50bda0dec2bc4081832a2a6c19e841b0832020454e856702c9075e1198158832b06542b38a9c832b009c54d833d153a195406383d9032a2a6c28484b6832b1424281847900da0de4285819504ad071604f8944837f1ad449e41bd83d231020c2c185043d06de19784fa8367009c54e8567018e11e41288833069a14d414480130192140c15f840512de2124506887102ca04fc1fc81f8835f3ba424440c1804e351c0dc80c106b1069654d83d9069a009c06385670a6a11e4153842b0072095c424819582f20a4a0c9cee108f905ce4b3859682df1b0441740c184ca2a742b380c701820dac0b78173053d03062b38265018205be0b781ff102502ce26081b2807b0cc401e407b816601ea0c0cee11dba038c0c0821a8223162408841858eb6065204dc09b0eb600b20c0c47d0195059e0758ee102ce0852088c9350221059e24480ca82af3ae4088414b9b9e11ca098c2630bb504861318ed2823b201c2ed4111900e3b4a087ce431cb103e672085ce81db390472c400b80161672075cf150b21038e78a837081973c5419a4025804a2a72042c0d90109032623d8aa2802f005c18140078aca001a05fc2c9153502f60e28aa281770db454d40b9867a141a056c55d154500ae1a982c4805300ac01440a586820f8a04fc26d013b087c1f04079815a118c09d4055875a2a72016c0bf10b9009e5518a9d00aa178c0028027013a2a4424083f70f02001430e883d0bce02940138aa3153a084403c86430ace00b4063821907ba0b5c163409d953a2a6c04e82e515460d0c342409d95222a745518a9b0ace2a740638005014a2a8c3c0861d107a179c369807980f22584512894f0f9a282c22a4091869e16f201fc03f1c51015654980a50e26191454e8055144a15bc191809f114a024455180c71239024654d8a5112c22a4c50688210d8e1c4c341885f0122180404e8490814b2a740528563154502960028aa3005a1454323875c8123024c1274085882e263a03dc0b90a79019e2e1868f041900ee0ff8110804b0f541a185610576081a002c005004a00ec20e8aa2808322f41f9829a807700940028aa3084e10a4591896f06222a741a6886d05c209fc5128a91063a2a6c09081d700f5009654e8091000a0094063875c804b00141708aa3069a0c443c080251042019c01d8a9105ea0f5454d84150081019e033800505c202445518781004a1b1c4108713141a1a0c02085611535019e00282e101222a8c1a68311004a02140558305144a28344b080dd1522019c41e8a9b014a0f5417a803a804b2a740028a9306220244551834d0fca1e04548883d0b460b840558a2501ba02940d7803b14ca0bd431983e507aa0ffc01240a5895e110418781d71535001e00382ea812300142b58a9c810b2a7418880050ad6043c0ba8313010a0244002856b021e1102048ca9b03ae2894165846b00f612a438a80dc810b0b84002406b843a0a9a033c6c7152218ec4118a51082a03640de84f300ce2504421883501c5019e5488a9d03b20332026ca510cfe182c22d40418c12208c0eb855a800b010400240478d761df40654043953a0f6c2ac83cc80832a8c54e856702cd00f624384fd09410016551803d0a7207dc51280050e2601ac02a8a7714ea15a4406881b11222a744dc81fd07120b944ec84c90d8e26ec4c789b5077600b428882f507ca0f54012c4ff153500160028cb70fae002c54986b7007a2a8c0fb85391bc63c547748dcf152201ac31d879b00822a6c71080250ace2a72012c42b12ea00946828815101a05f454e8e5f0b3a076c6208c2d0136054c1f0835d0d520bcc2c0847312ee0d3c0d28049071e1ccc0da4025996e1f5c005804115362a44551803d1882026c217859d1b9e2a4c35b89610086210404280248087332c1218795029e0bcc1b38e210f36001403583b91d8a07dc29c8f151dd238d44ba8eaf1a0a2a7435481db0b0230b472f80f9008d01065488aa3007a1e6c411806b1b9e0ee40028ec5196e1f5c0058a930d6e07dc29c8de31e2a3ba471a8a9d14a218241fd856703b6397c7578c2d1882087c1f0842f029e1674179804d16b2205440680670c12294431d830510462584549815b144a1b842198761008603ac02083ff0a220b9427f83e505e9010e54984330ec2074c075804280cf332c3c7858108e625dc682857701f2375c6f5806708da070c043891e809b32dc3eb800b15262a8c5488a9d0ace00f40fb81db185a087c217859d1b9e1e6c62083e1029e0bcc29c83fb1d5e397c30480c914a2208c1dc8961000a3b1435b8de31e2a3ba471a802519961e3c2c0847312ee341407c8dd71bd6019c23681c3010e1e04469404387fe0b4a012c71d0f4a1e2c2554005952600f455181f70a722a440358091153600142b48b59102a20344488a9d05120d5c23d886d0099001601e8a931522024454d8aa300d62584411813902b628940fb82650a7206fc54e8567051200b4215847b063221b448e80430b06009423f800481232a8c035863b12c2208c51281f70a722a7430483fb0ace0a24016847b10da) (q (ReplayFast.packedGroup 6 0xb5c11741b1929e037a03fca9b153a01fc4168293036d033609081ae80ff01a45498a9d03ee0a24112842310da0a7c122826500fe0b5c117407f944e01fc0d8406983ee01a431b86390c7a2a741a684af08d60fbc06f8a9302260b02034ca9b00d220b414981b7153901a603480cd1539044e089812c81bf1734513829f048a099406f41b78e1207dc1448537144e0d341c4822509c6004c0fe842304ce1014172886d05da111417f83ff089d03d60ab81ae819b07dc16b822e80d32a742e68a9303ee0a2429b8d47069a0e2411284e300260c64228842308be21b414f824501ea099412e826900d2332461683cb196e087c217800b0f36310404e886302963abc2e68de3152638d470f8a9b1cbe12bc23583e70f76033402688f91b9e25dc0df80f910b60a7476c8cb7152638d470f8a9b185a0f6c44f832d03d60ad435e80731c7a03b443b811d01d6085406581af02ae1f4402d81b70edd0a7617784470f3a036c09f87268537056c47c819e82270fdc06d40f795261c2454d8a91105a1b1c14d8373024e0ac4309868d0226250c4a0864b01ee1da4286829d06410a9e06a879c807f0b9c0df885b0d3621dc4ce85dd01d6085406581af0b69005601f8014853f0e8c4208244853b2544557429b9526283438486e8852720b420a417380e60a3c0ea817284f3373c03041f39b9e07ca00ec2910bb20cfc0758d311a66007410a87f3036a09e2148c1b9051e216c2ec80eb042a032c0d7899d10ee07546e7858484db20b4363826c8117026c045405987ee28b454885cd00b22132085c84508d6042c187428f86ce024213cc0730196075413c426f81d638f410a87d101960f3c0d7422384de14bc1fa822285072a5c30181cd0ebe09420b9c85b02e502062ec808085031bd454d418590b606120b9c5d902e509564bb80490d3609542ec80eb042a032c0d7899d1cbe21da13fc22b00921a6c43b82730e0e01cc71e87d1079e17740758215019606bc1dc4279901606ba136c4c908ad098e1038876830b176434d817381d621dc10a899d035e032a00ace3d021e21dc4ce817301d6085406581af0b6d00460088015077d009e1e58185004d038e77080e2835f3b840d7424f9d763b32115cdd9090903ae77480ea81f30d3c07c4227891a16ea0a7c48d0b79027604e814e840b1e540a7406180c212820f9c0611c5502fe05f8a9c83a30e340e84125824a2a8a0e7c56503e507361158a968383112c54b414994c205220bcc1cd1539005e008801681a7073c54840b981722a8a015c011005500e628c8405068600842b38a950a6a08941f883e7072200e42f68543049e13240bc815b12320a0c0e084c3044e067201ecde3185a0f2c6208a910f36026c2178ccb090608140a78d4710c61a9c0dc803d1c42034c25c8210829709840a541a390c6068c0a54257883a14d419e833b06c5094628e882e849f0aa428e8519006108f654d8a510b7d07f61a281fc83e7107411e41c59a0a30b465b821f1a1e071454b41f182d21402093ca9315362834528812683d7337466f81eb03e1072616e82e303e5014e4168052824f2a6c30481c9024e0a52125c18f03220bf2006ca9d01aa0032121c2e308ed08fe2d886488137026c013423d85b20c220e5ca9d05ca229403281cc80a71d9c2d98052805b2a54665802c825f1d7c0e5877f025d08ee0fc893c84732a7411bc8e515be133a11ac6d914c208ce4da8a2512c21c2a118c63d009508ae30187ac842f2a444228611071e0adc18d421195262a5435b8ccb15221e6c6208cb71a8e30b4682825a83f318440fc420d83ee2a8a103ce3506ce1a6a0fdcc2d152231043cd842081d3332c54a8a910f3603a20e2cc2d038906fe1e5821f085e02740a78863094e01240df82b4838b07143bd41df813a3492025c04b152100b601687951a8e114c15a8cb50d6e077a0fcc6030d1a19ba0a4c7810fb61b640a441ef8dc228c43b041e982b20afa0f0c0d507d907162c784f9047e32dc0e241df9a0a1aa20cacd050329076e2b18aad07d60f5c129855480bb144c02e41258bda04920ecc589094507561b387ae83a304b41fb841081d330b462081c3075d01e607485df07ee01e205fca9b017e0df40e641cf8c76073a025c68f0095073e41e838e80a3056c16b805101ae196a0e6c3d50dc506566168a91188206520e1cc2d09b906963ba86a3034906fe00d81c304f506f60698e2883672a4409d83fd0c2618f443082f0830738d46f1858d037e060a012c63d004906966168520832b1e6c4e741219d760482032ca91152a28b403281d482fb373c4e74173823a0ee20b3ca9d05c215820b2c7d1073e1ad4387858681072a543708a310b9a21141664027879608d200ccaa3004e0064549815b0105054651285cd02e2211411e40c1839e072c0e881cd0461020e54e834d076902064ce8ee902cd01f623584b28047020443b40198046006401386c714a228340b98a0d12c22a742848567018e11e4419825103f207841fc40558d8e2834248402380460dbc54e40238b462894013801915222a742b380c7069a102c28481b30b4211e441984af08d62584191869706a207841fc888900f100660138a9b067a065400c807d153a1a142b380c700460daa00cca9b00aa0062040c0730f5d006604083b91d5e28946f18d1b032a25bc54d833d06ce) (ReplayFast.packedGroup 6 0x5455140419c3e2a6c3e883b70077378c0b240359106010200aca9b002a00d403782c10e12289c4b08a5108ca283442480fb00a6013422488f711d607e201ac0350ace2a7201ac015108a00d401d8081081203c402c80690b9a005442280350102102401d80f100b203dc54988450dc2289c1d0815b096a1d840e980f300762a6c3708a270c12258452881c100ea1efc08089ac80df0b0441687091536182454e8567069a02240378a9d069a159c41688450c1204fc31b8617056e05640f484af03fe035c3ce883f12b2136c1f285cd03de20bc396864880df01bc185838d025a000408181010f320afc3af81ff04021e7443684e7095e0acc0854089953a159c058834d058221143708a9b0c120a1c037830b0112025407b88a90cf219ac0898793041600fa044c28705822a6c149813b06160742037ca9d0c7218f4257846b07de044a034ca9d0e3e1c640b8838d000204043cc82bf03fe21b425785a508d6044a02cc08f01122a6c5498a270c12258452886c5136a1a842a2804d0a5a04b415788f902e2171c272815b033e0fdc41b403b8f0a132a01ac08108122a7408a80350c7218f4257846b07de044c38c806e806b005454e841f1a8e30b465b821f079610bc2a08863010213a468d879b1882077c4a281ad050a045401a80b1036a2a4c72f8a9b081238d44228e1f011a01a410588dd007e392c6f182e70b9a189c68281fb067e1a8413f80591d8a0f1c17a803b054d01a600a841f0102102408a8d47185a32dc10f83cb085e150443184e91a361e6c62081df128a06b41428035011a173454e80b1152621143708a2700d20e843b0813b03a6056c54984b5153618244b08a5110e6067c2218097021a0d7c27a819d087a02b2046ca9d0e3e05c41c68001020604043cc82bf03fe21b425785a5021500d654e8409108a289c35080350c7a112405184af02020fbc1cb82b6806b38d454d84090b9a1a847578e5f153a211470f8035041623746e7803f1c96129c02c82e70d360f1c17a885b10ee035406b82dd00be087409e8ec4806b2a6c5288961153a102454988450dc2289c3048739024e1c840b88001020603f40808443093e00d40468939023613d43a188c0806b0ffc20080350cc2048c47c8831085a2644094888a806b2a741ff830f129a12bc01a886c827b17b4112412794a2258454988450dc2289c304806907421d8409d804d03a6056c14688f9033e03141cc4115802a2a740408409108a1b84513813f0c6e1e1430b860d0f9e1dac15b87d514ba12bc3ec80d7024e04ec08a81e903fe08743ce813d01b9045654d860912c201343448114824f1a3c0dd4115953629444b0813b009a21cc3de8933088503de101815912e903c654e86390c7a0e34257846b07de044c38c86b9059d03660cc80c5812e0d7a03aca930aea067c1fb8075025902060408567153902061438a9d069a020431c863d095e11ac1f781130e3201ba040ca9b010102c6422860d121a1d7c2d040818b9a0a1c54988450dc2289c304896114a21a841fb84bb02e2054409688c3093620dc0e9829a807f00fc54e4015802a159c54e40698d1e170416f80b10ec1005654d8081002a01a431c8637018a235c42f40c5802a0204416806900fe1c24093406980d2005400940a788e22cbc0ee4081952601fc00a80690025017e75783b90101004e54d8a9d03ee289c29c8389002610144f280a70706017c1ff8941128617344a782750a36212c41c83290ddd029e4888917122a0c8420783fe80bf2a6c3048383078a18d41ff8905121e029a00aca9d002a017c1a680c50c6e18e431e84af08d60fbc08982c0818b07dc1c4834d0a722a6c2268293105a1c24513826714a2119450686c709921114172818901b20ffc47b844f0eca25044a183cd065211ac425827480bf2a740fb834d00fe2a6c00a8539089a0e24149882d0e12289c304826714a211942648849088a0b941ff82a5089e12b4237824b0e6205fc3528246807f0b5c0784015953a07dc0348539152601fc1a6801507de0b5c009840509c60e2465b8a9b0c12256402183e5007e05840ad80ff10660d7c06080c500be025c02688f9033d00fe72f8c411c6a1e6c6a38cc9007e05140c281b0807f256472f8c2d0796087c217879b013a002c6a3886304c23abc71a8ec51536182470f854b0e6e045411e8dcf08e600fc34782df01620a1c0a8403f81ee023c14083a5073a0aac13d82b5086200fa0d8c845071d06166208ec5144e2a6c304818510e6110c08684f4830b30b41e5821f085e0274005886304c22a6c6e7847307723abc70f834702760ad439584a711be03e47258184828b289c34785c105be02c4370884509dd03de513813b009a182c36b88f9134e0c040a286fc802b30b41e58cb7043e10bc005879b188202746a388630296378c2718eaf02a638d47628e1f1b9e071425386bd01f2397c1dc8e3510b617640758215019606bc4ce88770d361ad4422838f002901fe0fb86370c7218f454e834d095e11ac1f780de80d307dc54d853700d22a7403f86370c7218f41c68a51036e20b40d880f711b6235c22684af09da184c42282b681ef2a6c0fb806900fe29440db81b10c7218dc1c68a9d09c6132407b412786e6192c09341b18c7a18e431b8a9d03620b5c11741b783ee01fc31e86390c6e01a454e8a930362)))) (q (q (ReplayFast.packedGroup 6 0x4fc100805507ee010438f8a008087159c19c82770c5e20fc10e8799111e0292015c567069601aa00bca9d002e159c55140179546005454e8e5f046e378c6a38c2d07963104548879b013610bc65b809d10c625dc1b38e350016052c2748d1b03be251435e82271d5e216c0a98a93002e010c00a8a9d06720f540118e5f046e378c6a38c2d07963104548879b013610bc04e886312ee0d9c71a800b029613a40ef89450d7a089c757885b077214d40648d0508420cfc030820710ee04740758215019606bc0ab87d11c7a01a40f98e210c36211403a8201043a1e7414b802a80eb0ce415483df08be0962021cec500be21dc103806104220cfc68281a4802f005454e833907aa008c72f82371bc6351c61683cb18822a443cd809b085e0274431897706ce38d4005814b09d2346c0ef89450d7a089c757885b144a2a54664822d04261c7c02a80430a6a17b400b83628087289476280dd00be21dc10384c700c2006c13d8316807b373c54e84e315463abc54e8015046e378c6a38c2d07963104548879b013610bc65b809d10c625dc005814b15260d9c71a8e5f09d207dc2b380a9008609940ad825f048a341431e80d5013e251435e822710b62a7419c83d50ace008c29c81f712c22a4411b8a251cbe058c09280750a2621dc103803d0372131c4228e21010e0cb41c7836509ea0fc424a4043953a159c00a833915262a4411b8a2507aa351c54a8cc9045a084c38f8055008621141c78a9d06720f542b3802303ee3abc11b8de3185a0f2c6208a910f36026c2178cb7013a218c4bb800b0296054c51283671c6a397c0928d05038a3b1406e86bd068e089c12d885b00c2098c02f409589be15f2048c109031e064417e4055953a04fc06a84eb02250126247829080872a7411b863d07aa0bbc1e48a910dca11ac31b863901bd00be2b3807f1521008e54e82e310f500565488961002a0b0454e8aa30ace008c0178a9b023e0124021840911ae0a2c224823f041600fa024c267011a294402a86390525010e54e8aa30ace008c16b8015005e0acc02480d501ae101441f804280932a745518567105a2a6c304834d004e00fc34783e502de0a52021c06f109d009e54e82d7069a0acc135803e80472a44017888d144a00544168a9b0c1201dc4a78a61023e1874160828b050e0c5442f83f70762151c477869f0d8220ba00aca9b002a2a54304809500462a4c25a8a9d1546159c02882d702b60d341f782b300de0afc01f804306360354298852907a60f9410788f1022e03640cd402389d22a6c01784e11c3e00546658c2d196e088401383cb085e2a5454986b7040a002c6a3886304c22a7404a8aa30ace2a443cd8c41005a0a141938211045601240488e5f1d5e0ee442d8dcf091e01cc3d78877023a03ac10a80cb035e055c3e885890046346c0ca4023954607dc54e856705ae0c9c54d84e11cbe387c271822f1d5e3b1442d8dcf00be123c01140959522005454a802f15262a7454d8aa30ace29842748c2d0796332c013842f001632dc11086b7040a351c431814b1bc6138472f8e1f0f3601dc08f861d18820844016806904561c1c0dc87af029e21dc139809709c6346c682817d0b121f441dc82a10262373c24b80eb02aa08540da80950195025e54d802f023e2a74551856709c2397c70f8eaf077229441508dcf023a125c0758733042a06d40658499022206ba04ac17b019900be54d8609005e20b413e408f953a138c68d8d47067e3414074408d8582099c4b08a5103ce112424b829304d900be0178aa281132a4c35b8cb71a8e30b46828080805f005454a8a930d6e30b46658027079610bc65b8221040a002c6a3886304c213a40448d1b064a2514142815b1c6a397c54e8a9b0c12387c2b3834d042208ac046832705ae0fbc028803f00920acc18d804307a60f9407c80d5011e2a742b382d7056603541a683ef008600fc549805102b614d411782230e8600bc2f685e104520ea417b82f9032d023e762808f096a01bc107883f057e141408b8a090a621014478819f018a066a047ce1f1d5e216c02f887701da38f40398dcf091d02366168a9b1c3e005454a8ccb1cbe022468d8c4115221e6c71a8a9d0422351c274802715261adc65b8221064a25140348e3d011a12d404783cb085e0814005886304c20a140dc80f901da21dc139834d0ace056c30483b914a204c40758215019606bc1e781211d8a02b429a8d05087a25d40be85e5025e161c09a408f95261adc65b8d471a0a0202046ce351c3e005454a8a930d6e30b46658027079610bc65b8221040a002c6a3886304c213a40448d1b064a251414281b901f2397c54e821100d238f4076887704e62a443cd8c410ace3abc1dc811d01d6085468280cb010203d2044c015152a2a4c0ad8a9d04ca0234028820d0492094c0448aa2811b2a8c71a8e1f002a2a5454986b7185a332c01383cb085e32dc11082050016351c431826109d22a74682856d128a0a140dc80f904ca056c72f856705a2084406a80d700d238f4076887704e601d2044c3ef152a09940ad8567069a14e416880ff01aa03040e38209026604aa03ac1f70ace138c03a8186810338d41cf858709d205f203ac05f0bda3b1200ac015152101be0ff8201041d01064ba897901cd00ee020808f007501a66f181bc80b317141618666802b) (q (ReplayFast.packedGroup 6 0xae548808280530044548822d13f22a5454e82e1079a0bd4014401b9522020c1dc8cc903862a5461683cb18822a443cd809b085e002c6a38a9d069a00442b18e5f1c6a2a4c65b84b102d2027443182610046073c4ae801b0a763b1454d8e1f07b6035406b83ed03e2134400482f91b9e11cc54b8d05038a182452884a701f21f9468d84e9033e011402d833f0d36123c2c288771c7a09cc3e885d9079e038c10d80cb03263b743598eaf00de10ec2824023952a2a4454e834d00220b8401183d502f20bd40e5802880472a6c0118a9714a218244b08a91152a17340088a9d05c2158c5498a27069a10741a285510fca07c43af800311361b8410b8845054a10ec4f089f9009a19fc070899b00b1008e7628a9714a2387c5488a95185a0f2c620879b013610bc0058cb7013a351c431814b00222a7417085631526289c1dc8cc903860d3472f8e351a0a07140dc80f90046346c274821701ba01141a381ed02fa01a42c48587021e020413883cf04e61774071821b0196064c76e824f1b9e060a014c0db00c9008e54b8a9b0c122a4454a85cd00220b842b18a2702d207dc0178187001e109c1ad886d04820a7c1748407006a100200ece1f0075004654b80111545006e54e834d007d004654e801b002200842b3801d00560f541a18561004619b425782e505ba08742358a25111a22ec01484bd060a157c3c083430ace208c54880d3080605241ff8039055100ae008801b153600b43c08a9d0ace0084548863b023e052441e80b500560a2c46d8077095e02bc10c80990fed00b6008801b003a2a6c54a826503ee2a742b3802110462a4431d811f029200ac46d84af08d6039425e83050a6e0fa409c831914a225d44b781ab006100ae548883d0c76298430e8067129e1a7a014c6410c7e0e34050401d8022006c1888656803700440028a950e3a2a4411640178f0a05b200ac6b71a0a15b2008caa3002a08e400a801b05462a741a183d50ace008c5488017110e00740088025027e0a1c13b862f107e23640fa837f0a9900964468a2500ee29841c68078803b047c0fc83a70a99004628c8567068602f426c84690021006e00a82391b9e351c61683cb18822a443cd809b085e00b42a088630082005c03b808d1c4213a404187e31996070c68d808b128a06e46f1800b0296005454e8567110e009411a83930052006c0148cb5005a346c020882d141a1b1c00a8017153a159c1a183d5110e00945488077011a1f8c6f1896109d2351c682828301d2182c19f898d131e00ac15284050066011a00dc6bd196a397c7578015051e216c6a384e915221e6c6168c4103be25141e5809b085e027443180170fc6332c512896107722984762818d02e600740a1801b034e1b2a016c041105a28343638015002e2a742b3834307aa221c0128a910106223451282c112c2008c30e81f7007a02540bb89b51366182c27b83ff0c0618dc29182510aad00a6020882d141a1b1c00a8017153a159c1a183d5110e00943f18ccb03862a4403b808d1c42020c4468a2512c20ee47578023185a0f2c620879b013610bc72f84e91a8e1adc0ad802d040a00f468288631a36068c074833f00923b14141860b010a263c014840506c1010600a8dcf047232dc5498961153a00541a183d50ace008c548801714c2378c03b8a25111a221c3f18a9504221adc0ad80251a0a00f401583930db208ca01ec7e3152a159c0fb836b0c7a03540928557020d00ae68d8e5f1d5e31046168d4715221e6c00b87e319960ad438383cb013610bc04e886312ee09e4005826108e6053c42d83b90c3a2984274801502fa07cc0ea8877023a03ac10a80cb035e055c3e881d90b1638846fb811f0542053424b8154804b2a442e180250095005e5518dcf153a005411b8de31a8e30b41e58c4115221e6c04d842f007a150443189770016052c68d801701060d9c71a84e9009e00ac54e833907aa159c011823703ca0b0442280550082075c3174041953a0ce41ea8567004608dc02a80428057332c0e1808b128a1af41138015153a0ce41ea8567004600ac76282371bc60d9c71a8e5f09d212e40208e210a9a02ec04783a7047609fa027ca9d0ace373c00a82371a8e30b41e58c4115221e6c04d842f007a1504431800b0296346c00b81e506720d9c71a8e5f1d5e023471082e710b62a440f2808d1c421b1c1dc8eaf105a30b4620879b0136378c00a83671c6a13a46a38d050cd2251435e84a7040e21dc02f811d1d8a03ac1418215019606bc0ab87d11c7a01a4039833f010e06d4074860b009d00f65518a9d002a08dc00b8e3509c614e42b381f712c22a440f282c1105a289400a8339141a1b1c2158119131e26d401e85670a7207dc00a83390856258450686c7131e26d44c482a5152207940468e2107723abc0418dcf185a0f2c620879b013610bc6f1836707aa351c0ad8109012234140b5818b03920d74301813710c6068c0da8ec505ce095201ec16b0c0617f409d885f07ee170c03d8380802f2a8c00a8a9d1526373c01e80170486346c00a8a9d00563b142b382371bc6351c61683cb18822a443cd809b085e32dc04e886312ee0d9c71a800b029613a40ef89450d7a089c5498e5f077201041088061040e341443b861b04e607cc2ec826e8083258400a8a9d0056159c11b8a2506720f5437086a10086) (ReplayFast.packedGroup 5 0x142ef80ab1525003e54e801105c22a6c009800115362a5c548894f0022159400384b103c6003a009ca930971003e08f82870049001e54d8a971522001c5498a950c1220b40078011144e2a7400b856b0d1a009c5514007952e2a540078aa300222a742b58011039e0004548841f000e01fc009400f801e2a4c015400f801e2a5a00bc6c714a22a544b08a0d0e12014c0538490801f00045488a95083e2a6c55181f714a200440b48a9d0ad617344a78a31111a22f41d982e50c120ef40778493001e0d14213886d13ca090414f82e9016e00d432781b280030004551400b92c22a5c363816b0992263c30185fa80072a444238a5d00c500060008017153a00444ae853b1536035406b8a9107da000c54984b8800700442b1814713ee08b2000c003005a0002002c1e510bd000e001801b152e00140088a9d0ac6109c214886d02ce002a001c011002e27ac00d8a97000a2a4c2588a9d05c2057c512834d0ac61f9400e803709a6008c22083d502f202a405c80d705ea0f9c39d88f104be1d7c10e8297014a000c1bb810508ea1d044cc8405034208c4338402380362a5c002800a8037008c00b8819152208b200bc0170036001454b401b802e2a5c54a882306221e0438e881d133d005e00d802f0003004454e856305c2003422080d707da0d3412b8a970d8e28941ea82f50c7a00442b1834d00962a5c4168a9103ca258406e8671002e217c0008889043a0d8c00f852711a201b43dc80d0805f006c54d84b8805b2a6c25c401d80220b8425280b28037006c0088a9d0ac62a4c00e81470a7601440f0401d80362a740088a93015605d41a682e10ac6289400e844107aa00340bc80a90c7a035c17a83f107ce0fb401b84c1009602e439d88f1152e097c126875f043a067414b80a5098600241bb874106ea101406e80c2803b006c00540158ac607dc233805d03b5002e54b8011153a2a4c2b183b91c3e2a6c61683cb18822a443cd809b085e002c65b809d1a8e218c0a58153002a02ac76281751cbe38d401684270852104c3678eaf1a0a114c68d81fb037213a419f80f900d2216c71e85d9021e21dc4ce80e30436032c0c98edd0d66373c00e402d80222a4c2588a9d05c228942b18c2d18822a443cd809b196e054c00a80ab1d8a351c1a680370fca002468d84e901ba25140168299087e10ec43c81ff043a21b40ae402d9c6a30b41e58c4115221e6c04d842f001632dc04e8d4710c6052c0dc80f9054a2944304801112c20ee40ba8e5f1d5e1cac42d85d9005a332c10880691c7a043c044887702ae1acc0c0402d80222a4c2588a9d05c206a4422819f05f20bfc1e6863d061d))) (q (q (ReplayFast.packedGroup 3 0xb6c43c857b039a087427a829708d20502001ca9d000a00440b380d701aa0fb41ea82e106862564000802115222a5c54984b102d207c40388003097e13541e880068007004454e800502ce2a4c51282e112c20f541a1895908d618f45488a9700022234014804b0156149c00f87b5000613d44d889af0f7207340fc892d0849002600880090ad62a72004c4b915262a8c00881690962001454e82e1001a15841a180d707da0c1c004829706d2087443e4007952a005420f4005954600440038565000a2a741708a9b09722a4c0a38427085221b41594005953a001c5488a9b001e000446c88d7152e004403b828b071a) (ReplayFast.packedGroup 2 0x6454a8a2d153a031c54885cd00fa000c0498620800b1c0c067862080072a5454885cd108a28b402b843480030044000856b1539000655180110006001428c800900022a7417080be80072a5c0028a9d07aa0044170834312b211ac0b3863d0096000c41680d701aa0fb45068a25000222344b0800b080a)) (q (ReplayFast.packedGroup 1 0x2a8c54e834d153a031c5518019152a000c343838a80072a8c54e834d153a031c2058019152a28b4479800315361a8452884af152211ac2e680048007) (ReplayFast.packedGroup 0 0x2a5c0008003153a159c551400380062a74063851e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a004009000008000002000000000000000008020000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a004009000008000002000000000000000008020000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a004009000008000002000000000000000008020000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 77, 87, 157, 183, 204, 207, 218, 229, 231, 235, 242] 0x408a004009000008000002000000000000000008020000810000040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

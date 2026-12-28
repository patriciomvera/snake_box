import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc576)) (leaf 0x1822844e821)) (.fork (leaf 0xe615429813) (leaf 0x6704e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b21642a849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12689c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1736df2a0)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb215c23817) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 55 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x168eca592)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xba15422815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1161f5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1656c3298)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1aa1742a853) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d432835) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11718f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14f86e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639c718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15687c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642b849) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1111d3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c8e8)) (leaf 0x15629451883)) (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2b9)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1181df)) (.fork (leaf 0xfa1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x176ee65ca)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1ae15c29817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722d44c839)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e8ec)) (leaf 0x15229c52889)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1558fa)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c31847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14d86a)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x111197) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1538f6)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1706d929e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xbe1642b847) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15787e)) (leaf 0x1762cc49833)) (.fork (leaf 0x1b21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1422744c821) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd578)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe616c2b853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2b5)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1141df)) (.fork (leaf 0xf21d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1622b45582d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61bc3584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 50 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1696cb594)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431845) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21c434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x181efc2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a85d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x165ec4298)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba1642a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16f6d729e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce38c51863)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1887092ac)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b819) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1b42682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x164ec2298)) (leaf 0x1c629c51883)) (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1161bf)) (.fork (leaf 0xd619431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bd)) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1942a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1776e75cc)) (leaf 0x1da2b45582d)) (.fork (leaf 0xee15c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2ec598ab)) (.fork (leaf 0x10c15d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16c6d129c)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1857032aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1686c9590)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1aa1642a845) (leaf 0x15222414809))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646b859)) (.fork (leaf 0x10116f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x10817b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1508f0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18bf102ae)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce19c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1626bd296)) (leaf 0x1c22844e821)) (.fork (leaf 0xb615c29843) (leaf 0x73066))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x173ee02a0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1696cb29a)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1aa1742a845) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x10a16f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xd219c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3584)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1aa15429845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac33863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239454869)) (.fork (leaf 0x15623445883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a6ed2a4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c718c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14f8ee)) (leaf 0x1762b4558a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x102169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1568fc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a25449815) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1646c1298)) (leaf 0x15629c51883)) (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bb)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1776e72a2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1ae17c2b847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc29833) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11218f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x10815d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 51 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x1722a453889)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c436869) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x184f022aa)) (leaf 0x1762dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1686c929a)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215422815) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x114197) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746689d)) (.fork (leaf 0xe618c29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224446889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c71867)) (.fork (leaf 0x104a07) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x150870)) (leaf 0x1762b45582b)) (.fork (leaf 0xee17c2c857) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43b869) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1578fe)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14c868)) (leaf 0x10e1a1)) (.fork (leaf 0xb615c29813) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc35867) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1c619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x116a2b)) (.fork (leaf 0xfa1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x176ee62a2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1ae1642b817) (leaf 0xda19416825))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc31833) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d18f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0xf61bc3582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 51 0 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14e86c)) (leaf 0x1161a7)) (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437869) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1b432863) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15587a)) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021f43685d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f470881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4586)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xea1742c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153876)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16fed829e)) (leaf 0x1762b45588b)) (.fork (leaf 0xb215c29817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x188f0a2ac)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2582)) (leaf 0x1c62ac51883)) (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x118a2f)) (.fork (leaf 0xe619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2bf)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x152874)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11518f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f88f) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16ced229c)) (leaf 0x1d22e454889)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x185703604)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b21842c857) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce18c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x168eca29a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x10616f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10f1f5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1762d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x172ede2a0)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18c7112ae)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x115195) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132e1208bfc8993119c23182d68983083c5fd44bd80122d645d68be0892b2ac455982d2892726bc4d482de890b140433744818f822fe2226c6a50cc5112e5328a6f181d1106206840f057d10fe3e28bf888732ff435280ad053d10d60a2814705ad106e5fe86a901620a7a20cc9cf13a60b4a204c40b08120afa20bc3fd07f20afa20acbf909861046049810a87db10041ff82be87d30f341e982d687cf4204848434f869e3b721dec34f1db50eee1a78ed8876b0d3c76b43a9869e3b52182c3051be90e9e1828df2874b0c146f843a1860a37ba1cfc3051bd906760ce8de6873706746f24399833a378a1cbc19d1bc10e560ce8dde861b0c346e44393861a371a1c8c30d1b890e3e1868dc2871b0c346e0438b801636e21a2c3451ad10e261a28d66870f0d146b24385868a358a188c3111a910cf619e8d3887070cf469b433f867e34aa185c33f1a510c1e68d8307061634321c0c3071a110dfe5fb874486df2fdc3a0436997e61cba1aecc0317660d6e4a38ae686b302cc272813686af101c15f435586720efa1a9c2f30ee227643b243519dde3bc419d434f9da20004769434d914a229c45488ab05be270c4e38c0e8697082c5fd419f97ea066c0cf4349826e00bc09e434797f601921a0c09301150cae55b8ab905a50c766a0809f1a850c366de82f51b7d06766ed8ddd03372fec0cd819d17fa208c60143099b9631246e643059bd20be46f543039b52369c6bf8c411b01002e6b6800b06860d146d183031ab235a46bc800b068a0c446d183031b4a36346c78d7f1b0235d46b383471aad0c0e6ca8d4f18763542005c34906960d146b583431aba0d046a6833d1a7e0cac1828309061a0c74181800b211e4234667400b80163372181c30319d50c7618e8cf4861b0c3468143098612344a182c3051a450cae1958d30869735b46be4349868a0d0c1888d911b2635fc6c08d6d1af235a46ad83479a9235046198d42860f0c1c67b82ed19f10c1e1838cfa868b357c17b8d6086870c441a08d4a86230d0c1a2831106160c1c68e8d1f1a2e342c6868d0719f6074467c4345867e34b21a1c33d1a750d061a0833f065634ba1a0c33d1a790cfe69280031a4d0cf669982f31a690cae18283111a410c1618483051a210c2618683091a010c3618e830d19e50c7618e832b211a422c666432b8016336a18ec30319d10c46182830b1a1d0c16184830519fd0c26186830919e10c36186831121164224665431180163362186c30319cd0c2e182830719f90c16184830519dd0c26184830b2112421c664430b8016335a184c30319c90c1e1828ced060e0c24842908319890c260058cd2860f0c0c6704305860a0c1c8439085198d0c1e0058cd4860b338c181cbf519bd002e5f88cd080130024648800a86030024647800a85ff0024646800a85fb0024645800a85f7002463f800a800f0024630800a800b001460f800685f3001460e800685ef001460d80068007001460c80068003000460b800285eb000460a800285e70004609800285db0004608800285bf2fdc5f98c0a85af2fd45f88c0885a72fcc5fb8c06857f2fc45fa8c04857b002c5f680088577002c5f2800885732f7c00542b797b6002a147cbcb00150a365e4800a85172d8c0054287952a002a13eca91001509e6547800a84ef2a34005426792a6001a132c951000d097e4a7800684bb2534003425b9296001a12cc91b0005095e48b8002849f245400142499222002a123c82f000d090e4168006846320ac003422f8f56001a102c7a9000d080e3d2800684031e8c00341ff8f42001a0fec75d000d07ee3ad800683f31d6400341f58eae001a0f8c755000d07be3a9800683af1c5400141d18e22000a0e6c0070e1e00120dbc0070e1a00120dac0070e1600120d9c0070e1200120d8c0070e0e00120d7c0070e0a00120d6c0030e0600020d5c0030e0200020d4c0030dfe00020d3c0030dfa00020d2c0030df600020d1c0030df200020cbc0090dee002a0bcc0090dea002a0bac6ed001105c6370800882df1b7c004416d8d8a00220b5c6c1001105a635f800882cf1aec00441658d7200220afc627001105763128008826313ec004412f89ee0022095c4f5001104a62798008824f0d6c002412186b2001208fc357000904661aa8004822f0d4c002411586a20012083c34f000904061a6800481f70d2c00240f786920012079c30d000103c617f800081d70bec00440e1836e001206fc1b5000903760d9800481b706c400240c9835e0012063c1ad000903160d58004818706a400240c1834e001205fc1a5000902f60b68000817705a400040b982ce000205bc1650001025e06480048113031c0024087818a0012042c0c30009020e0608004810302fc002407f817a001203dc0bb000901e605c800480ef02dc002407581120002039c087000101c6042800080df01fc000406d80f60012035c079000901a603b800480a301d4002404f80e60012025c071000901060378004807b01b4002402f80d60012016c069000900ae0178000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbee17d8a968f3b0bd40b944fd85f613f23cdc2f910611e56179808a8227044c5fc410b82162fe2086c10d17f104460888bf88f130bb4018421184222fea2c0c581180516262c48c028b0f161c60145858b0a300a3c0c2f9037108361068bfa80fb000c03e477f85ea2042151c2a317f90a961528bfc85430a845fe42a7854e2ff23bec30117a91dce0048be08ec723645ff476185e61d923afc8db17fd1bce46a8bfe8b3723445ff439180121bca1c3c5970b36303219fc391070e36c46d48da70ebe0e1c6d883031b4e36a46d987f31b2a36646c28d6d067d1d7e0a68bf8870f0e1c3af8761070e35b419f8d871ade0e14376831d07060c2c37f83811a0a30946834761870e36046c28d6d067d1d7e6bf8d851ada0cfa3aec37306f20afa3adcc030d62300c0cc86c28eb3036406b82be8eaf2fe4473877b09011d565fd818d043208523a9c2e900be04da3a8c50d057d1bfe37f8d188a8b151482a47498a8a414a1c3c3871b3d0c7618e8d448ddb1bb46a9474597fa02cc174829e8e8740c45aa90328e83061407082728e7f3d041ea8f42841f0bcc1fe820e8e7b39ec4568e7c8e7739ec4598e7c8e670bc427487e702711cc64ba872d008a2fe2397c34905ad1cae75b82f11d691c9e7448e8b1cf639f47378c5f1ccd1c867a089b11e851c7644c8bfc82132fe40858c3f02111c6e19c8588817306642c340b7817202dc1a5471797fa0a9c14f858700f61a6238ac4c90e270fbc25784328dcb124c37282de8427084c5fd471185e22fec309806506951c3e0ca8bfa8e1b2e1c5c08c0e8e170c8c346854c8e13285c5098c0e89af2ff43c984d68e0f182c0df85da8e0b2f4439842f185e22fea381c83f10820b4a380c5090bc615322c1c58318051b0e30986c287170bb438b43438b1e145a188cb3912ed0c365fe881f114e2272184c9d913aa0b4a0a0c13b18720502182c46508c230320cecf4107ca3d0a005c3090e020c140ce833d1bb20c340058d6d062235d41c583031b11002e1c58303068636346d0800b1b751c0637b8e0286133854709870106123812380c33d1baa0e6c1d383938dee380219ec3930e020e1c6d0833d0686363a380cdb7070e36746ca8db51b52310c6d34387867a362c6b6833f860e35c219ec307062235da183c3870e021c0c19e833f0dfe0c1a381c31d1a8d1c063768d548dff34540338d16800f3b0c0038ec48dfb3bf40028efe8df73f0c2748fc08df3409c5a09028871341c41809072868b41e4004907a86870c446bd83450dda0d0c6ac431187121be418e83108df31bb46ab46f79bee2ffc4218df8853f0a7c5fe46f589fe13b2378c18f0432084a377cbfb043a016426042cf9cf60b3c73e46ed9a9e02d46a846e99b4e36a43ff87f905bd01265fc872d17e20122107c0950115082e528871f12dd03065fd820b0182083a373c2f705ad1b9649589768dc300041b386e08dc71db43b8877317f219f4259831b08551b8618c830e8dbf2c2c57846dda00e169480446d993be1dbc3b246d797fa1984367c0ab05ad0d5e201835685530aa45fe46c980ee01ec13746c7812e021413746c588a6040422c46c3867215fa360caa3154a0b4a35fc7ed05bd1af61198235057d1aee3e18bf88d7330d413946b7830208640f546ad855e060413a46ab846a022a033c06717f51a9e2f2850b0a991a662c8859305ad1a3e1e28c2b07911a164e089cb05bd1a0e33e85090cdd198614f82a50186197615882d68cb7027408546558fee303a325d00715fa402231fca2714560b7a283c63f0a0e2c8a31fcb23155e300a31ec68f064a2b342a7463b8306145a31cc5930306154a31bc589189e160a2afc3f30abd18d65338a73181d150e35485428c5f20044018c0e8c5b1dbc3de45a197f616843058549077e082c07d80c105ad13d64f684f48c57415c35a90588c5322d44578c0e8c4f124c16f891f12e918965ff890310da235a311c8ed11a51886346842a8c3f3134108461d9172303a30dcaff160a303a306caad15560b4a303ce311c8d180e73d82b51cf9180653a8a3e89ef2ff440f84f68ae314042b845fd8ece13ea2fbc68304e517be2d58c0c8bd72fec10a8c4f098117866018bb3092a2baa2efd03b05fa40f22eecf8f08d23e422ead00720122c2c58682de8ba30ba40a045cd87e6199a2e3c3f30cd1171661b813a8b833d947bb45bd9f9a0bec7e7459fa0b6167a2ddc67f0ccd16d64518bfc8b67142433245b191ae2ffa2d0c60b078515062a090648b3f1504831457b95ee2bd46074575960e303a2b9cbad1746303a2b8c67d0cd915b63368c5b0cc515ae5768c028ad326144b84567975a241c5f0456590722caa2afc67d0ccd1576340855b846e19a22acc6810cd1155e2178c67086115265fd860b0981151e803859520111516827868f20a1150e11b866e8a83417c17f90608a7f2cfc41c8b268a7b21dc43a82d28a5b27a4296453b97f223b43de453998062aa45738bb50a6b02cc5fe453395522cb21aecc0315520d72296c9e705a5085610a8bfa8a4f26ac4d68c0e8a2f154463385528a2b08dc33f866a89f727b4439876489f32ff443684f7976a226227ac9eb05a513ce1e38c6b078513c617f86c689df2fe452887bc86cb0d941af82be89db15342aa80db0b220b5a26bcbfd176e2262269c1990afd13365fe818d0551) (ReplayFast.packedGroup 6 0x1a8c601491382f606543ce47e5880e034c3f2491182f606ec3ce490f97fa0ac405582a292172fe447387eb0eee294424048998eb2226247dcbf90ef21fac24048f7953a2a7c16948f5924e1eca478c83911b91ff63c388a90b6b16d465087b8845324943fe4223844608a426448ef857e1af40b948e185e21e8246dc21d007e1f0a3a8cbfd054e30f4154461f97f6187c260450b8a161d4232dcbf905b2196a172c2e505d6303246cc8bf113602642ab48d7830e17cc191870b1902152a46ac317061d234e01a80d5037a1e22465c337061d23260c181ea918f090411f82be918b19fc11d866491870c6c18748c185e2166a45fc219043a1322459c1c10b350b8e17187a0915f064c3ce48a38a36146415f48a18be6061c44fc1e318a2079244ec1ed1137086410e82d691331374253489790722cfc592488b8a2219f433746378c6e300a3f2c0b101221f92433c2dd0c490df601f821d03d10dee1bd837d057d149e29388af092520be4a087b2904f17747cd411397f2044c618810c904b3f9c7fc43b59fba3ee41da48239ed63e1240ecf6b1efd205e7a38f5c800f001c79848159e363cc237ecf1b1e6d0ea61d486fc90273a0474a46f78dee39aa408ce551cd5203e72a8e70873f0e7c723438d871a388a406ce091c45202e1c68e1c9013382470e4807900e209c7d348078e5620947cb472b872e208c7c04397872e20747b643978706205c7af438386a220547a44351800e1cac799400786a20e0c1cb80071dcd0d461a88f1c8707201c1c188131d59201e3cc88111d2d1e663b2880f1d051d9637b880d1cd91bde37b880b1cad1bde1cf88091c910e7e1cf86f71c650e7e1c6839f1c3d0d06179801307da0d021c6c395071a382a018c00f001a0bb4030836500611d3e2748a828e9b27a43b682f310ce1e3c3b245fd85e61e0c2fe46f9950e1d3a36dcb5d0e99177e5e2879887cf2f4440341a18db60682183c307105d0c761838d99063a1be46d74395860e0e541f38d9a8a8b177c2a2482b8bbe20aa37fc6ff1055221680290169107400c80b4875a00a4052438d003202921967f18ff290c73f8c7f848539f163e82428cf8d1f3d213e7c58f9e909b3d947bc484b9e7a3d4a424cf3f1ea5211e79f8f54908b0e94793434f9d420d3a421cea3069d20f673c8e8c907739e474748359c9e3982005c00b1c7d20c60058e3c905f36641ca4307905e0c1c6b9482f9ade361a1a2d06906890e9e8338344873741a48364393a0ce41b219ec33d1c4d0e0619e8e2480170cf40058e28867f0e04706433d905e0e4c1d3839b067e0cf46eb482f87023842416c3811c1d0d1683583448a8341742a04545a09a1512415d04b0a891d2682487489053411c3a445dfa04a177a37fd0230bbd1bee80f86fe8ddb406c37643bd9f7e0ef21ddcfbd077516f67dd85bd0df63f1a2dec5bd1fa5209e7c988259efa208e7b4881d9eb6205e7a288159e5e1cae1a88f18874b3bb41d243a19dd60e821cccee907311bf6772839686a3001c39586fd1dc60d4477946fd8dfa3c02395cf0b1e190d3e759834e871f3ac41c743859d5e0e121d4ceab0705001e40983a9000e3aa43958eb8800f001c76348139d26204673f880f9cd22036729880b9c8a202671786f79c360e7e1c68e06872b36b418e438d8df21bdc1cf83951b9e36ac1c646f78dee37ea37ccd9707cf35bc6c1430b9a0e0c2a1c4cd0506150d161f38345071241da1a2c34520fd0f9e1f386f9071241d237cc34520f9177e2ef90390df240ba2efc5df20851bfe37f90370df240b237fc5df20811bb637690350df240aa376c5df207d0ef61de86fb1f950ef62de8fd687770eec37d8fc8877716f47ea43b5876a1bec7e243b58b7a3f421d2c3a5076a0d4477d43b58dfa3c221d2cf0b1e290e861d083a506a23be21d2c6fd1e0d0e867858f1287330e641d083511ded0e8637e8f0487333c2c7884397872e0e641a88ef487331bf478143979e163c3a1a7c34f072e1cac7604397800e3b3a1c7c3bd071e1cac75f438f800e3b321c2c3bb070a1cac75e4385800e3b2a1c1c3b507061cac75d4383800e3b221c0c381074a0cfc6e9839887031bdc6ff431d863a0e841cb838f1ba10c7637b8dfc86170e14376831d07060c2c1c086fe900301145fc46618cc22ff2355c2f3015a1aaa0b9c2f5038e064c0b946df980624f436f47fd8002250c48e476b85e61dac3b2477585e61dd43b2430186022f52045c2f30122022a38dcc030d461c6a3fbc2f50a0a05f40b946e3881a1b8a391c2f3019a02b404546d98e4625d235cc2f30db11ab615781810d721ab23f3c2f30162022a3f2c2f30d5518ee2c9863a8c630bcc04983f5011518b63168bf88acf0bcc3b244fb85e613ea004c0090acd17ee178890a8b2f17ec17e859707b218c23edc45918da116a3ecc85f06a51f2622e8c3908ad1f1608a81210aa106e617c8593031e08640c181b88f87079c62281e88f8319ac63e86668b8b171409f47bf91aa2ffa065c2f7019515fe2bf8c028f7b22845fe47bb913a2ff23dcc89f17f91ed644d8bfc8f67000448e47b195d2300a3d7caf118051eb65758c028f570bfc5e747a995ce300a3d3caef18051bae18086ea821f043c5fc47a58f7a2fe23d1c7bf17f11e8646b8bfe8f3f234c5ff44bd94e612f2187c001061d1e5e05a8bf70f2d))) (q (q (ReplayFast.packedGroup 6 0x16542d68c0305ae2c2c5804b5b95763fb25aac3390f912d2e305834a969323a45a2877c968f318c2174b4386422c7a59dc137187e04e259bca53148e10ba59ac86d16532edc5bd4b2186761f2222bc45918d2115a58fc433186210b24ddc94513752c4e0d381a316262ffa58ec9030e392c6605984588b432fec2d08bfb00ba182c1e1806d0a912c5e473877b0f492c4e47288330f3d2c464308b8d16f52c3e4368bb516f511ce001847305ad2c160ca857e9603000c16f4af9928a1eca553caa711e92bde5fd82111852084a57ac17b05b209b22d0c0650b412bce1f08c0c95e32cfc5974aef85a612544a287b295db0ba41a54aeb95362ecc5bd4adf95362b7a574c069009607a2573c7a105e20852475cbf911d600ec0864ae58b620bc42604ae1827601e409b4adf976614b45bd4ad7821602040864ad389ca02cc22946bf8fd61afa568c1490296303246ac3f1066e2352567c12705ad18c605886308b6719f42d94acb8b220c7c2a54ac3810e02041354a5b946a0e52508c67f142110a62148c7908551bb6340842a8c2b2fec0c782190421163e52d8a61181d0cfe0c48e1917f638144f8833f1c4238d21dac6150b1e0ed21c4c3890dd916f62c785bc905b062441643a9933e0ea21ccc99f07310e864cf83a0908b267c422438183120e02560c189067d0e36185818907190cf60c4833c872f0c2c4cf8189072e3dfa1a8c189133e0c2c1a84007861606244cf80068def062418586f68ecb062418587648e570c2c4cf81890e550e0e1858189133e0e0c7ae480b861606244054799861606243cc8e94872b06241858394860706241858302906b002c41a46ff87121bfa2a2c3890a8920ae1c4882a8df70e2437d48658c2a2192431c61510c50eee2c783ba877b163c7d983bc957f18547ef4abb8c2a3f8255cca610ef92ad619b8452809f079402781ea95670c8c25783ef08552abe0cc82a6952f180c7444111822230840874a959286268a549c605032a0d2a548c11705ad25261f784c90aad21e64358879129111d673d82cd1cf911b6236847518190d9e1b3836d057d2a3e4368bfc8ab71aa42ad4a8d8966155a545cda90fe6369a4fdcf670bba27ea544cbfd0d6206641504a8797fe21b45ff86251206328c468439f8616062470c839e95070f3c1e88c0c94ff29b451f4a7b87d20cbc1e44a798332084a504c68d141129ae39f8f3514bb3c5c78f4a599e963d3439f8f171029295e1c490011416221441586fb148b1504414859f148929563da8ca70e390c1e481886b060d29363818b2293f313641f784529063182c30c874396722cb2347c68f0675002e0c48831001627c470b400b8702002a30acfd90a3a3f6a0c4cdcb031237321c4c743180618545fd430b861627e45fc872d0711163e7db8fb50b1e29265318bf8948b41bc1a24a418f1a1d82361c18703c9015e02b80330f1115c63618c02898b1a8c2b844bf897e131460648c98432232251ec9f3116a0b5a51dcbb515522dea51cc33108c61f2251bc91f12721eca51acda9029a369a12ec25d0f4d28ce19c84d908b928be0308a2a945b2a845bd4a2b806a1e22514cbf90fda1c944ae87f199361e8a3f7c7ef0fe2303a4aec95d17f1289e04f877b0aad015601980550f11289630285da93b72ce44ed4a2392ea25dc3968b4103c9159e3c68566943f2d044b84301967a0c0250dc31b1431097e4b8825f12dd286619a830e942f00e43c4425d84ba1ea250ac0df05ad26764ce897694270f6c16b4a118d4a19ba051c0a30119282e80890130a8e3fd47fd492192421eca504c09d137108b6715822d1c59281e0cd87bc940b39ec45b8e7c8d0f1a1c37549fb9ede0c767c18f98860f1e3438e4303860e0c0c18e49f98712011418549f79e3e3cd24fac10f0096042a4f9c09908ce155a4f8ce2b044238b223ccf8f08f23e422c3c2d7113600ec0f345839806160c635858693df02cc09b49e791760b7a4edcb41134d271e7288e5893770cec22e49b9830e09b24dbc67f0cdd26d609f86c5086926ce55b89a2935339ec45d8e7c8c7f3e3c31f8f90934f061c2a949a5967e2c924d1c9250f6526861bb8371057d267e76f83251dc125a618d82be8b1f3ed42638fb689af163c4b44231976e1e4c26b82310f71262e452898a933b325c4ba499197fa229c49e4311925e0c424c5c8ab181d26167c38f9a811b02343ca498185e60afa4bfc06311a525f60af8c0c92f73fb47ff90108c2b40c430a903292d3163460649419282249c55187b2915322a416f496792e232bc4b949658ee21d824a6cbf90e4a25c44a681fd19361aea4b1c76d0ec1091e12382430f79258659c892f03f725bc0fd897692bb1c943f686ba92b71a0433249598bca1c1a4aac78f0ec123e65fc8a5f0e522fe43bd88f90f49254e3a2894f12a3066c3d4494f97fa1ac40cc8744929b07f40fd87a292972fe43f5877709011ff63fe8bfc9293198c3548bfc81ab034c06a82be85470a8c62682a4927f034c06a88a2927b207c3de493b969e24d65998b2c83cf079c62381ec916b0c8423184328a4f124c45a852692671aa42ae49318b36328c3d0492b847a08ec1bd491d8e3e0e2a48dc2dd0f4124665fe82af031a1d420e1c1c3057d20de26e80d1094d20ce41b883305a5245e2828503057d147628e8aaf180524565508a990ada) (ReplayFast.packedGroup 6 0x204c1d44cc3864619f42aa4751818a03843a842758cba0b5c04d8274987b116c61e845c997b19fc1394cbb8a1219fc4d34cb9830607a265bc2d30e221eca52dc6a90e8905ce0bf81728553197415443959ada0e5452d45c78d52171a65acabf1e7132ce4f087b2934f17944d34caf813e09b2656c2bf194f02c42294ca58a121b5420289b69947320c3344c9f90ba217c1694c9d8a1220f2545c86f17fd0b0e1f482c315050e561ca83031516365264dc71f12e92c1660188a306722c12604c56b196e1e9a255c4ab181132665fc814718d1325e23380a90fb5324e1c28e851d31324606e82d6991f0fcc6464c7988a631e422a480192ea288c4004c8d899228e422c80a905ad322e0be854c9913319c16b4085885602142194385985e0e120c4cc2f03110ea661783a8871f30bc1c74843985e210a1a7cc2f069d0d466178350800f30bc0034383985e0e0a640c68d030e152c640854c98ff294451f4c7786520c3a63acaa916a62cb2639c0d900be1e22339c6730cf22f2a636cc0306721c6c062857e98d719e43754c6997f200ec0894b2993c62ca2038c07100ea0a7a633c45d00fe114a631c8e711b9022e11e840b015e022a630c1850b26154a4e3ce890e4e1cf44e34c5f80ca05020b2c16702ca154a62ac68d04d92af65a08abd0a3a153233dc67b0dd5314e60187a9197a1ec2412d00d201e192c7f288249857401c8048b0d1855312e7a08f43033a284a624c00505bd310e0628588988309cc13782dd013e1e9206dc0db0aa90ace15982ad181930fe7a086851e8530ee3098065077d30e65a08b24986b1c0c5ff485b90b628ea619cc030c26134a3fdc0b309ba114a3fac7f50ff61752618cbfd175222ae45587ba985f3a9c16e8ea4867b0cf470c8e2087ef3d641fb8f569857401c2ca900898530cb422e811f078d309e190854a984b31641354c23807a307e01681ec895b129c25c84ad1819307607b81010861306e093811908612cde5238a53166e045c215441197f20afc06a841089a7300c35284d2945f0714517434196020d025e7c06509be0efa5e5c21f043630325e4c76f0ec1032e16b865d01362f245e58bcf019530665968ca516450d2626e83488ae3300c2b88613067232042c04c17805e01a41064bbd9c0a203471a8e3713e2385c4044773977a1dca516cbb510b62e2c5164c1597861a8c3d44c13924a0c243d948f1920623c2608c70312062372605c3470695302625a8c0c980f2fe43bc87eb0d7508ae1398c3504e90896112822b09912aee73d82c91cf9267e2188c3508652196481859a907b19fc335483b907a20ec73d8e7d1ce6399c62f8e6490c7291c4eb8a3e84031e8c10087a4900f004400b83570666136422947179e8227247a145bd86ae1374362872e877b1c5c60143b5877a0ed21ccc3bd10c50e161c2839887030e0471c433d867a38ea1dacabb10c90e9655d8fee861716f47ca8faa83130ed44cf830b0312201a1d0c3a1133e0e947944be387423c9255fc3a11e4516f62de8abe87773ebc1dd46198c322fea5d7c01517c525960d58bae835306a44b24a1b8eba0afc2858b60922b147448a43f986e20fe450d4b9b94be2e6a5efc9d117bd0d6e1ad8c0291d7239c4754a2f819e28ba549c1c7152508c61188bfc980b140c50d4c0190be1dc43b049138376244a114c9d504512fde2818337118502e660186a501710d06006834097ab017c5ea435f8a320d7a5fac9e512a92a9e4f58aa68b2b16bc2ca476990b21da43c18760860f0c1c5fe46e18a06100c19b86e0926324c45ff480d905a203227dc76f09f52fce1f784d90672116a27dc79109f504f6053813c97e30fbc5194bdb90b22f6a52aca5517f92fbe4978b3912dd2fb603183be97371dec5cd4beb8e4a25d25cdc92f1736280a5f4c18704d52f9e28e8aa90cc92f96031878897c7228c50c4be1967e1ca44b7481993a22f823bfc8190efd1df65cc877c97c30cac5efcb8d10b62ca25eec50f0a220afa38cc71907152f6e3b8870e97b3137c2534bd7827a30a409f4bd5819e06f45154bd38c96300a5e8c3df176230325e7c07700f609c25e6c8ed17750a8e1518bfc9797021404b8270979302040438270978f2fe42408c930d7521a6435886905a52f166d481511b4d2e560408b94977f2ffc16e8bbb8de632ac3cf4bb98a8e17546014bb19e820f8c7a14baf8d822eb649487b287bf3d0c7a083de974f3d0463b8f42974b0f7c1f18c0c97471394032813e974330342ff821f09812e7e5ff886b173b2ffc3d082f112062fec0328138972b021c137466b8cca31ec3354b9197fe23fc47187a0955b20fc5568b22971f29d45258a3e96f32d045964b7783da309c0f54b75829a1fe45fc41919806164c0c8858296e321643c8896286b72d4c1ad4b6f8eda2164387411182222fe24b2c41912c92db608f82d6810709b4041827296d72ff4732873d1cde3a1252dcbf91b02296a4bdc6fb157625ea5b4d0110df51bc63788bfa8cbb0abc32e4b678d0219ba5b2c6a5046e1f02388c9e113ca0b4a387c9e50f221d821ffc70f0e210d7e1ff831706be286237ac68d06421bd21c3c14902960e1c21a47279d161c9c7328e6e8d070fcc354868296c70f1463483c296c30ccc1f888c296bf28144d482de8bdf401c80486dd0bdd2d7605787949603033406782be8b2b)) (q (ReplayFast.packedGroup 6 0x21a45208bc9016a2f5c2a18136895718646a48bfb0bfe30b44208cdf1ab219fc3658187155a2fe40ba849b092e12842528a451a02152c28e86410a22143c25585350676304c16982f30ede2f743c48cfd05ba30a46ab4535878e114c5c78d2f1a8214d22ddc15b1819150e17881f705ce246c60681ed02b61cb435d44ab875a11746b08d64876708f43288c89057d05ae28e8aa90b7504a60b58c0c814b087402887c280d313645fc8c030c3210145ff8bfb0bfe185c6168d49108219fc0348b410be22cb428e8aa9155618342a188c510f233e4179876f17922ff44d08a41016a32246ad88990eb20b9c6b4813e80d318646018bff1ab2061c33f8d4910822ab45fd8c2d0c2e17fc5fc8d4f080a1364522851d0a22143c2a58d0100d208dc11e864717fa268461482db1ace357a034c1871a0219fc2a58a450a1e144428e8c2d0c2e17fc20284d918060ecc0c38d010cfe152c522850f0a2214744208c2d0c2e17fc5fc840509b2300c03481871a0219fc2a58a450a1e144420284d906c2236c6a984ab113101a603482dd05b6357c1148c130676358460681291342128c05286b717f233f404f8b5c8d6f1f0c44d846b015e116a094c4d9078e04a444c4069908230b45fc84d914961adc02781eb03ca07dc6ad89250452304c400833b11f2020c139826d05ae01a41ed845b1aba0f1a1d9cbfd0d52355c6b189a10766329a6b1c2db108210146b38d629ad304ac6064c8986660c3a614c8410d6e013c0f581f71ab608a46098c29067632226b3c22918260cec4dd8d61078e35960978c0c9ac70b745fc870305e61dbc15f8cfd18e5355e5fe86a9080a13640278d56814b11b4052845a9ac31a540b5845c9abf21044348d5b05e2246a6aec06f134123e65fc88e711f1356e42088690e060bcc5e48567057e02d406c81369ab32a643a14d5797fa0ba45fe80b30cc1355634a86750cd119ee16d867a9aa71a542d485a702d6198c16b8459006e1b224dbcbdd136d354633f81870be62f742a64d4f9806186466f8d489a9b17cc5224d4b81ae02bc09b4d4996462c9c2838a991a8f2d045224d458a222f741b38cee9a8716b42d782d69a83061c30c851d149a2de4179886b17922f7405a805f026e0bc40fb891b03d51b9624986e49a7f1c944b84d3d95322d4c3a14d3b97ba20f269ccf711f0617747cc4d3797f6182a69aca7517311dfe410877e9a6702a45eb4d3185a61ce41c54af195522bc2697caab15292bc641c8af099bb0b9c09d4b8d847e337242dcc03103e2c343d84037971a216a018c037006134b60598b3a9733291c51f4b9397322e4c607478f8f1e3002003c00706a2205c695c73f1e2d2c465548bb3162134a640a88169a4f249457c4d2597fe20e4430879e9a47246436b4d21800a1afa68fc0a705ad24e60bf879c924324e449048f190da23c2689c86b1a2534765ff88390f3d346e56881409a3308e43cf4d1783f21202330c6c50cc1259e4b38c029a2b292c3d24d138f222f22494c70314b120be4948aa3105d34463968a5f125e25ba687c76f0f1e1d8252ccb39165d25f611d817a8c7f3cb47908f3514b118d64e6897c88f318d451f44739f1e3e4423c84730c7d159e3b7856699d30b744768ce88e6b39ec1648e7c8e331cd4381871905a5343640f82de82f705ec3ce4d0b880a15b24b3cbc106b5256e1fd895a8dcb259c39286e4978f2f1c35d872d03c9014e019805299f72c0c5848c0e99b7300c67d82d2985f1c7c3d24a578e722472412cc031fea3fec41248299052167a338c6710cee303247cc77b11f233f40f243f785ba1e7a0c4c3f71ada336c0c4462b8c56295a1cfccdb1ada0e7a40bc3f7102d21361fb884c8b830fdc2e0438d9ada0e321cbc3f71ada336c6178396800f35b466d80068def35b466d86f68ecb35b466d87648e570fdc66d8d6d185e1caa405cd6d10151e666b68cdb0f310c0e6b683028c0f336c303483599b620d2005ccdb0016393c73145418c5615022cfc62b0b3d34261fb8f609a0f336c7264d0599b6392a681c3f71ec53406168821b03d533fe3818b2e99fb297c39687a499f7183441087a899f319c434a866c99ef251c3d7405380a61e2262ec66d18ba19922e1c5c30b6e172c2e4870717f522a645388a899eb029c09c4cf382fa1e72678c03901b200c2677c03918e529160c3867f0a9925f65258a7e870715444be81698a9a05a42a841678ce219b40b3855486a3336c1fb8d6d06a2205c5d38382905718ac4158a4499db014402584fc99d7180c7324ce983022ddc06e827299cf3a1c728881099cb0bdc3424ce3805a0f2a670cb3915422c92034c12701c20b5a017c02f00d217aa271c4e3072131560c38c54974f2e9c796462b8c563384601905717864162315c62b17f9338682b86b320b11c9e73a87268acb0bc43d04225967e1592111c223044a0c1221fc481192a10fa0fec1fd12e90b2616682c905ad337e0e08bfa99bb05f44574cdb9c8208e47214a9797fa399c7398a9690df19f41fd866484732ffc437823917f9336620286a90cc5335e36a83fb0b652a2e545883c99473d044e08f428cc7328c3314cd582ae04e2669c06905ad326e52f8c9a99a30ccc15f4ca58d523292667c2f10de533365ad8ffe99971424664c6a90abd07161918700838707140e142758d5a09d2663c815198b) (ReplayFast.packedGroup 6 0x1fd611b87f51b7d0c9e33f8664861f2ffc60180690c322fec6168bf9030e19fc55e8841061e1474554860d1a262ff411b86a90f810c3e19381870cfe2af44208cdf155a2fe447e8cbd05e61dbc2888bdd13420c3c4668cfd18e50c9e5fc8a5f11ce1dec58b875719fa1c7c193851d155618346e08c9f05e6258c3c78bfd016a23846be84df134204e409b879f02ae03643ac8cef0fea3722193c8e7155a2c8c69388fd19be327c1798d1312c61e3c5fe80b5171a372a187c67f030e2fe46898bfd046e1dbc1798bc91a1e02d426f82e9026e1d5409c80d90fea2f744578b95057e0c3c19382d71136012c0ab8d6303cd372e47084df18e61d5409c8cf50fea2f740ab8d7d05ae0afc6e4c327061d371e21a813a9b8b0b743cf4cef99be1c0c3aa8d0f19ea0b5a1b6c36d19dd1aae04a86aa92cf300c41089668143035c047c0a1011d1e660de81bb057d0ea63cc83a899df06f46774dc38b52169c16b48a7914e401a581cb03201133d60a88cf48feb103c3fa42a7853e01ec15347f588822f746be4655a00e402458490090baa1fd45818654962f2c5c5fc4dc197f22dc43d2871f0c1936fe33f86ad97ba1992065c6ad0d02032a6dec6a91a4536ee1f482d7064e0f1a6dcc67d0cd536de5388b98937319fc4dc48fd9a4e0b4a3beca5f167a1df2407cbdd1489181e303880e8efb23f43be4db594e228fa6d9cb5b1fd23ffc7fd9011201a167e37d859e863b0c741dd4c2183d630840f4433f867e34125decbbd1a0934267a68d089b63240c33d4daf86761f926d6c2f10ec536ae44d81e89b4b12dc1d14da397f638644f883509b432cf447e8ab8988f137409984528e9336a40ab8da68e872a843a1459f8a8a0e242a087490736167c1a2440b89ca102a2aac555188e153a6cfc9010f41363e6c787031b3512e606886170bfe30b4568813b05e2166a170c5f10cee12e417086ea9b3b14445ee89a111a5366e42a8864870705240a5838308693666568813a9b2f239c3cf4b8d86ee2e344d04d93828e364610e807c9b1f1e346004d8d9b4e16ee0ac85ba9347268c3814d8b91522224443825c9b13183459147fd8ffa264416f4d87880a198a6c2c2f91895360e3f7843e9027204c1d446e7a00e40242ea85af0b5a1b9a003c6e9000d2e365ee8b8c9afb06ec5c64d7b85d204da6bcc0b305d22cea6bbc27d05721f443a7462b8b5a1552094cfff0c5622147f48fe50c9604a2468c90311a1320e1d28ffe86ff019c1bf485797ba21ba409cd5710251dfe42b877e8aa31544641854a9aeb3ffc1dd8b5a9a2f345c3d24d738d2a199a1c1c183070516565868594812338145fd8e1913e202426b8c03517f101a60348bfb0c251a260c385f10d1215326b7c61915421d0a6b2c89b03cd11de26e8d6488df3e3c7c8846f08ee3032685c6a31a1535b61f7830508b9308e0198c230f11352617c82d69a8f21646a34cbd8e86351c5964cad9d3a0e3a33dc85511ce1e8225ac6cb096a19ea653c70310d2240c2cd4b6d830e32f255ac6a3057e102455a406d80da2db2465ce351a0921665938cbf16450d9e1b388ca8fcb0d5c656440b881635922e6c6810b991e0e2058ca68ee31dc442c476b88122ebc15f464f9e9634221acc2e906b1191e11b86a902d505be3c1876a812320243034069980618640348cdf1a9101a60348c030c3202440b78091094105be33f8377080a128c1b886470a3a2aa45f388c502dd191e0c3867f1abe022c5ee44ad847605be11e82be81232ffc03482d9180618640b781870cfe2fec30b8c2d0bfe234c04884d91a922fec0c388410d2a31ec32382f301a618342568b2d16823402048c4050c8e08f404887e50cc609b401b8bfc8c8f19fc5ee8d5f19122aa446282be82eb062c488416f80d22ffc5fd8c2d11a617fc0ba82d9180618646ac8aad1a9221040c3867f092e191c28e8aa90c1a2914179816f080a129464482bf04762e34488866717fa066c103869517860c1c5688c5e8c8f21045968d5f1682193c5ee804f03d6191c179833b18261c0a6b5c045008625ba323c54d0a961904323485990b229026b4c85906a5359e57481429acb02bc22946e594be1b92501c86b0acd08be1178a029ac70b7421f42a198b20a82622c1930e89229e6a19008903721b42cd479b903e2bec40d88a70f352d763ac8b5c84e309bc622827082db05b43c04d618c0e396a55ecb23157a2c9a6afc743165a2d042a64d5d85461b1432e4d5b86761ea26abc6071021354e1f78d4f899214d26a0cf411e861c5c4e28c0e99cf0e24663c7490b3d205e6638816936f1aa44db4c299e820f6c7a1463f8c7e342243cc57316f5200601c87c28d9f0cb41e683c68d6f1cd40028b5e8c8f037c2554543800a1ba21d9cb5b208a0eca1c2c3851cb63a647328b6b1cde339a29ac45d08b20cb436745339d320e12047c08f0f2912ae22e8c67159d126e199845287673ffc094d0110df620aa034cc0300d22ffc30c8d4917f6210466f8d590cfe1b2c0c38bf902ea126c24b84a1094a292c61685ff095608e43218237047619441d98bfd191229142a7878916821cb45968aab0c1a356c3b78bc90ace1aec05a8bd708b20b9c0ad8128895718646a48bfb0bfe30b44208cdf0cfe1b2c0c38bf902ea126c24b84a5149612ac5a08b2d0a661474555860d0cce1dbc354869517fa)))) (q (q (ReplayFast.packedGroup 6 0xe2a71cc33b128e2f3a271c6af09c537d667a8df482e708cc0b94e37857e1af40b94e3591da1e7a719c2e917f9089e11382d69c630bc47144e2f80ba0f0a714c8ed0f7d380e49b87b2839307247014e27818a037c57b4e2583360d2a163c2cb058e0b5a155c18d0555388e5fe82e91c1d244e11d891298db300c3518c6c9a5b01941748d2c8ec723fc3b14e1f829613f24e4c9c9181d38760c782169957300c4cb898f04b11ed63da87bb19562ff24d8c3bf079626c44bb4e1b80c62d8a70bc69f1819058e0b1807c9c2b08dc35486669c271a7c2714e11847608f43ae4e0f97fa1a940cc829e955f2ff43528aae9c1b239464f879e9b7b36f45fe47078bd21c1a705c49515f1371e0608dc69273071c11d8195127123c660186a311e138267048c02822b03dc08a83c09c13063c2c985829a5b13946964e079c0e1b5a581cb03200d381e02e83d316c5201e03286a906b202cc40387589c07071c15f4e0189b2129a6ffc06509be2f3c4d883ca99ff2ce454c8cfe952b2ac454a4dc391ce1e7a624ce85071d0b2645b8c49059135ce3818d8899df06e416b45b79b52369c0ab85b686cf0d9c15f4ca18a3a2c8a410c303072a36543bf8d808ceb19d46b945b7978a370c6c642598f5e32842b5416797fa2f04410406980d216dc5fd8613139a059a034c5b700d233bc5a0861917fe2cb412c89d90e062c9a6fecb39165937ee4ea89d90e06141a6fccbf90e4a1fb43d14df781060b5a677c61917fe33bc4ea85b713b21c0c6f98507148937d60ab82d69be727544ec8df18e0621626f7c043096e04322dac5b517f924a63c987b88b6f16dc33f8509030e15345fd8cef17fe18146018619153227544ec8928971b2fe452f8b8c9bdb1c943d14deb8036006400e85869bd33d3c4264de7998a1cf450c4de5860602426f1c5010d46199a37bca190dee1cf46624de192da2cb26efc92f1489351e59385071a8d3776497896e848f1c7412387bc9bb70dc46444b8d971a0c221d7cf41187e0eb417c83ae848f07fc1234dd9800a22a26ebcc4b05ee30fa1d7cf4118960ebc6334dd598260afa6e9cd4b057d10361b8840c8d87023c15f425d85b21b0a123c7a704ba091c16f439b80061cd21a2c39b0689374647388dc9b9f02a409f4dcd8d5210243374dcb892a2c3a6c6cd8d1b5136960218da49b830cec4a387fa9b633e641dd4d9b9a720eea47cc251049a23e2502ca050dd136660688bd89b0b2f8c79c47239b0a30fa120c2410e45363e53b877291ef23dc47a82d29afb1d645ec4d7590d205ba6b1cb89197934de6d4862f1b4d33de7968f210e423cd478b873f0c9d2c663548b1899df34dc6774c4597fa1aa411f8c449827033460943a798062ecc67b439387260e9a687c2e90166137433047838d521e0a2acc3f30ab12dae5b585329a132fe452f871f162d341e4ad8c8519f53416642866484a70d845ec410985b2094c0844d038606202267ecf4f178533ee1fd855899df059c3098bfa998f35d48084c6390aa318a1c4cfeb1ff6404c37d854507360d1466383890a8e4032675cf170e4133761f9830508b132f654d8b0e982702bc09f4b658dce4042582cf891f3520563ac87528e431bf43278d090e423cb440a4a838a0219fc5b24a199ca21d946628ceb075110561208414905f1a4c33a87c085870b0c1608a82887320bc381441597fa0ba421c435f86be105415f440d881a286238cc1a30e3123c6009800f16090d060098015068121160d68c12874323b4478434f869e0e82421c843108915061a78844873715041cd43938a820e4a426cd03109932966818f749787340c7b943818702341a19ec33d1a0d0e3e74f838e8d6b38dc68246b38d66300c5e186b517f92f1e5e38bf8936f08dc4db486590ca2ffa617cd9b17fd19ee33d8bfe981319ec5ff48d191a22ffa5fbc67b17fd2ebe4eb8b8e95e32d4c5784b8d985e2fe252dca5b17f92a7e67e8bf8952708dc6524a6d94da13a403283c292cb069c4b241a9834606a24d9c011175d1bd6010801d0de923f627f81bf0bca28923bfcdb117fd1dc64ec87708beb14446be42e18d960b82281ca9f0efd12d62fa84b48063033c018443f887e2fe20fecc09180507e60fc81fc8117033404543f98a060fe2469ca9317f522be4ee89b287e30fc45fb436f80ce0dba3bac03b0973051c10e805900f90e0e6a1855082bf183447e415d82ba057c2a8430f948e29fa0b4cad119ba30320b3cc03171a2aa428e81670cfe08dc35487c082cf2fec6168c03171a2a64555851d17fe0c3c034861917fa12e45fe8bfb0bfe185c6168c03171a2aa454c8aab0a3a2ffc18780690c3221541c182e11b6e034426f88af0e0618346e28b2705da2d040b38441037605f40f5816903ee366225cc2d9148a061c33f8b4109720bcc43587910eea09b411d89a111a60afc2208c8889731c0c593416789be059c25c438397fe21545fd85ff0c2e30b46018b8d15322aac28e830f00d218643658d8f01a2137c45787030b362c9c1788b41027605240a58ad1070619c42d38554915f068c6774821904222ba5c6c61900d2300c5ff8b23171a2fec1798cbd061d33be0d4878f016a1e446778bfc997b30b430c8d9d197933be26f8d7a971b20fc42088fc963b33ec8044abd97f2297c58b871f193d016e02d8157027522be5fe87931639) (q (ReplayFast.packedGroup 6 0x239c6744d0f9a1e2ff26aecd5d17f933de67b8bfa97d3240c5f44c1186c238fa3f9c7f31be90d9e1ab8366944721b4608499d933a288a508c237142134c63818d308393072474a4def9d3a2ffa6e1ce3517fd06ae0d58e0a821304245fc4db7939a36da38cc1a70e3136860d18ef09a4f2ecc7404a4985762922654ce6d17f51e5611e8794953b2a747454c6f91da3a0a631ca9d1db129865a98c6e86032984180430f939a0c3a5ddcdef17f12c467148bfe9273370c5ff47078a3624e22cfc3630e0d0e261c4859e952b240c6314a41939e349a4e8c9d1162110066548bfe8483100412047dd93da2902286c2f10fb905ce2868172931f13a44c7497f97762ffa45dc37712fd0b2645d82c893bb277454a4d13970e3682206c5190819274e4e98d128f1f274c3c74845834e2112113c01d0032089a5d6c8410e0620fc1848bac9e6327b44b14f2f86e20ddc79782bf0bea2fea004ca7716a2002249acb4d12693cbe11b84a31e5d2f1e24082dd178d3cbe058820e9e572ce45924f2994861c3269ac3091a693c9e44d8c2094b32d4c52c4cff96a633fa34dc6af0d362f2a558cab1180528562648c3c90f3154c50a81ea8e1b1c3443c4f259552300a1e4c3c900820efa3c2c1871e491d9e3b387849e4b17cc3854f2387d20f1a648c2131dd232421e3c3c7185a0f2278ec4ad12b53c6e346831b10493c66192855480c3137c0304f158daa3c4e28489589e2302542164f0f812a08d41364f0d896212a45e54f0b896212a426b4f0986421552783c2af04321e02613cd43184e0b5a779c2af037130960c3868d184a3152764c2b11de533a64768ce91d9128560278a149e0b01742604f0390da38d240dc81b17fd3c0626f806515c115a648e871f0ad13bfe0ca82be9dfb13fc26b85168dd71b343754efb811210ba77ccc1b183a161277bc4b3012610aa77ac09b04dd3bce04d826a992b32544b94c1f91360b5c60f84c09de31c0c48e42658636153a12dc25b04ca25da69fc2df0d0a34fa777c9cd1b6d3bb611b82b304e53bae5ff88e7193e1e7a76fcedf180533de30f821300ba33da774c213007a0d2a654c6f31952166a12ec2d9030e097462881e2937b26f45934e259c4a3b9e628820c9dcb026c706c467085d363e0a687e880db0214036843285530aa45fe4b1397fe21845898e0c8483024c1204b5992062d646c74ee389ca04e2770cc0311463b7e1978c3285870fa41618edd813609c276dcbfd131621542da49a590722692621c017002210243548452951f06bc0d8868494430bc41748bff151e166a2bfcc430afd287650e8a21181d3b664938af8940b1bdc5028cc4948321cc5204e53886a0e1c7294e559806395416b44ed85ae0c7c27642ab855e0aaa76bc09f08553b5602982d69da703dc22f4ed1857e3b3e18d854c9d9b0f5c1594ecb97f6226c16b818f15ed3b2646d82d69d8f2fe410c889b086a3b1604c811095df278c57742cf8eba0b3a516c4f514593b0e3818dc29d83025c16b4dcf828a373a75fc09302213af604982be9d43300c10c821d11360cc47504341815e0d0275dc2f105c52bae5c589e315d53ae65ff886111ce2b9275bcbff11be23fc3d044bd920a12f275acbfb037e182c7364eb385a209ca412c1870d4d167e7fa8feb1ff62094809859e95a71aa45694c6f8c320d1c1df8c6f07813ac64978eaf967225ba4dfcb27137b33045924267862e3aba12dc25b04ce1eb21a6c9bf137a0d32757c365191139d6044807908b12d1e5a3842c938f396454b8e75138d3ab600f80190152132422c4eab97f21dec525848080c30afc3ac806115c13aa65a08b3f03d53a9e19c84d9187602bc4d04ea589b23a8e19c8c669d4312ac31b4e9fa02220ae37d882a9d3b1c0c5dd4e9b8966366274ccbfd120608c274bc6190f4d2fae4d78bea845f2fe43bc822f090134ce0a28d328753399c1d44b1d963a401a6bdc0ad1af53a5615f837b18e53a4e05a81389d1f0c8444d4e8d97f2297c3164e378a1638da524c8b10a4d1e163c28760897712ec5244e8b928623d25f4c85511651e5600683ed045b02543ca42279c5638b45fd822d044d1f7605a87dd026d1d16473868d01360b745f440c797fa06343a240bf817e031c57b4e8385ba061c0f24e81976a1acc5fe80b30d8939fe11c886104e139e61f788989b6b29444f18db49cef01946d685c5151d39c62648b1e9cdb087402e861e9973132445f8cb8860323cc5c183008d0f17c43434e6b9682179463a4e698d32135c02c82e702a604ea498c2391261398e4b282d2937f262c4df834c9c9b39341ba4e61820e0f0272bc6a50ccd395634c8e53865e1622727c4d900ba018c1ab84aa9c0f24641e68e06939327144e44e4d8a121b544ac4a1387ca284a0afc41902bd036e06d854c9c971d042a74e49846e2ff26d6c0651b5a04ea723c3c301f60efa4c7c33b131e0efa712c2f11c49376e03182be8807100c6ed4c29815204e21e6c3cd1851358e4eb8d629c8b08dc1514e4384721e7a720c33b0f5922e645c82de9c7f12dc2208d9885870f341e982c29c7b0bbc1c84e3b865e0f341e54cf7831a0b5a579c65d07ba0aca517c89b042d0b3e51782be858b39ec73e82cf0e6a0b141ee8af285870b1c1614c29865a0f22503c98b140d06763278cf71852067439a8cc4864f12b4193438b9312) (ReplayFast.packedGroup 6 0x1fc63f886ba965f2d345998b2e916f132416b832d08b90ad645b82b517f92d9e1f98b6686973b9c1a54d2b9e5a211c4258d2b157d117e00e832d08bd3d5618f82d69e732d6c74f4e958cfe385207dc61916a60d1c30f83bf17f60f0c07d889a9d0b29c47c88c7f107e3d52738c6190981384e1ec8ecc86ab13641aa4e07861228fa494cbb7125137965508b249ae3137c7d14d1193da28fa66dccdb067d0dce199837299b723b45ff437386e60efa65bc9c71959323e4738d70990f2ce4493896e945728ac3c48d1117f1310e26c8e06987b19a46438666969706fc5a541a3834e068c7c9444d918e113253ac4e914ea2cea139c3251d2903260c080c904e51a463488b8b0cd528763548a1c977b185c70942a597fa02ac7d882a4943b0fcc6a7436786ce2fea079c33301e630f2489c8e311e6303a269c945196d02e65fd8c030172134c08380dc909328747c7451b8a36244a423c84710922e9c79c438593423a0a122c6a3191d02461228d9506062ef4048838494fb300c4a38f6319b526b64e9815e85230a241488136913b019430583be848b09146c08395177a02441c24245988608dc732833f1ca239647378e910a663a141c28091072a35fc62d8a7d17fe2fec11c88d1135a20fc1228001095a22ea122c7031f5e091419083f31139091616c873500760912621ca7d17fe240c33d449b857e102424d4a7d846e2ff2524c4e501660ccc6214809872a20224d6c23919be234419f8d951bca0e123f4c79314fa1fa207fc0ff028126ae11c87a08c3b1b2c3688c0c8a4f26b44d58a490c3a149a589c06509be2cea3fdc4050ff5050e0a280a902852bb65fd819915d92276011801d1ce11cc6589873084a3093412881e4848b39ec23a824511393ef607b811708b93eee128824d113d3ee671088ca9f6f3a446564385846e3a441c245258a4a401a7dac305163d3c8e482898a8663300c16b84c9066210cc08c86369d3b00840118f229b830084011801d0cfa3a7268ac4051b8131a65fc8d8f021d0b5668a8bf882c30c1426482d502c231a2660cc030f5a33043d84e8997fe240c3d048f19806184c4784923926e248c65b4e739ce63a227d9c7490d6d13161f984c49f6301ec04b84589f5f068c18485669f5b23fc46e4fab86ea356250ac3ef14290f3626c83cc9e4713647914fa9831608527d3ca4b1f4b1dec3e34ab991e62ae235fc6bf0eed15ce2b98c0f16fa2dea7adc4e514c13ba62c78df896cf1a8c5b349518c32254257dcafb18050d9e0c6821918590c5e18b8366955f27642b3421780ba087410b40dd97fa06647748aaf1c1e01ec7ad40c9819203740f5477791ce1dda7d1c33518753e5e7cb8bfa9f4324b464a4afb903e300c57d8a990f593e7e5fd81951f2f184c1a54f5590821c426e4c19312210c4e1898dc89c5f3d541694c91810632441394a7b87d2184c7178a7a99b72f044e98cda9f2b185c1c84f938e063e327c8cb391379140e41f85029817186460544cd855e133250eca1d1f213e365a98b229aa713646a9453b8e5214ea791c3611e453e2e2f988c9117e132401f81e68eef1ddc21f4cd580b233527c2c3f314793d8659f8f609f032fec10e81e7005a17aa7bfc67d0909295e4208a5692ab27a44aa4f7d81be03146164f7997f60874782471386461c4a7bbc31b08053dd61f788b48bc7178c2e185da9a430c546e4493d97fa22dc49e4bef9a420b5a4dbc405136d1c7e38f8bee9ee70c5463b4599810621e21decbfd03320ef21c3c3870b3216745684e0d8c322d4c5b1462b8cfa350c315851703060b5a315c3210c55188e5ff88390c4528f633e8a3c996302647064b13996225c2419c9eb13da2ffc4198b129edb2ff40c98a5a904320840484e9f9ffe21d474f4825863220927b5cbfb117e30b20bfc17f002e12b433f808288bf0fcc264845e99132f7415f840906323222242c6a309091c765ff88e7193e1e7a0ffc7bd03fe1c727b4c50109ae154a7b2cf3f18053d8e5558a4099a7037c6694c2d97f6084c61682149ec320e44de4f5f95562cb27aec0c50419096612c8c029eb732440c782d69eb329d463f4f578a5a2cd27aac71118c50d2605783489ea712cc7164f4d8c763a6a7a5c05902813d262fc860918193d1e15f850b19e51a9e18d86a69e8b18c415f4f3f89ca0ce461d4f3d99be18646544f378cfa140472b419198061a94280819094f729ec16b43a798062d4c1d3407980f20a8a799caa91e132d4c5914ef587de3b92150c2a1053d3bc60d381a31db32aa45a98a4c9d8b0bc42004d059a0a19a274ec5011d370b5c34c8f0881d3337c0f388bf17f5038e07180e908553a56396839d12e9392635480b305d21b1409c8e7505ad36f67248dbc9bbf0c946ef4e8b8656269255bc86111ce238239ccab706561ce46d04e8387f63a6a740c117024e152a27ccc3d08b62ff405a890309f139b653a88629c7f144c36a8d0a9c6b179431d4e2d97f210d476282d69c571b4c7154a7997f6181453c4c95992a25da715c4db072100963e180250c3d282616c8a089c2f1a5470b45358d5214d2714c18304323082705c055057d2ac619d833915622112512c1bf144937d63468ef498af1e7c3d08bfb05e201940e0834a9353180c4d48bfc817f389c05f854a87030e04715833d1582381462b8e2c86d32fe4022836899d3))) (q (q (ReplayFast.packedGroup 6 0x10aa2bbc5770afa0d2a7f9c50d17ed2c1e3138b0704b13fc6286805f17f53fbe38188cf17913fb648288ff17253fae60186a31146162208bc0f7022e037a7f3c3751e29180652884f50c012f0e4f18f8e8ba7147466f85d316452dee5a08b26805b00b402585c49027275c5bd425387f612bc129404195c20102301cbfd1cce180c4094a6b99fa29ac5e14fe39cde3f863018c929fbf1a743498c0c9fbb0c8c1d14f3987760e6479c46ed813a1bb2043c5e51c5101e604380789fb720fc5924fd98782184c5fd4fd7843a017403e4fa586ea168263dc7b50d6615b2566c8e71f490a5614a829d026d2b1e2568d0688ab0b4c388894511e9037e22a8c7b08b500f606f803d05ad1ede5638acd12ed043e04f87b7021d1afe35f8bf89f2702bc1074f8f94a229fa5b9cb730f3d3dfe4828c089c7707bc4b94c858bca29122c2cc030b0232142c24d1f96a21dca669c61300ca137c71d42a997fa347c15441cb83962fea01eccd3007a04fa7a8c7b91c4a1eea2f4c1bf0bd2236a7a7c72d0f853a8e2f48f929b3f1a8c751484d9bd22e9c42648e391c6367a23ecbcb1e1a11f42174edd85623b72638ccfd17862e9e5d38f34878b0f1463883c08ba302b40328435019a17421facbf90e5a29443f8422d81620fd41164dc38b461e02671c92105a501460288ce290ef21dc6e14d7197f212cc32d4015802e00544d08d709e97051c7a54c598bca31ba544c2dd05b21e924a7c98712ed076644d81d9064204842a546b591360b5c02587c2872b2ff4059894f18b22a22134c23905e2166a131c3950d6a3864404410b84c609a408541639136058c16b46398c32187a276c63909d90d2e1a58bfa983b306c60e858088f711ec44d4f3b85260a6410a4ecd864619f477b4e4d89be2fec78085a09aa7354c7268bfa9aa7354c41c8bfe9987181c649853307b7180c66143cd879a0f6c4bb43a593e2232a094c3a502513afe26c801d065a28526c1cd8317f13a1e5348e5f948628fa6a9caa91fb50f361b083cc965718643058b2a88e3087410c8d5288d7226c23584711795397635183390815173635185cc95e72bcc1f0865c95e73b345794e53901a2a5a6e9c4091aa137264978a4712ed084e5fd82130982063c02c84c8998739946ab45f7981a0acc2fb4c6587de252445a808105ad153e2a98c650a9d32de5ff886d0b3510de21b84430ccd2b3e66180db159d15c62b88c0286070c0c35a8e191a0520d641a8cb69a2b002c406883b0e7a3f7254dc00b101a20ec54b8fdc8ae72a6c2b94a2b9ca6300a50bca17145505860b08bf8877b0ef4601438d9cb60e325e1cf51178532967a88ca4909b3d444264be39e9e3292423cbe3108d2afe5f18f3a90232afc423438f9d0e0e3a299ce870a650cf619e8e5c901b0cf472f400b867a002a1cfc39f10210e561ca880c905b0e5441643038606203260fcc1f17f52d1e6e98bfa88ff2d1c23f46c38eb21b0a491c92305a502e605c8bfc862f005418b40dd81ba2fea074c83901d1313e6278355032a2682644c0151d7d099e00a826698731aa468a436586ca3222273caab15f10e462738390838f179461c4177838e05da5cbc9d7006d2d2e5a58bfa96bb3e3c5fd44cd899a2ff23bbc77717f12d261f98f7e94b32aa45874a11972e2d224efca9914b11c662808a10834b069438c476583761d92355c6ab17fd131e06b84c68357069c0d54407880e2d722b3c9df0acd1fc63f88bf890e700444394da18f1a21ac3b04233846637220bfc00f02fd318e0d38da096e329c43888a3e9043291c18486008e4f278463143819136187a1a7ce1907020cfc7eb8e91069e32b47ec88210e4d27a64f48b70996f20ec65b4fdd995a0d3a65bccb7069d3f6e59f8b249fb3397c54b4e5b860620b2393ce5f1cb61c9a2b8c1990ae11cf65fe8e650e7a39ca7ebc00b1cbe20ea7eacbff1fa7240c5fb4fd187f203526e9c4dd0dde01640dd81bd1ba53f3e16e889e9ceb02a473a81388083010416b4d258376064c10a47f796a635623b2c1950fed0ea63b283a88d57239469244c787fa1aaa087cbf9098e043a7e6c4df02391e5600987949f971a646a183a698170d1c30c8bfb041a31446054e2597f60bc40cd8e249f2b17d44d04de786423a042164af5813a1a0457a44eb85de13ac7ca4af584762bd21d4cde707513d76078880e823b01946bd411b823a046c7ae84349f93062c264439185de1a7c36883909d1f05f40dd8c8b1d1e3082768c67d1c5206f45ee8ed09f8f0b9c70b4fc5972a1b245eb4fc39c5210d2231c46316853ed617382ef1f693d1e71385af0b26186412c41c383863d1a22fc02308bd0d66032835887070c941c14ee781b60b5a3cecbfb0c26066457682e900ca3b9a0bbc177031614843ce41ab835a14b40d54fc19ef627ea75fcbf901aa3afa7d6c85511be3eb2341c6d50d052a764f58a9c8d870d5c3614041808201ac2e24fbf815239d45eb4faf97f62f2c0df8af69caf19fc28082371cad183e275860f07212bb65fd80650c262bb219acc03066a30ca6a8c67f1bc521ce00a8872979b08f4256887386323542375cbff10722f322b3c8730acd188604a862088ff10bc21684bb064a25d223dc47f08f62f2a345c68b05b612c43754fa397fe21a44684f9386d61b542ed4b5d802a004c5ae4f8f80ca15225e6cbcd17fd) (ReplayFast.packedGroup 6 0x17d45e7804106661d62614cb230a3a33220a6c14d02752ee617681d10f8f19f41fd885517fa08e447387f10f8e12cc04f842b06360afc06a87e697370fec4b5896d01b61fc44a48d9c959f1d647e682be932b131c71b447b895e11ea2bec323095e15f44ca83611bc225ac04f83e91b4a1e9206dc67d0be60c8c2578447132a0d8406d83e9159e00fc1d14127824e1552128c86f148a094418d80291e392c5e4b68b16972f2d4c6c44b2789be268406b8b2696c30c941918c94964f01cc09b4b0390722cfc5934aff94a22dc2566cfcd1f291e5e327863f19461e5a544c3751c992a1659c86c1164929d651385ea808318646058e470786063402047f38fe63a4a044c0890aad28c67048e54944f226c3ac8f0081d703ac30e44e18d3a138471e457b98062f042bd89450f5e273e660819b18152656191867d010926362be806f026d252626180930af924366c28a6a89133c7c24444e7939e139a23dc3230cfa111c042847a91ff35847f148d38fc6365226ac4d505ad225659c8d590c323de406082d7065a0f341e040f581de03f407c80f501d210ba358cd2f1fdd020626e801f0152020409c427787de22d426e86ef018209dc16b4081803202044a4457198061ac42b8488981623372443c69902aa39a2419c1990c260d2a402cbc518951f5e059875519aa39223cbc6e90ded1da61ba89a48e9f143c7bb474b89ba352c40280150f3117ee2fd8c028df313745fe8c450eb227ba36dc1c1037e3cca367c5eb043a0912336c17d088e0df4264403793ae00da30dc6a30a0219b22fdcf3f11e226822e1c0a902a204e2244cabf18e110ee52f8acc87eb401c8048b0317722c24774437f95d2319215cc2191f5109de6328c2884932e2c4198cbc83e31c447c741578876110c09b411797fa02cc3548e4481cf0fcc07381170fc21f5c1a98488822f039c52584dd00ce0bc46a585c303e21dec2fd837f0db62a1437c890d0a92239c3cb82b914620ca4124827700ce239c0738a4b09ba07c42fd837f0df2243417885c30f2e0ae412488ff065228c43be8549061e26544c68a670e9635645568d2f172e0b4c6b48769022e143c288875909ba0bcc5ee8ff10f1a1e4405a840510aa017c5eb813705de2fdc3d08bf905ba2394647814b0f320b840f38bcb04321a544da4117816a3fcc44a88910e6629d42528eab0cfe055c33686a31982165430d855505be045c6a4427784ee20fc4bf4277900a300c7b08277008e17cc1b683610d9e0fd41b2427784ee0bc46b48bdb016a35dc443427785a6057c00089250e9e35dc33e827904ee1d5c6ce8c95173622ec5a08e8f057d221e59d8756900b313c7cb4797949628fc4ea89d90e0624e23a5cc030bd61a8c2808ea08b972d4c55645c38daa039c52584dd00ce0bc46a5877d03e217ec1bf86f9121a152447385090bca1d2c15c832904923e944ca898d14ce170c2e58f2f09460dec712850d026e234c29c879718f5170e2ed85c28e97292c51f89d513b21c0c49c45fb83ae24e2124cbfd0bf635e41248eaa8913292c51f89d51d850fd60be8daa83e307c40f78acc86530bc40548b3b0e66054475540478086011c16a40e787de239c0738a6309661d2c248848f091612241fa806706522014473874b00ce278c5e18a3f0fc2221c7b24805898a300c40287cd0f4607445b8883f12710ca607384b311ce298c25884910952122c24483f5117e314410d821f00ce385c22c845d11121f3448187a317fa02a439680b111361e2419485f5057d2226244821b043e12c42548e170922086410e82f115c222da402c2f115c227bc0a0850d11362ff40028bc11009221e1788ae113de0504286889b000a349c402c30d05be1dde5ba87768f2f300c4548889110e3c8c57f8cc0887b376444d43f581ce298c17888e700ce1e5c21e84c10bd6085430c8c0303362ab4244848b0966123c24884b10e960fd460182f100ce2aa459181d709ea28fc3f089ef0a1a2ff45da8d8b0f750fd633e83f505e2019c4f78c5d19b21f3428788c701fe1e8a1facbfd12063fcc6a58141186217fc30b88050a3a2f9c5b08cf9017a0afc2dd83f50f1120165fe89051806239c49a8b2d1b162cf43da862f0d661e8c336872d18e62f7207fc72d0f1103be07780fe8f2f019c17883e68e9707c46f645df8a22322a130c45f1135039e47380e70432177a073c54901ce1ca439681e704c2039c39485490e961cb42ab81e70bfe185c3e185f105a20c123a5c54905e2239c03384c10182177e45f821d05e2019c2ab8a270cfa28f445a843f11361f340a8807709ba04e22a4c1c112711356054814f09aa04e2223c3230cfa10ca21eccdf12710a2e7e08f38850f34642e340e791ce039c145828687cf06fc2a4428b94a20bc4033867d0aae10ac21e8447088a22fc18d89390382075c41f821516e204dc3ac84a5017a222a143c8e7050e22fc7fb899e850f3fe449c883911ce039c52881d703820bc403385eb15ce300c0cd867d0aae22d42158467064a061c4ba896f1d5207d45a0828b167a0b6454482010f461db412487cd050e0dfc3a3874b07ce177c402879715d21ad46de8755120a30c460740e794a20bc4033809f09de1f1c07380f50f9a05027fccff912713ff60c582be9ff320e40e08323133e3e2c130857c9fef294419088d9144e1e922bec3230cfa)) (q (ReplayFast.packedGroup 6 0x1a8c636871b1fa20afc5f88c790b1a01cc0b086d11691102e5fc83ab89ca019460183390c2623c41f985010d4631b42058c971caa00ec6c983ab17aa0fc415f476380620d923afc67f18c11d1e46f87628e0b0fbc26e8c8c8dfb02d424d446d8a6a11b4235411b89ba03446e7889b1a962cec0a08dc7086a046c3cc81830636152a348c83f108213d2341c8a91ea116ce05787948b3f07042cd41cd9cfa0ad473d41b18046008462541af835e06c461f41b7836e073461f45318032006c6254469980614046368f84885310a407180e581ca079a223cf1719d61bf4652443d920e143418643e7847234721eaca4f14210dce5e28722810f021c5fc88bb1d060dc4256436f87e6130c02185f3088e37ac65c434d85e217aa1a0cbfd1e8635041a6834086d3300c72e85fa826b1acc31b410d97f212cc0968123026a3264088810d048a027c022871117ea2504698410597f2371c0828e2c86832eac7a842f580e63bfa018c1bd00610b3e05a8b128217042c2208d0483eb266c4c98df11be625920f7c0d51e89075e4cd8b2c810f07d44978b491806021c69e8b3900ce291c7b08d591f22075c0f7836f0e8e1c141b48ddd12f20f54706836083eb2d24601808715322ce40338f911fb6075c0e082cf010e2d246018a9916723f6c5fc88ff08d207d2167c3f318062a644188bf9117626445fe8a2d10de19f442b85311ded09265fe8bc10f22262c7a841f585e622ec42b41ef925e291c0f740878d062d240438bfd1806358c1f985b283df07d40f78b3912f1021e341860b0a12021c5fe8b4918061a441248a9d197a27b467f42498d0219aa043c509010e07bc0fa83f317f2167c59c875f12e20c9452986ec83a302d47a840879692021c28483f317fa300c124887c810f14241f98bfd10aa2d246018bf900ce1a441678691037e167c1f98bfd10aa2d246018bf9120636e465e8bb505c6021c3fe8deb0a0628f449684f514a6074475742cf89ca0d0443e8373059e32f45da82f509ea075c65b82f107ce2cec05a80a9087a3d4243ec6810cc91f9e723889a8f9f075c46e47cd8f221c3c43e8f508ebf07d471d4381983a0e022becaa117bd0a9e0df8ea2820b3aec64c40ff854e28ba073c0ff17fa215407388e70f41040e1848ce281ff15f436a810501ce15f44738c031ec2240407f87cd18fa1bcc3d0875f03ae217c64f815f0002040a082c8e701ce300c07f8a5f0eae34243e687a117ee1d7c42f815f12d61f3c33141038d52136445d85f501aa1f9415f832d0fce028c08281031ac91be63548001108a0cec2fa87e48cc70c245cc457d81ce239c3e687a110c233621d7c8e70d521f346c388610f410d3e6548a1481ff03fc5fe80e717ed0a2e3038fe081ff03fc07388e70f9a1a0a12bc4dd11a503fe601828b11ce039c5a98067131226641a785cb0de61d3c3d081d71072217c64f860d16f22cb448085f50afa13643548a5103e231fc79784a51322095c1db897501fe1f921a7c67d11ce039c3e685c710c21e82145c9ef10aa2ff44308239199627bc42e885f10aa2ff460180e712022af47f28aeb0cc627bc42e886110aa2ff435482390abe14744d28e051582300c19f880d152e039c48089f11c3240648228f2d07e617747b38ff511ce019c52886f916821bcc748834f03ae2c546568b710afa34ac7bd89911e2e170442784a5075e37e414546f980ce2cb44df861903ae2dc44c846318df22ff21d7c6311b390a2e560880d152e32b465a8f7b1ece35fc4a588090baa0ebc4678cfd1e3e3e1c79a8f9b0c9e0a2a575c9ef10c221545fe86a90472157c287851106b21d62331c9ef10aa2ff4354886104720fcc3314abd9ab2186403388ff13211e9617982bf001a268445d8be517f21db43968a510f4927be47380e70f41264635484710c3d257e26f82e912bd15f633e83fb087638a42be495f959a01021d2ce210749241e5fe8bc1132110ee4b6843a8d7f06dc35f48ff953223fc7c849018382100247fc1d708a9234e17489ee8df30ba437c48cf9cce23fc5fe42439806251c5a987af04860d6a3f0c5f51af60afa3afc85d107e1d7a3e6c2390f411f1e3c685b488d32184575426787e6005c287826685f7217441f8dd0854b0dd436a8f1281cf0534073886110aa08e42848cc917f905360738861047221540a683f31e6e2ff20a6c0e710aa2ff446788610472300c0a68b5316461474664414d81ce3a444698e5b1c3238841d288551ca632b454d8bfd119e300c42e89bd167e27c47028d031cce35847378fe1108e053411c82f111ce019c7968d8512d6241c48087cd0fc22af442a823910c20fcc5fe86a909b20a947968c03137a2ce42fa8fe5167a3fd47bd9019208a3d9c5cd85dd19921d3c23885c114d63c5c427851d1f0e3c7c5918f9b1e6a18641cc8a51069613040c681bd0f32312c058864f08b21f1c7e0846912be0eec17d8b5b163a3a7a55ecfa714960744703496b97fa3db4403414d81ce21540a6886104722ff41f98f36829b05340738c03119e2d4c591851d10aa21845fe8239199110ee4b584af06463b5c3d2414d9806039c42f885d05e2019c5dc815f1ec62af40e8843b0f9a137c068814c9773039c42a88cf17fa218411c8c2901ce21545fe85f505e2019c62e87cd14a22ee442e8afe98bb17d462e89a101ae2b3262ec4df0c32) (ReplayFast.packedGroup 6 0xfcc1948d4b0e963cd44268ff5007a0bc403284e51a9621045258b1301a20b846ce80b518be3d2c1a98fef01fa052407c814b0c1a268c49281e70676225433e8219043e226c70b8fbd0956155201ecd7f05aa3aac68b8a9f0caa09f41c58fe5007a3d0c38b872312ae3fb4117403d8c9e2f8c7c38853104e0e64438882b20223ffc5ad83bb1a7234a437b8da702b2056c18680b51fe600f4248824c861b2ff41a9860d020624d43748c0f17520c321c5c92f11290c5616c8855127221041848c0905e2292c2a488e709ca01942f9836d1a96102c1b2817d05720df416b8329147d0276001809d17f2291c0688b39125e35ac6b8409d97f2019427280d11b9e0b8445d8405096619f43a7808b013a12b46ce82bf022234ec33a8e8f0da216c205bc3d30ee9003e1d5838b16a635647f28e0515823654181880d0e7a3a446568d1513e22ff442a80b71c32340c6b08b6b108e0c547b385c11ef617744278f1709123e1c7cd839900061d3c33e806509ca239c22b8f1f07e6411480c89391812294442082f1120a352c08d8ff5093635fc1d88bfd10aa2e445a9806511ce115c2e58d951c0a38641f98e911cca27c437b8da91b4e200c0ac815b0ff21ffc201800f06ee03643d28c730c1a0b4c396893b165a250c3138b3d0aea0962201cbdd08061b2c19343b199d627ec1dd8b5b1ffe221441590110102239c4538c2b1ef21ddc10083b10e5a3f5a040c08109223c0224dc06501a203d462f438b97fa02dc18a83f311ce0eac272806517ee25fc17881c11a9634f443f431597fa02dc00183ab07160c5222bc1c10f3d100e2568bfd17ba34ec33a86d117420bc45fb43e98d9619dc30d43158b9621543bd83f311ce139403289390a9230247558b8d062a0bc469786b1094a035c06c8703016a36fc5de8bdd173e23e467c815902b617c45d0438b97fa02dc1d585cb09ca0194068831590aa24e460488411fe60c2435842fd99a63b2a05bcbf9016e22ec259867d0e9e05ea05bcbfd10aa0eac5fc806509ca03442e582e1016e1acc34a869f062a13940328bfd10aa21040e083091a5e1c0c33187d914e6299c05a850d17461e840a58ad111d22f2c17e85ff140e084218ac97f08023b142868d1b0bfe22047a840b797fa21541d5806509ca034469e83e9148e172c1708b53016e019427280d11b9e22ec202884103820c24697870305e61f6405a8b1308ae126c22989b505de11ac0c584b8816f141c5918b7b08023714762850d1a96317c7a587d90c1a02dc3cc8403062a0c9421a8183113e01141c586d8816f22ec20284e500ca38a47e1832d1f7a12ac20180690aa202dc15f44b9876e08421f4c06509ca03446e78361008617cc34881c11c520fa425c8f551b491a462f9804309ca01946e28ec5113e352c0be876287572ff442a8c030d460eac47383f316aa300c30987fc87570eac5fc468790e2193c41589fb198d18ae05984dd102916c62f68ad085b3217441f893884a33f4c4738b8f13b227543818d1908023bac17882ed08360afa01ec4dd0da21b2c25084a518e600f42f68250807b2f740c3880f0a2e1f0c190803c84a3385c66e424d82b60564202825101b22f7469d856d19f209347dd869f0d0e17b42dd425189ba10147f884a717ba09442b685ed0be2385a0bdc4ad17f21014068808b17ba0afc0dd8bf9013a0b640bd842f13ea3f2229cc0d71f2512f620286e1095a35421a7c0ab08ce115a001c861097a239c00181c10f3d000e1a78003097a2adc1f784d906ce1aa46a7434f8006006c2d88539069e3c921d1c361007e0f4c25783230be60e8a2d8c00300360d3c6018aa9097a2adc10e805d042a064c420883f09ea24d46898aa910c2201c0048e8711c61c3229ccca90c322c8a1a7c4d90c260ce41a744bd97f2000c0f7c8bb0e9e17d446381ee888713641968f730fc9102e1968e9c84ef0ce430983bf0f06376a0abc7030801000e35580028237019430986f10d9d02a613b84c0806f1ffc3f8400397fa046c3bf806509b221843488aa9006e2ed41f988e70a9216c449c840b1d6e0bc4482883f1082352c51684f5161e19f43a78b8714a224d451f870d097a09e443f80a90d2a1a7c32286490c9a14e430c8b2d168222a40cd87a70f52000c19d80df05e2119c0ab84430c56128c399806b078d14e613b8eb88153152403284d907e63ab4054833b065a226c75c895115cd02a652885b105e2019426c8bfd08ba27e445f8f6b016a3ae40cd8f310c3214e43dd8def049e362c392897480071e9c5fe80b501521eec31580031b1522a60328ae719e63c344d08d7c84ef3c3413b487f9a8a036a348c11b0d211ff645f87a10f3e0bc40e082128f7b2684705469198060fbc205c8610a921a8c309806509ca325c51c889b1d71046e5fe840b1552218449a811b001223443128eb7107e210447484f50e1a290c5348a3e823701945fe840b17f200dc3fe8aa907e619f4231811b17fa102c01b874f17f20344032886115522ed41f984b30cfa118c46c88bb09b207043488b0f0f7a18645968b4118423f0c0be8dd482372c8c0e38ec50c32046a3decdc704220bc40cd87a110fe1ef225ecb0f17022e1c43084bd1e5211e243ec6191d522cb23fec503145a21047c8440b88160da238dcc030a021c6a0b0cc0307f22fe445d84d90672184c478850105c2))))) (q (q (q (ReplayFast.packedGroup 6 0x137c601861307f612cc10a8615020a0cbc02288410e061c4417987910ec229fc04f8ef918362cdc0ca86370c660e12022c21504ca000c42a82a307aa019445d84b31f5a21646e28ec5169e261c5ab8b131f3e3e5c05a819b00890856132800310aa0a8c1ea806509be034430988bb0966337c0dd89010e8e21646e289050a1a38945a78987008b08546078a43129e25c41928045081a1042151c0a901a222ec02182a319be06ec6e2835e8573300c15c801504ca22ec03284df0c262ce459281c10c2a0b54133c0a90966226c21a826719120afa16ac3fb0966045437642b98006099445d80ff10aa019426f80d11806184c1fd84b30572099466f8f2a8573185412682f313ca1e443b08105013e0cbc60d8fea8547184c1b080b705f90a1e3c9890301a231a2126cb391fb60934592427d9806146419a42778be63f72133c1bb032a2bda0f7c8bb03dd099636a83751d0509765fe83410f1630fa126c8410499094634e82ef0c1d0936388894105a5088610884c103360bc452a421597fa2eac45540ff80ca2ff41748c0301fe2ff40cc841481ff3b845fe8c0303de06643528613037608fc07f41ef9806228c19a82be83cf016410a417b8e6e1fb43f4414d91ce318c0a687ce81bb2ff43528199118e383c05c80dd114601bc60e416386e20ddc56741618c260174654883305e224020a1c063106504b6473800306c2184c6698c5703322ff45b7861300ca239c5fb897f18ae0bc40e08703032a17ac0008a2682531b4435084ea82470fe44638f3682371e7460140fd91ce2104631814d0de500de5fc8725006d03be1758e2a819b039c48e40b190aa240c171409d9c660e52007cf1b1329000e7f3800f000615c45fe4003800621544728d1c806b3114403400f9ec2000e001800f03dd000e0078571000600d4077867d001e242c2ee8f7b1ece3a447028ac11afe098c5fc8fd31ca632b454d89f11c32202446788470b82213c47390450e9e02740e08799050e02c42528794813b1d3c79786a908e2136433e83f3069e406404e8bf915661c4c2f9809f074613bc3968cb8813b3c5c04e80fb1ab102762fa8fe507e617747b38f7b09123c7c7c38f9b073203341f986a9069e3cb413b8f351fea027207cc1b50d7d03be1f9800f09ca2c6445f82e900ca201c0c981bb042903360328ad3076e187a038cf7b01dd00d6202800f0ae2003c35484d9006a22ec2fa807101fa033420089bd16820bc479780f91b7a00ec12e411387ba058a07ec2f30dfa1f6207cc4d90d520cb4221850f0fc9033642087030c1a00046d78844806b00d40078bf909b23cbc07c8bf905b2033207ccc030eb623c40cc851904a209da055c0ab1f620a8a066cbf90ef600d44738eab1496033448087d1171a28fa066c00f1e5e13645fc877b006a239c16a872d1d5634243318b8d0fa21f2c60083af0c1a0b4c2528be50df101c6202800f0ae200d43b880cd0c1a21544688703000220fc1848fd317f22fa400786a91346136445d833b13761f94229819305263daa01ac00f1a5a2fe44738359149202cc17484e500ca3aac67a8cd5006a003c6968bf911ce3aac17484e500ca21542a483f30fad00d61f980b305d21aa43628e4911360634063807104721e64573400f97fa003c01a8fd302c103d629785291e4d03be41380cf1f0d03b67bd85dd109d033e5f18ba7194903364208c2e8153008400f801917f203447a94035801e2ff47e988551d122344474883f10822fe45fe800f120621541718be900ca02a41f9867d08c603b444d8587006a079c09680cf019a038c15c8968806b2fe41b783f30cfa118c01a81230266044c02282e705de0fcc33e846309ca226c2c3818311923aa42f685f11f6a0c1466e83250d2a385c4b98ba5097e387a076ccb1096500d627280650286226c2c381e70982060c15c8f7d006a18647548d59165a14743068265130102a65fe89030ee20c24331860d1d0e29dc3ef89351db500f618889a11bfd00c66d487ff1b4d003e007803d07e617cc1338031007a2ff442a800f0a923024178867d09ca0194389836d0746352c7b58fc906c900c65fc8031098625241b287991c5219b2040c4c1065a226a007c00f007a19f45fc874f117612cc0bd400f97fa2154473824d000600f433e85dd1ef63d9c78b8e0515823654181880d0e7a3a4465689f117fa215470c8d031ac22dac2448f871f36003c7968f1f1e6a239c68a8d2b0b82213c1f984e500ca399482290191272152460482f1120a046c7fa808109ca019423180f501de23646098c5f13e610a457380cf01da161c18d8ffc810335fc0408a9907aa20c449a84c1018208843cd87971bae27ec1dd83b502520c2c40e8391015234a417f80fc81033f94032808100ca13946a580030e9e17747bd8f671e2e38145608d950606203439e8cad13e2340c6b08b6b09123e1c7cd8d151a56170442783991e5a3c7c79a9045203202743bb8c5f094a036407c424d87e6300c30986a30ffa2d52117ce6517fa18fc32787970dee06d41b940fd9a6e1bda07ccbdd1e3902767bd8c2b0e461a1a01ecbfd10aa003c04e83691e5a38145608d950606203439e8e91195a27c470c8d031ac22dac6c2877b11ce345469584e500ca3994001904520323dec16c89390a923024525884117220bc44828309062a3c5c3be86631e3e) (q (ReplayFast.packedGroup 6 0xfec06980e3039e05345b785490c1a08840b641cf97fa060c021830d0cfa0fec07180e5038206ec4de8b411d8a073a110ce2916822cb47ed8619050e389c78c418380860fec26f80d3061a19f4071889b01a2019442a816d061a03947148b41137a000c41f88410e22010c33e80e502221c0c3068287128a0c947a3855482db10d42c38ebb027504461868e290bda060c1fd82e101a222ec259867d00ca03940018bc110aa0bcc3878791057a1b8c1108a8d022210ac15f861715a214dc0c5816c839f0fec06884df0cfa0194589813b0292052c21a81831da2145c03985a90b46187433240e38642038a072cc030a021d6c072830d0966300c3098bfd08d202c60588be91bd5022604c808902210396601850101c903fe3cc81d3039e3b3a072c0e51806184c11c88551c462ff407f8c3703321a940de82170779074644d8e1d05ad046e60186130e361394699869881cb019460186130086370425983f907f60b8445d80d109be092408d80ff01a607440a388eb027636b41788cdf0cf603920e8c0651806184c6e0867d021a3d3416b86b30d2617b40dc8ad1115a07445eb4329873236c418588711b650c36355832885fb0bf450586fb059e0c341a2432986520d3c665823906810d4e4f88fb8869f2ff442a834191ca347219ac2cf06890ca67b083f318060ca479b88e507cd0ca64728bfd10aa3472049c9f101250c467f48310862f0664106431596d20b3a188cfe505fa282c37d82cf07260c362a28883061a151c7fa430b9f320c2a186cb5b10e90bf65ad900085d73e247ce42e39f0e214a005c00b10750b5682286fe859f411441442bd813e1d8215dcaa30af50ae65a9895e85472e845fd42a187ea2fe20ecc1e103b10a1e26982d28443187c11040ab81562ff200bc017062d06a642f81a881df1abc077426790aa1d1a132cf7f17fd0946008862a806b00d45fe424d9a4a2fea124c6d109c108d64828772845b17945bd421590662fea0face1315e507be0118ebe82f721dc5ff4177881e3b320b4c2bd0576271445886290d09004e0098c8882c30b645ff415793b22f220a2c2a117f904d611a822c825f238c5ff412d847605da093c5e70d150336066871c8247240c0bd4121825e39a2087ce9117fa399470c86f68217042c6b0410d9806184c518410b9c32340a084cbfd178210f2082c5e506f6289207ac32101e9039630988bb00ca0852071c1271685034e068814501322f5c03f8a8c808b0c6c3cc4043808a239c13280431532000c59c8fdb164a210439380d31fb62bfa069c4550e22327c4b188e1059d024e1c688ca80832d4c17484df00ca0102022c265008a010c04988bb00063e4439388410e06327c5fa82f30bea1b8c15f40b781a622ec1fd84b30bea19f45ee80d513420c4c18d80e3010a10ac44d80e481270114696407995322cc45a68b2c808b09940218a990006019402284df01a212cc5fe850317822ce469e8d59164a18640e088410942115472387911d8e0882022c3fb09662ff42818855153236647d589350c322d447c8872707aa210438187110492299472f404382362ff40218c0300f1010e08d8045008602dc25d8093125e2ce4601861312ee0ce46ff40b7808a24bc59c8a471ad602da049c4a1008a2ce4049892f148e35aa049c48b000601145fe88bb01a215f40498c0281bb18541e08ce5142502de068865a810f300c1c386131456063c2c14043823603445fe80b70162240c48080030f26019453880450f1e0d8402184b71806184c1328bbb15ae363c0fa8087092e185453d40b797fa0d8460180d109be02dc66980dd0d961b440328c030c260ce43518d3307960b5c1e783d1031e05a42ce858081bb000c0228bdb139a0d846018613117630440dd83ff01ba273421c840081bb2f3c19d896502ad024e28d810902150116601804500f222ec07f407984ca03447e9800316de215430984df00ca1e747f9812d029a1b045288b3916de21547ed871105a6248c51f8c8711ea1c945068682808b0fec45d804510aa2ff4601886102450116049851d01ba0114001806517d202c40498aa30a3a01e4601861301a2137c054879d19323b2c432832f0e060f0474487cd024204d206ec75b17f9024e6018613117609941fd84b3012601140328be9016201e4601861311760fec25980d109be02a464c8ecb002a0cbc08a8fd90242047c2c28431032a3af2049cbfd0d4a066413e88c70126337c59c8b24812703744608105127e228c04980a300ca0e02082c003107e21043888c33067623d438182f30bea07ba03cc8bb00f2215407f4079820a2a945518aa10a3a011460186131176000c1fd8079020a2a94551851d008a300c3098be900ca185405888bb07f603440548c991d9621944208703021a0bcc7cf82bf13420c4a03ccbfd0d4a09f40b08c331dbe231c22683b9094a20cc17888c112020b8c42087030c2a2dc45fa82d700f2043a082c2650006041442f824c820b0994022800314e222ec25980ff01622ce412681d717ea027c1434045857214740228105180600540328613117608540228c03002a019426f8cdf0f323b146a542158c2a099a082c06509be0344601861307f60cbc72381150782128409083d707b2047c1288637163e1a4c33c8168808b0ae45528aa301a2000c28e811b197e22ec07f885500ca) (ReplayFast.packedGroup 6 0x2cb45a88e0d139227f44bb40ff94021d3c5e387590b8605fc16e856481ab2ffc6018aa917f22fec436868d054a24d452886231722061c5da84a301ae03645ee80d51026218c5c28b7f01fe300c5fc8a5117f601945a08b2d16a238344e489fd12ed03fe40785530232226c43c87c3123609cc4828279181d03565fc8bfb17fe300c554886d0d1a019427282a501b2035c5ee849d0922129425190191e5a3c5c74889f11ca2188c19f8e591c3235fc702880919863c7c79a882d067a271c6568d8502a2002c2a08847029a2ed46ca8ff51fca3d9c06a8c03155221b434680d901ae2f74251893514a213943118187176a01944f18b35147e29bc53280ff01b2035c5ee8c03155221b40c38bb505ba2efc2b28841107e07744078517064a0c6c1908aef0eb2226c2fe897d0982165417e40ff861a18645968d5f168203fa06acf7b01da17743a789b71cf222d44c284ad1cca08bc4be888b03160e640038f6f03361a7c62582d71046366c40e82e10e92333418580a501aa17c416281888683128c06b87591eba2f3a188c08501360c6c2ab84ad0d8d0c360328c031c8e38e444d821115ca066c489828d19810bf60cd8e9683bb2d040ee8e7116590bee0c28f5485eb21f42604185830a1d042a742e1980638346ad83c685b30fcc6f142558cba09546f3411b8b5e046a157c323095e1e1407a850a80170cf4005427d97f2297c3bc87eb178d09de61585d501060b746fc426785ba23b40f5418387a6060a0a8cd951ca23c5c78f8f35088e033c50c81510c9e36a46d382f916ea30fa003cd95000d097627d849514820b4a0a8cf171e3e3cd40a841119bae04446944241895e03d2113c325013e27fc2164111998a0e6c0884223826a286a0aac155056504f625484a680b704f402d82d68443108c2098d7c842f061c2cc415182a233aa0bbcf690aa6055434c400781a6001a0a8c64f100a0ea209ec1510279001e7288d7f17f234a40bb81b705f22aec00341b58e4606d437441779ca234a40d8853118961cd40bb41b399fa29ac0d885310e6a324a0c8c1551819060e01f827682ef2f141a8416d8d1a235a0b3ca771d0e244a088ce510dce17541138110829b37a4426873f14b9034e7288d7f1012355c0698bf882971aa411b867f07e630f20a4cc4907b60e3a0a3c76f12a9046e1578780806300c47d94113856237d2069ca050366034a088cd5713523312087c6e9073d042e2a38bd281ff0c8443c40fd87f61c6207ac3fd0c4103966618c931016038e3a4873481ab220c1c440d39ca233147d983a881a301ac1e2401380262ffa066c5050c26245c4d08bec816f087410c821f043611b2058c18f0b26162a054cfe51ede3e0c6d88087199a0c2c441881d05aa34a41c98cc5059e355c37d822716c9028e4848a771a3d02661118f05099102361ee84fc811319f4356407d87d601f2043cfe5062101fe7f282fc807704543e2801b9cc21542009c2a50006004c777801b01a21374699401b9a5a006c0018bfd1782004c5ed88551ec61c0c4de8b3d166600ec5328a6f13163b147d68b1317261c2460780b50f5630c456a8ad9164500ee0098003139a2e6200dcc030a02006c17481990d4a184c13e81911dbe39542e88799042d006e60180890c26004c0018bfd17b6215428082e101a2005445d84df0492021c173807f1032023400d801d00761dd40a383e101a62f5c33884d71fbe1f0417a8582811b034408d40879806184c12484df00ca0b845fe8b13027602d40a381490296021c35986931fbe3d445e585ed115a165c677408980060c3c009407f90823b12021c5f309d9004e051850900260fcc02180990146144428784b301aa22ec546808917ba01fc528808d0996240c42a800305f605345b8404381460c341f980a90086028c28782410f3102a607a867d11763bdc5ee404380260c3405183f317fa2fa403280f50cfa3bdc6ce40138146004c2878511160201946e784e4802734b4051867d061a0fec00980f51dee2f7445d4013800603941fd84b317fa21541868e0515823654181880d0e7a28d405180430a023fd4287867d203214744f88f671fca07043cc85491f1a099c748810b02ee3bdc0098d811e5a34545b58cad1e2e0c842928435021e01944238f1f09120d3c59182f919d617044de8b2f0c322d447b78b3d1092097458288511a520e6441188711b620eca051c2a5014603340588003061a0fcc05484b3016e022407e82d915fd028e05480cd07e606f42fa867d0966021418d88c701aa028c3cc40d385ae017408940cd8152039412082e900ca010c33e83f301c6226c2fa88bb01a2268415f8c051186000418d80d30cfa070407f89bd019a32645a08ee681a70d9c30f82d7075a1dd2058cd2d01530a940218bfd10aa034c072800302ce05b434683f301c602a40698bfd17d2039400180430d1a0c34058889b05ae08844f28b6f022105b6001814d15fd034e15280430cfa13941fd816d01c6034c44d416d81ca2ff40b6834f0006278c272885514762e045c38aa9126a01945e080d1030629447f98a3f06822294225434f8006278c42a8a3b17022e1c5548935038224047d689050e1a112c72f416d82da0a92110ce29168226f4420860d04410d063da85b503360bc461641cf8c2618520b6c30d008619f40328bfd10aa039400184df01a2))) (q (q (ReplayFast.packedGroup 6 0xa940368c031ec603545fe89d30e062efc4de8b4107f62f64212842318aa08f4407410189be04743fa406d97f6006c06a83fb17fe19fc601806d06e20ddc2458acd095a2ff442b8be705e6025407a8c55064a2efc420883f050d01b65fc80d500360fec5288f17030e137c33f8bfb00da06f463980550e5a040411b855d021e1d4a080c0111c0a2fec7488f67054a40644f88e190bba0402036c01b01aa19fc095823d00da083a095c01b17ba1d3c78e410f85023102080cd7f105a394419e8d95060620d44e38cad1a5617047968cb51cb2399473781b310a22ff400d8ff518063f94404800701a6330c31f8f7110462c146d88399199a021c441830b05aa0d1416786fb2022229c3738bc508ea06bc39540d581b2006c06b8bdd0e9e3c72008c0d5020200445fc8bfb00ca1bac31840d597f22fec06a84df00ca35ec3758bfc82032fe45ff88ed003620e47218d3a81ab006c5ff883917f223b406b80d91c8634ea062cd4303f9029e72880a681870fb43ca8dbe814f181c0a4406d88a211243344057860639646bf8bf91cde324c29981cd021d013611c862280970db4567404995c2029c04d849d09223bec09c403b99ea10fa00dcbfb00362ff41748065180619fc11b81870bea13940a88aa9009200ec0de81c116461864605818d0252058c5678bcf0786391c28780f105ae291434483dd07c2074c776403b80362fec5ff8c0317fa19fc11b8065030e0ba42728151155219fc11b804909ca17d40b180fb044a2cb45a081871a0217d40b1812905d201943aa83fb098e00b45228551101e143c06c80570b8a0b5c2d3803b096204ac151402d86420c6c44d82d70eb200b43e140498bea3c5436a850906f2373200dc01b10e619fc2f9836106461e141fd84af0bbe00ee3298d7c803703545ff886d030e2fec032867f09ca006c6018bff17f6139433f80d510da061c0328bf9037a06fc0e081bb18a22efc5108aa90c4604dc09d8b2318160a644de8b4103c6012c024804d0342067c06280c30aa6197c5b6401b803605fc570401b97fe2fec272867f10da061c0328bf900da006c0c482f10f42099c0fb889b080a00ec740832d020106265fd80d500360d647328f7b00da3c5c6bf882d1ca2002c19e8d9517fe300c5fc82a51c320e944e388431cb24064272886d13e2061c0328ff51e5a3f9409b813b016a06244eb8bc91d22188c6568e0515d2204465a880901a6001c4538cc31e421c847b8814d01da01c47c183991b3621c466690110df615141a28ce7201a3fec7f48aa9126a2ed4436881316fe2e145fc8a5f1cca386478b8f2d1ca235fc50089fd0bba2f1c18581f90ff218bc35b872316a224141cb8b23155a13dc42081030dd1062606a8bff17f61394032813b1ca236546bf882d17f20a9470c83a51cb2006c1ac8e651cde3dec0368f1700160cf44e38843203221b44f881871fea3cb47f28f670bba3a443118cad1c0a2ba44088cb51012034c00388a70b8206cc6618f210e423dc440e8823109e2614194417f85e2246c03bcac300ee04fa080c6490f91006e0368bff17f6139433f886d030e01945fc810105e21e841338c6f03ee226c08a81d9003504065fd8bf917fe01b406a8c03054a2aa4272867f10da061c5da80650276040452f8813170a2dfc4e98f630e0637bc5df881b1646099c63789050c322d3444d872d0c5e00ec35d865f195d04065fd806517fe2fe406a82a5030e01b42728137016a19fc6018aa910da2ed41fd8b9109ca29444f18b29126a28fc5378a65020218645918b2d167a112c14681fd04b2066c4a28c2d0e06226c15e8de682030194260830d1136122c07fce81064210ca036cf171afe20b4728800b067a2fec6ca8bff18062fe41528e19074a271c4218e59155221b44f88bb51fea3cb47f28b410be217b47488b910c4632b47028811196a2024661814d1e3e3cd403682f105d20bbc17387a11cca08bc47980071ee203fc5fc8bfb17fe300c55482a510da01b41748a21107e210417887a117222d045da80651eae14b45fc8c0311e6294451f8935165a112c30c828f141e3d4207fcf7b01da01c47c18d9b0732333444180ff10262dfc5fc8a5f18062aa44318935165a2d44607827913fa25da07fcfe51fea3334237901918063d9c40e830b1fd22cb47fd8a0b0df615141a28ce7201a40246158ad903fd01b67968f1717f62fe45ff8c0315523a444f88e511b2a35fc41680d5054a38641d28e5910da188c702880919863c7c79a800b067a271c4218cad102232d40a68b4109ca061c0328ff51fca04dc05a80ff17f22fec5ff82a500d903fe7bd80ed06b23994117800700e23dc46cd83991f06333407f89d714be2f245a081c7165a077438189a30c320bd41278ab111360f341e240ff910640647f28f670bba20741858fe91ff6282c37d8545068a2cb46738619201a3de4453406d98062aa45a084e50cfe21b45da806514a2071c4f18b29126a28fc7ed8b2d03ba21045378a650c3203fc12e830d0182226c24c848b022a10cc0368101078105463648b95027101de03d807704d503fe554818705e903566018aa917f603540de81bf038206ec0e38b230c320d0206acbf914a22ffc4368c030d1a2fec5c884e51552061c5da8065054a03542518491093a03641888813170a2dfc07f8bf914a22fec0328c031682) (ReplayFast.packedGroup 6 0x10144eb867f17f621b448188b30ace2ed41d084d914be2aa40c38153083e24f440d80c913462d0419d8b2d15c613e20d0cbfb030e022434681a117fa07bc79781af01122fec5ff8c03032213647b081a117fa061c0898f2f03de1a3455482dd05b606c40e08b230f7e1864178891909c60b5c02e83c907860ccc0fa81ad0f3106c616882db17f229445fd8187022607bc44d83ef09b21a340d387c30e5a310412a8ca90066185c2ff86a9111226da0d7cf0f04ea1d3c4db8799006631ca0d6c09504e1069e0c3811311361a345a081c7165a186479e861f0cba018c1388095136d06865ff819101122fec0c3801110da240c43388b318aa08ac04f86251036067c142827b04fe11c4616419f907e21046018bb50022240c4368aa917f224f452880090fba13d44ae89350e063a1c4898a37117a0b7c3c385b48193020c5fc80c9009e2fbc5e3419197f60a920c6c09f1371055e29d8bf881132fe40088089035a069c57f408982ae3364008815717f22ffc5fe83fb14e231fc4f287031f462efc17689b9012a02220a3c8410e0614f40a341899ec6159c43689030e06166a0abcbf91b6a00420a9c18702261aa4436890310ce22cc5b6814984f60a0c13f8261185904e66f4814d1e8206c4649811d058904ae5fc8a5f17f6401c13b8523180e23ec3968fce823b0b6c2f884b118d5043e11c82371d122ff2083cf2d0a6627dc0ce40e38d1a026c23383ef0859021e52f8a631de900465fd801106da0fbc00d805a806320b4728833d138e39cc071809280372f342f983230202101c407401197f6041c1ac8bfd17fe2fe407a8f2d1e2e006c5fd8e911afe20b4728833d1b2a0a945fc80311c320e944e38cad196a002c2a08d2b2032004408383591cca2ff44f88f7b1fea300c7f28e050122001c069814d1e3e03b431f80711ee20e646cd8f83199a01fc4418fe905aa0d1416786fb2022401c8048b0d161616bc3748dd7021e11d44d48c2a80633cb478b8bfb0022041c1ac8e6500363a445fc8bff17fa0a9433f84e5030e3f1407a8e05000a3c7c79a8d7f105a39440058541006234ac65a814d01da40644f88f7b1b2a3fd47f28e19000e08bc03883991b36333444182d5068a0b3c37d9011114e14c408e8fe5002235fc4168e510016006c5fd8e911e2e1504083835917f2300c5ff8bfd054a19fc27281871f8a03d470280311a563cb465a8e65000a05340768f1f1e6a193c0388399010e1b44365901913e23dec6ca8ff5000e3dc46cd8f83199a01fc4418fe905aa0d1416786fb2022401c80486dd185616dc58685af135211cc1cb830a823b3f940088d7f105a3944005801b17f63a4478b8541020e0d645fc8bff17fa0a9407a8e05006234ac7968cb51cca00140a680ed1ef63d9c48685dd130a0e6478f8f35203227c43278f6f1f0636c403f8fe90616207470c8006810f3cb478b8bfb0022041c1ac8e6500363a445fc8c0317fe2ff4152867f09ca061c7e280f51c0a001478f8f351afe20b4728800b0a8200c46958cb5029a03b480c89f11ef636547fa8fe51c32001c1178f7100e23e0c1cc8d9b199a021c44182d5068a0b3c37d9011114e30ac29887491352043e1cb85dd0615041e00d84a507de1d3c02040f798962f441608eb281eb23b441c897e81b717cc0c3803f06fa22840e08bbe80db142464e8e110bb500c67288d95060639647328e6f17fa35fc416833d138e2fe4624838f00620e7a02bd00720121b7445385ab02a60642002ce511b2a0c0c72c8e6f1afe015c6498533000a1cd43a4839e8083035c06c84ad1b7d00460208bfb00ca095c00d8011008231f433f80d701b22f7470a4041808200445ff8c0317f22fec63e8bfd06da016c4e985f31ec61c0c5df811c80b7036c19184af01ea2f72020c0110daa31f436886cb09be19fc6018bfb17f2294425084a5030e016c0de8c7300aa1cb4036823700821d4c62082810cba07d40b583c7165a041c07b8b410aa101b65fd8bff00221b546018f6100b606f41768187094a123c2508bf91e2e31f426f867f00ca2ff40878e191ece01b4780809b00ee0bc42ab82dd13561b1a02dc01b0022061c25284a117f2294463e86d10d96137c33f8bfb00ca04ac17482370fc2171478081370a1e1f046908697052e0a0444d8b6d04e20b7404f848100b6370c2dd412b97fe004436a8c0317f22ff40958f6313a61c0c5df89bd16820472095cbff00221b546018f61030e123c78b8c7d0cfe3d9c1888e1900d904760808c550ca212b418d8a4482030254213880e81ab02543cc406d9ca2365470283031cb239947378f2d003600447488d7f105a0cf44e38cad196a06cc00585411a5617045fe8bfb13e21b5480c86d10d963fd46018fe51012001c0698cc30c7e3dbc41182eb0bba21446d88399199a01fc4418fe905aa0c2c1a282cf0df6404480386dd114e30ac2db853113521caa008c01101aa094a008c0d500362fec5ff8c0317f201b47b1801106e20ddc56684ad17fa274c3818499177e36fc04a89b880232fe45fd8101002206f4639872d05da006c1528c0300da3d8c52f80d5030e2ffc26f867f021e2ff411b80410ea631046b980b505023a340ab8515119a3282087cc031ec6061c03289d310d21c0c3068d730b362efc0e3861905e201dc4648e47183d040606a801b17f604045fc8bff17f6)) (q (ReplayFast.packedGroup 6 0x240c0c38055015226aa036c8711b360eca02acbfd17fe061c02a84d9006619fc601806d08ce1b24053808280db009c36a84a100aa1d3c5fc8bfd17fe004407a818709b231f40198c0317f601b44dc809f084e107c04a80690f32033c52f867f108220fc1848da10e0618344928845133a26ec34786411c96284a067c9bf168223240278a450c8222da053cb9501be0b745df8b9f06762104381860d108901b67f28055004a009c7488d7f105a394419e8bf917fa1b545ff801101ea381413189c7195a002c78b85411a563cb465a8bfb13e239640198e191012330c0a680ed1e3e39947378d57020e01c41cc8187120640647bd8a5f0cfe3fd460182dd177e246c47d8df9108220fc43582770e461834053405580663bbc0084033806608dc067806c808b08dc06486a900aa01141378095057e018c79d861f0bfe3372067c025004e2fe40088bff0daa00cc11b867f18062fec3a78cc9030e044c52884a5091e29c409a8f75147e1e645ee889b13c2279417680630c7235ca02ac1c10f322efc78740458d520522019cf67004a009c78b8ff518063cb45fd8fe51afe20b4728800b067a2fe45fe8e650daa2ffc74890190a8203d470289f104c639644e38e6f195a34ac65a85c1036600cc5fc802717fa00445fd8045180500ce7bd85dd05c626141cc8e191012355c0838f6f1f0636c4666807f11063fa416a830b068a207416786fb00664042022cbff030e240c1fd86d50cfe29442478a71147e27844f287030b363e8c4df8bbf04720bb45a089b9010603fc04a889b101e0114754402581e60094013865917f2033c52f84a509422fec2fa867f030e2fe40f7874f00a903ce0088db70049033e601802717f200440128aa917fa159c5ff890310ce1964322865713ae32dc4dc818913460cec26c841f08b9009601280270cb201b45fc8db5002103261568eb280db2fec0c385f50d1a009c5fc81ef0e9e294425284a100ab04d43cc82bf00aa2f9432e872d188100960138bff004a00445fe886d1206219c312859b0cb22db44dc809f033d009660180271aa616fc2e78bfb0bb21b4c0938bf900222ffc1f780a317fa01b40b985d90bae16fc30584a504462f940ed80248147061c346854d0642219c31281eb10f2026c23e82cb0e8902261f7868d1dca3dd416b406d82e61a340c386a7037e17943058f0f03d607947648e370eba076470d4033a00e40242d685af161a0442013c01117f6009c11c8033046e2ffc5fe8903021e166c0e08187011201b405440899e2e009c0198e91046e39947288bf900222fec5ff810f19b639647378bfd120624c44f88e051afe08e42cd81c11c3220246ab81071ece3dbc048882d067a271c6568f1f157e033c00585411a56053441f884111e62e4411e823b0cfe3fd46018fe50bba0fcc4288b05073201b480c80a315fe3dec7c18db1199a220c16a89a10e9e0d1425682cf008231cc02986fb0e5a404458e86e7114e270c04440a997f22ffc11c823717fa240c2cd883f1806210452f84d9047a08ec4d081c105ba2abc05186630e0618345348001124a211449a84ad133a0cec4898063078e0efc5d489cb0c322cb41238b41103e09f434240898136119c23f406d8c1617940364033804e08dc0088bff17f6009c11c8c0317fa240c744881b108220fc5fc8bfd12062aa427a8a5918fe0a9449a8167051e1f7c2da402797f200cc52f8bfb17fe032441e85110a1e19fc0c383f3004e39445fd8d7f105a2ffc60180890192327441e851d1c320d4c72c867f0b8e3994737801117fa240c2ac869f07e635542ee8bf90066297c78b800b067a271c421901913e2061c7bd8ff51e5a3f9416e82db05a22efc48d88fb1bf23a4407a8bd1108220fc4358277195a38144258cb5101204e46ab8cc3109e041c78f80710732029a013cc550106027c2128427012a055c0348d3b0f32018c26c89a11c02391c0138d64814f040c4388b5f05aa33141a28d29059e366c4bd40339e2e35fc4168e5100160cf45fd8bff180602240648c9d107a38641a989c71086396428790190cfe27c40c38bf900223dec7fa8f2d1fca3d9c2ee83f30b8e15646aa8bfd1cca1a7c73780331ca22fec6bf882d17fe300c04480c9193a38641a98e590cfe171c7328e6f0ab21a7c5fe83f31aaa17747b38f1700160cf44e38843203227c45fc80111ef63fd47968fe505ba0b6c1688e9101ea2f446568e05109632d440485c10366355c4278985020e0e647b78f831b6229440518ccd1bf2220c05482d50e7626a41a282a1062900ce62a8083013e025469d811d01ee2944425815712ba1704702884f1012029c6ab8cb519fa26141cc8e91020e02a435b821d00661e640f640c9980600440448bff032206840648bfd09b2061c5fd868d02a603cc601819115522fec0a981c1164618640de801101122ffc0d080c917fa061c08981ef0d1a136416e82db03a61efc178891909c60b5c02e8b7302023894797827115e60b82079cc551e1e107c3cc80f31eed054e5fd8c03002202245ff8191034203245fe818702262fe40f7889b1552269426c815305ba099c62a822b04ea07b42f885ed084a107c6548ced0c2e0aca0a9cbfb180600440448bff032206840648bfd030e044c5fc81ef11362aa44d28a5f13ae2e640d387c30e5a1f543d140c997f2219c4dc809f16da) (ReplayFast.packedGroup 6 0x440668c0316a62ffc5fc80dd0b96328442081f081bb00b443783fb0ada00440668bff0cfe300c5fc844f088a03742e581f109160bb4219831b0959015602a880a81bb230c25682ed0b9607c2066c02d0a121b545fd8bf919ae0fec495856d030e06fc2f281271e3632142ed816500820c945288be11a023d24049c4d1027900b6049801118062d4c5fd8aa9019a2ffc58186db16f200b2068c68d030e0ba46018aa917660d6c1d3819b046e044c0688c27043a079a068c1870432046a067cf0d011100b605984dd098e061c17482370bea1aa40898251055600b440740cd812600446018b5317fe2ff45548b2d167a24ec4368ef1176a2fe45c880cd012600446018b5317fe2ff45548bf910da2e445968b3d1276300c52889ed147e2c3c23c828d195503366b989430f5e29444f58dcb051a11e2064c6e7114e26bc13980e2816307cc73a400f82e6094400740a9980639ac0c3867f0a9a275c436816f0d72107405a81870cfe153408c8c0310da2ed422d84590676193442d821705be246c58588910f61024e5fd82a480e7089c5f540319b2a35fc4168e51067a2fe44e38e730062024c02ac1cd0a85007633f83f31bc50046008816d17f6004430980730cfe140428d801d06721a8c26c80630f8208f44d08355079202c200ec01d1dde2fec00880730a36005402a81bd095a374a02ac05517f601cc008851b002a1d643de800d047a374a02ac07317f62fe402a801080db3cb478b80051e3e3cd46ca8e511afe06740368bc5073d01ce5fc8bfb0022007405480728163136419c86130a02146c20480b11c9e367c5198a910aa902a600a80c917fe02a40e080cf013902a6309806509be061c0548aed17f9032603180aa81532ffc52f80cf10da240c433879d028e08c44578925067603744ce407397f600443098065002a01cc10e80a90eb20ce475380d1174501ce5fd801117f2007400a807300c602aa054c1bb015102ae28d8e5d057d01ce26f801500ca061c05580c90f3207045108f01026e140434c806f00e61a342a981d304d903263098bff00ca005405584df0a36033451082e917fa274c28087030d1a22bc19d8bcf06ee26842568441011e1a640648eca819b137c03286131e0204dc0e88e47015e2682064c1150aa902ae28d8758814f348416b406d9ca235fc1318e591cde3c5c5fc81070c9e0e7c0db81b4803b00440b6801d17f600441fc850100d901de36586130492137c28084a1179e029c1e1405b8f321ef200ecbfb00b60174346801117f20fe45ff801d17fe00441fc8bfb00b601743098bf911da20e410e80ab01920e845888bfd05e20c5a00ec187003a337c3cc8077019e2ff478782dd0f7e0bc410a407787f21e6404a81bb19be061c02e861309be1d64510813b026e01ac60b8073078a15bc2b18c5503a6145a00ec019003a226c0c383f900ba184c05480cd00ee3aa4433861f17f901de309805d0032007444d861f0c26017400c801d11360fe405480cd030e2ff443381ed0e5a01da067c9031035033602e861309be1d6419c8ea7078a01ac09f40c9907223b402e84df0eb239dc03584f302c63c0c5fe40ab832a333c10640a9832a084203bc3f900ba184c19c83ef00c60f1415f83e512e22d84531862080b700445fd805b0a020fe4036c5cd00c612b202dcbf900b62ffc346801117f60fe4036809b030e01dc15881130e8a39fc35e88e1028501de5fe886d120618943a282cd00f6025c4948bf280db2fec02d801117f201b477982d71b6a07ba036c01117f62ffc02d8bfd10da240c459806c80c7184c031837706a901b626f80650c263b2c346861300460cbc1908e9b078a033408f83fd1e21016e02d801117f62fe402ac51b002a1d6426f8613049201946e081870a021a3402a86cb094213cc61d806d05e20b9c05382391166246c03b8eca80ab146c3ac84df00ca184c6838ac7047206f402a8eca814f1a3441787c1174a15842aa89db16c101b626f8dc10a0201943468f0102763a6c7a68131037217b416380ea80b72fec0088bff0a021a340c38dc100b6196432b806d01361b1c2178487091a3f12036c0650c26011202dc61300ca370428d81870a021a3427280150eb203f45fe886d008a01560bf8f00808b3a6c44d8ecb031e337c510820c80671404309824506721a8c058402597fa0b6c12582e50ea1006e5ff8a8710ce21b448188b316ed0046008802517f60db400d40279bf2257416e818c804b2fec0088c0307e600945ff867f030e07147b040258be619fc1b084af00b61c4c0c181bd007232e2008cbfb004e0094019805501521aa47bd823717f2297c33f8f1700223fd46018f2d1fca35fc4168e5100160cf474885410daa1b2c3688c7d09b21f0480c8647030e27c470c80c906a639644e38cad1a5632d40538e05025620241458f1f029a03b479a80cf015601b45fd8027004a0154054867f0d5208dc3e08c7d030e144428786d109b21b2c05b804480db193c30180711a520e6403640cf846e006400f86c70a6902ae5fc8a5f07be2ec439185f705ba23ea053c4d918fa2ffc354823717f62fe407a80ab014d02a60198eef0021029e26c818717f22ffc36886cb046e19fc5fd8729167e20e4476876902ae310459586f3013e07d417889b9078e077c0ea832d19ed0156019802700222fec5fe86d517fe)))) (q (q (ReplayFast.packedGroup 6 0x61c5fc802d0a3a2de42e98b2d167a24d432086510062295c33f8ead14a2123c01388b511361f0c75482670e5a246c3d1820110d21fbc4a18b0680af2fec008800500522ffc601802b17f2172c52b81f1080a00a474a8bfb002200145ff84dd18062d4c481802b17f200b400686cb0da200c40c38a570cfe015c018890314ae2d4c5bc822d15561834434878d1d12246c2da88f30a4e2d045b08a51091e287c4cf872d01d1015e2a98069047221a4435855f12862aac5cb86b3165a24d43d781c1119a2cf458485a51a02360c70b830500ad01a60c3867f0aa6291408c891b1166085c43c86431d59015e04f84a9085d00360088c03000a2fec0148bff00562fe452b800d0b962082018cb53150208d2006c67f080a00a42ad8e651afe20b4728800b1e2e2fec008800517fe300c5a9802b1d22150419e8bf9005a381413189c7195a204472c89f120323fd47f28f670bba17042e58e191012330c6ab8f1f09122144018850f0a22174c02080c3001a2fe452b81f0801b3dec4c28399001a01042ee8f6717f2268452887bd18e6032443882d507260b3c37d9011199a36c47c18f6f19d6331455d86b7099201cc4ae403198062ffc5458e8911e6240c459891b080a15b434f867f0cd608f44628cf90ab6061c52b8b530e9e26845288b59064e39e46398f0d0e5a099c754897116f2149c3e3860c805b240c47688390de500ae4818bf90daa14245458e8905ba23b40df85e518b21cb4015859a8053300c0088bfb09ba1014014803100522fe40028bfb0022300c5ff8405176a240c4368b5315520e8473586db10ce061c680804f03d6227c464859b043e1cb4015802d0112015c0b886d10ca6028a02bc187080a137433f8089023a13242548e171d5a2c8461387ae80632ff41748237152602cc35487fb0cc23ccc0e086ef076d00b64ee85671db100ae0c3867f0a1232ec58d8c85064a04644b7808710f100a62028c0300222fec4a38bb300562fec0088bff000a00a45fc402b97fa08dc354816b16a6254a014c86d0246240c3c98c03176619fc55483a1074e39ac36d8867030e034402788c91d121ee41648745184d00165fd801117fe03340028c0316a600ac65088410b961904328850f0a221d6401481870cfe2fe426e8fc5005a00c45fe80cd180600445a98bfb17fe001428e8b2d167e00ac5fc80290b963284420802d030e143c28887590cfe194426e8fc50ba619043658c7d0da22ccc59e8b4114be37ec114866310d20b4c5338a7317222f243b78c0f016a2f1c17f8bd708b21b142dd841d0d6a057405f403185d202cc12882ab0b7900b628889ad02be2ff417980d4805700b45fd80cd180600445a98bff000a1474596867f080a156c5fe84dd16662cf45a0850f0a221d645fc802914be061c08e80c305da06f402f8dfb0452293451f88690ede2f245338a7317222f1c05a850d181e2f5c09b87a105fe056c1778bcb04cd00160148d7f105a39440058f17005a2fec748854113e200440668c0316a640645ff8d951fea3f945fc802b080a3a545fe8e65006232b440880690b9614fc7028e19000a034c78f8721157e213403880ed07321294247807f0d961b442028e951cca13747bd8e91030e19fc6ca8e5100ae366c6d18da91b4e2f143a4815b02b203746c685b7060a385c2aa84f11f7a0b1a02bc6cb0da2101426e81871fca333444182d5068a0b3c37d90110e9e015c11d823d0c861e647df87bd114d015e032867f1f8a015c453814117460b9c21b808d0bdd01a601684050ada19fc335823d118a33e45fd8029019a2ffc6018f61023a1a7c20280650e9e268411088990f32291403484a91e1a17b47e384c081bb17b42a685530232168c16b407f94be39ec73e81cd0e7626a445e86e509262d0459e8b331bbe11e464d830880572fe40088635005300b433f8bfb07f600a470a85f5098e0352014c02b1ef63d9c6bf882d1ca2002c78b802d17f63a442a0833d00222ffc0668c0316a600a429f8e0504c6271c65688110b82177442786cb0da227c480c867f1b2a3fd47f28bfd1cca001470c8f1f0912034c4c287210732123c7b78ef51f0636c4666807f11063fa416a830b068a207416786fb2022401c80486dd185616ac6c689a91b4503561288bdc80572fec0088bff019a300c5a9802917f2172c1fd81870cfe125c252848f03e20bb44208c631a8e0c44116806706420c6c44d87e1095a2ff44bf8bbf04ce03541364029805a0fec5fd8187002203346018b5301be14742878b2d00822cfc5a080dd018600ac01481e9043a0864245808881bb3f9406e8f7b0bba3d9c6bf882d1ca2002c78b802d17f63a442a083fb126639940188cad1022170442780cd180600445a980df0a3a2cb459f8e05000a12244c283991e3e2d04288850f17fa04744f88187203236547fa8e79095238642e980d31a021c847b78f831b62333444182d5068a0b3c37d90110bde185c1c840c38a22143c2568bdd015e030a06fc02d07f621bc462823d134200b4437823d07f6231406e8f7b0bba3d9c6bf882d1ca2002c78b8bfb1d2215044998e65006232b440885c1109e2ff44f88011019a40645ff8d951fea300c7f28bf914a23d8470c8e050122034c78f84890e4226147b783991f0636c4666888305aa0d14167874f0df60104193879920221ef40648c7281bb) (q (ReplayFast.packedGroup 6 0x14c26e85f317f212945258fc501b6226c02182d7177e03840e08f4f188100ae2f9867f0f8633a40234029801a2fec0028011003600941b684bd18062d4c202802d00a613745ff88730be6061c33f8bf9009a361c0208be71a7600a40d182f3080e02bc41f81c114960c24381809f17ae00ac4a18bc70ff21ffc6868c148087061c33f808305f6353200dcbfb000a009443985f3030e19fc25a836d009e31f4368801b0a02146c565854f057e1d640478043113600fc02c88a105a2135c0bb807c80372fe45fd8005004a00440c3836d009e1b5463e88730be6300c5a9805717fa17d417482bf0eb2023c05684cd0836191c00d8349033603142a8405798062d4c4a38bff06da014c43985f3030e274c02b851d0a222f7412c8759011e2c8c2e9870311b60e0c273405793a6300c0c3867f1a9a0c9418f84e70e06036c5df81851bed014e2f9800f0646203a027cbfb000a00345fc801106da0fec6df8635001d01361b684b510e617cc0c3867f0bd2142438081bf054e1f04332831f1a0217e43048165081e110460681c3025a1344103820902a20b5a012cbf9004a2ffc47682391a3900ce1b68bcc806319fc16c4025801a19fc01283f31bc500b65fe867f0d523854687850f00b218c2015c92105a500a66018b530cfe19945f385091645009e5fe8cc9188a0352012c02517fa300c006801116a60fcc6658647183100965fc80f517fd006e26e8319063e1d64361872e801b2fe45fd8011000a00345d785f3030e1a34191816d0a96300c36d8bff15e217cc0c3837d06461a343898ab30e2a22fc23084651f16168c00d8024801f0c8c120400d800a2fec0088bff001a003c0b68c02801f2fe40078a5f06da17cc4ee8c750db63b644b682f30c5a31bc1ce880e801f17cc0c38bf90d1a12bc385816d0a3a300c44b8c750db60df44b680891566086404f826709dd0036002816d0a122fec0df80050be6061c006837d00220db41578c0313ba0dac5ff8bf916a6009c26e802917f22fec008800517fe0db415781bf0be6061c006837d18062d4c01384dd0ede003c33f8bfd134e15341ce84050152316439284ee80531c0c510802917fa08cc1ab802b0b921b34016836d17fa08cc1ab80b309ba277411c853d123235746318067026e13043ac869b063231dc26a402d97fa02cc0c386a90f3e0fdc362814504ce232405882d680570dac2f140298be6061c436867f0e022f3418f83f7042d009e6018aa913ba2ecc12183a706ba19fc013819b134e209438185ad1f961b7c2d784ad14420bdc16f82a9034a29f2013c18705e6274c3468bfd104a23ba006c01118062bc45ff400580222fe4002802b001a19fc5ff802717fa240c52b802907e6378c11c859b107e34d2014cbf9005600445fd8005001a2ffc0138bfd14ae146c0c389030a0203d40148d0b0b9a1b4411c891b116600c40168b411d5218ec1a1804f019d00c628085cd047a1a8c685867f094a123c2508ef507e21ef4086402d96a62cb456d8add060e1832013c3f31cad003601580111cda00145fd809d000a00c45fd8ef317f200440158bff004e00b40c3890310da219c2cf8c2500663e04044842119022d04006403384f60a241154031800a14045fd801100562fe40028bff17fa21b4481859f10ce009c01681870d1a00cc5a089db1192013c2c88089096200c2019c01100562fe45ff8027001b295c00686010e723f6a016ca57107205ec745402797fe2fec0158bf9000a061c34684ff0c0a06fc2f28127134e38d437a802d1a0200c40778efd099e009a018c18706861a345fe890310da219c43c81eb013609ac03d82cd012e00c41f7847d09b61f6a018c92917f900b60df8605074220e45fe8e3114f2066402681df192100ae5fd8005005a00ac5ff801117f201a401880330062004431a8bf880671a8c28d867f0a020fcc333805707d200cc26e823d047215b404e84a1094a01cc03f8b4113b61d7c2c88699110e014c02c805f028101fe5a985cb137e3d7c0e088410e060c240b78bc90dca02d417c8ab50d8a3b52039c6a300ca184c38d833916aa04841e5405f85e222ca018c02d0cfe001428083f30d46199c5fd823d0a3600c4016867f000a14045fc8bff00220fcc3518bfb0cce37042b6867f047a0fcc52884a1091e29fc1f88ee513c227943cc84ad11361c0c02f82690bd501a60028bf917f61bac04e405789ba3efc63383370eb1014e0c3889b05ae21e402c834d123500ce308839080631374019874f0eb2016a016cbff17f6001404e886d005a1964018402d805a00145fd851b169208f426e80330e9e26843ac84ad0f32014a018c4dd1b82146c280868d030e0194309874f0eb23f140228b4705e2167c2d987bc805b2fe45e18010805700145fd84ff0cfe1c1c36a8405090a08f4082402999ae1b5449588fc804f16343468d011e160c1477e837f0112029427e400d93da3d62002cbfb002200a45ff867f180613742028b53004e2fe4002801117f600a45ff8c0314ae00ac2e588210019009e5fe8117188a3854174814b046e02cc3548c390c8e0ac4287829f134a2de43ac819b0ad6061c2e980271b7a350c7408ed30a95009e02c8d66801b2fec008800500522ffc601802b0b960034008800517f2295c0f8400d9806101402b800d17f60044002802917fe13745a989030056) (ReplayFast.packedGroup 6 0x27c472c8e651cde006478b800b0a82204478f8abf109a03b47bd88391c0a01b400380711b360ed400288391c0a20fc66f806509ba2ce4023901917f22cb430c801b125e297c4b08c95030e129425083090cc63f145b1898f142627044228bad05f235d416f401b800a300c3258ff510e2399403689f11c323cb478b80071ee23e0c03284dd16722fe47b3881d0616294424784a119063bd41df8b631c8e404419d889b0df62bdc260854503360bc41a282cf176a21b457d87ad03fe096c69f400997f6003400286d50092300c7c88005001a1b545ff8049005a00e459c86d10d96002400d86a907e62cb479e8d0e803713641f980b703de001460189031ab21aa43408edd19be300c01c83f30c323cf467b8a1d01963134149801b1236114c57e888f111a3902004c00d000a00e459c86d517fe01246018bfd107e2fe40238021060221b4097800880430124601800d17fe001436a802d1e2e39446bf882d1c320d4c72c8e9113e220e4702880919863c7c69e8f2d067a271c6568cb50c0e39946ab810700e22ff40058541102205340768cdf0c963fd45fc804f0092300c0068bff000a1b540168f171ca235fc4168e1906a6396474889f1107238144048cc31e3e34f4796833d138e32b465a86071cca355c083807117fa002c2a08811029a03b45fc869518062ffc59c86d500722cb430c8d3d0c963fd426c90191d221b2c36883f30bba3dec3408f1700ca0084026404f97fe2ce436a8039165a186426c90191d221b2c36883f30bba3dec3408f1700ca013c010804c809f0fcc26c8ead00ca05e40cb8cdd1ada04cc040402189420082026cf2d09b23d9c7b78f831b620ed443882d5068a0b3c37d901119060c2c0c3881d091e128445a8ef5078603dc1628816809300b41f986a3146613646cf800d0da21b2c23586130daa001401c833914662ce45928cdf188e084a023c841164900e628e8aa115321734601402d8d020014016851d15422a643e086a3180500b6006800516721b540168c0300721a0476e804700872fec1748b2d164a302c66f819302c6010a023c005001a1b545ff802d18063a145fc404389be03ea01cc00d0daa2ffc01680051672300c5fd806517fa2f045fc8b2d164a3f6c30c884114a21c4451f84a11c5e29b44c7886b15f61d9c019c6851f4234fa016cbfb17f2001400686d517fe00c428d80150eb2019426f86130f3a2ff40068bff0daa31f4340800516722fe45928fdb19be21040e7802d14a2123c3888a3f0942391c4c788f510d21c0c38782f3013e1ef41388ec1085d00c659c81d71fb6318c0f8402d9082337c59c892f13a6106464a89a3067600763098065179e073c1e289a10142284a00dc1811e0d0036006801b080a1c6200dc01b17fe0034683800515422ce45fc801d1bca37f44cb8987192a249c3818a511a2100765fc800517fe003400d8d0717f6146c6b78aa10d022ce400a8ce11fb600b442080150eb229440328bfd1a0e21b45508b39176e3d5c2968b7d006226841798095041e1c0c13880b5124e1ecc7a881fb126e0072018cbfd176e294403284df10da0c0459c8bcf09e62e4451f833b14de2a9c4e48c35192a25c43c882bd125a1c947a8801d04e100b603180aa803700342898b66801b0014601801b001a2ce454c8bfb17fa1aa42028d0f1d6a2cb479e8b24801b003400d8bfd07f624ca015c06505d2137c54c88311ab23e44024834b19be03ec0c989a0801b006c5fc800518062fec54c8bfd0d52003426c8c031766296c62282e9098e02cc06380650336268422f82d706b60b840358db51dc500a64208b708043297c4978b391062082c4d88fdb06120cec5018e62803710140108d5517f633ec4ad86b30d3e1014032800518062a645fc8a5110621bac00d8d3d1f22337c0c3874f023a14ac0208d0101860ddc6398b630e5a2e94398401b880a01946018375037e049c29085b90a3e22642548f0d00362d743e1819b05ce1cb43988dff174a0cec7068c52804b300c54c89df12ce21040f8402197fe00840124009801213d403c8e870ae500960028c0310da2fe45c8830115322ce45288d5919c23f6c03c8b51108213d452c8573147e09e43db4021854a2fea00ec2b513cd006e00d8bfa801f003c5fd401b8c1601945a582ef1f5d00666ca8e511afe2fe40728cc300aa324a008ca5f15462a9438f82d2801f087402e8210801b0064010400597f22fec00285f310e6006c5ff800d047208dc11e8bcd17fa1e6401c8c6f1d1100365fd8005001a00945fc8011003600ac63e86d1001e1b5400e803118062d4c5ff8bfd0cfe00a470a402197fa00844878c4d1a4500ae00e800d19b22ff200ec02517f22fec0088005001a006c0158bff003a0fcc36880db005a300c5a986d50052003a016cc0316a6240c43981870cfe1f042a78043177e246c42088691556250c60a82590336350c488836d0d8500ae5fc8bfb00220014006802500362ffc00e8c0316a60fcc33f8c9d0cd6361c34f800f005337ec5c7400f896a21cc2f9800f00a611ec3cc8800803700145fd8033004a0034002887317f600445fc8bff003612d41b6840509ba014c25e8c0300521b54368802d0a3a14443208bdd0d86101c057809f08b21b14235802b03823c22016c005001a00946a6831f0cfe061c2a7802917f6006c202802d06da))) (q (q (ReplayFast.packedGroup 6 0xb8c70c8e05101239945fd89f11aae396473780050052041c7b78011076a3e0c7968b39203208f411d8a5109b2268400389a100c60afc18d876a800f300c7fa8d591f22009430c8b5119be2104185881d000e01945e789031d122d8c7238333123623cc0c384ad0eb2308c3c487350e5a3314643825f12e234a46538a8f138a1e3401685b4805334f460186a317f62ce41f9823d0476316c52883390c2613644d08ea500521944252848f0afe16241988e4f13620c944d9805a805334f460186a317f62ce448a856d164a2cb44518cdf130e25c43968c72804b320c4418025005100ae5fd82a4801f2fe45288005001208e45fd800f13ae24bc5c4802b17f600140078bf9001229441ba860b00ca13944978b391d6226c4396823b047a0ccc0e4402b8e862ce44a78237047a2ff451d85fa801f2fe45288015000a00245ff80330e86338459c8aa1008e186441f8cdf09ea28fc4cb802b07de2fec03284e5067218543518477191a313c007402b980600ac1bb8371095900ae55089350e86294459c804719c220fc27a8a3f056e265c11c868d19be18640178bfb00ca13944c78b63077e23dc19982f3095a31cc3968971138a15cc0978b9100562ff2019c2a517f500a616a86fb066900960859010802b2fec5fc8bff14a200140048239167200945ff8bf9000a2ce45fd8a51001208e462d8237047608f45fe801517f200145ff8f8f13c2279401b8bf9178638fa00ac9a10c2600a400a84df00ca12b43ac87990f7a391c2798789142e3b2c396873100c23abc1f182e7064a00cc1f9848f010900ce11d80150eb2184c124823d1342316c1fd809317b212c404d8c0d090610b2012cc030e4e2a6411b823b047a2ff40128bc109be01944d08831077e0f0c71c8afb00661e2c7a88203040a1c3c35d87030e5a0ccc0e48f908053234441f8028806f1c0c59c8a511be215a45424031939e0962017cb83168a2ae2016cf411e861c5c0b486291172303a013c16103e100865528fda80233dec2ee831c80132ffc00480270022008401689d10f3a300a016c00317f5009e5fc800900422ffc0088d09004e239c52f877b00623d8c64f802d09be336463e802f05e606a46cb8757153e1e8405a8cdf17f60bc42fa8cd502c60194639836719ea2f740538ace806300845418c02805f3d8c381879e805b1e3c381879e804f000c5fd402197f20044004802117fe34245fe802713a62062013c00317f500865fe8bf9002200245ff88e71a1221545fd8003061e19fc01384df17f6140430987c1005a184c26f84a10042315a016cd0518ae12640104027980605844d6401180220a945fd401197fe0024013801117f5009e0018bfa80230024008803700120044430883f108214b401385f50062058c03282e9006a0d62013c00917f20044016806517fa009c66f8841107e00bc5db867d1072337c420883f0a5a00244308bf911ce035c06c856513d2099475b8def17ba0cac0008f570eb22e043b2817d19e6062c601819b0356251451b89350bc20c9431e87a90b1e2c342a685ad0c322c544a681dd05be0bdc60f403790c224e45fc403599be1d5426f83fb17f2239c06b80d90eb22f7400083130e061db44b187f3087d00c6420883f15fe2fe2017c06517f2137c5fe852d10c2239c4f48bf704ca3adc6f7832b05e23d5c780813b170200bc6018a37126a163c00d402f80ca19f43098dc10a0200bc022402d97fa210441f852d10c22fe44738e990e9a03e4511832b14a228a416f891f1c05009e66f8841107e14b44308aa117162cd456f8c030c262adc28080b8804315e461d401d97f2137c59c8a99008e239c71780430eda00ea00cc6130492019426f8cdf07f6315c3d0819505e200c42f58f79002a1d64780813b026e3b2c1978e47022a0f144d08131023e01bc339842c80232fec0048011003200742638026803b2fe4473801d0f3e1bcc43d87d3087d00765fc879d01ce318c41f8afe803321545fc88e700322fe403282e9042a300c26386811faa00aa00cc79f00ca0ba410a8c03178221544738cdf05d20d9c7ea85f502c6061c03282151806131c26f868107f630244498019098e0fec06c8dbf17ba127c365812900ca137c34083fb0f8208cc34b829b053a1d645738b9d06262f2c0a7889a80330ae414a8f01026e1f040b58f3b17ba1e9c10e8c7303c2309a008cbfb0012004400c83fb1aa100665fc8c030b96039c63181f0802300245fe8bf90022006403284df10aa0fec49c867b0a9229445b7816110820bc438187110002007468385eb043601da00ecc030c1a28dc00d84a50081006e5fe8855027604243bb803705bd00665fe8a95107e210457f401180122ff442a8bf9002200c45528d97108207c2008cbf900122ff45fd8b3910aa0fec49c854916de058442087030d8238bc4938cb31806325419d851b0039003652f8a990022300c179833917f623c4309803c80132fec004800d0daa1b2c3688005005a00e45fc80650032019426e83f3167234f46fe8b25180623c430c898719be1a8c19c8b551cba32540e7870518f22684192809900a21dac0928be4803300641ac86a908e2292417480d9049a2b3a00cc005001a1b540168039001200d459c8bff1d221774340801909ba146c35183391d4e31e200ccb251e5a35fc4168e51067a38641a989c7195a) (ReplayFast.packedGroup 5 0x265fd80650016000434080051532001c1b684b51ab220c47ad8e0d07220ccc25682c280072fec004800700050026000800b0fee0012001cbfd025212d4032836117fa0ba411b86a9022e102c48c8c430dae17fc0aa800c80032ffc001800f00122fe45fd8b6f10aa002c00385f30a920c8c33e85df002a2104381860d128a00047ea8bf8800300440328001000e33c420b84af0eb2137c15f8845131900565fc8bff0012239c4bf400980062ffc0048bfd17f617d4420883f000e005464f800100962bfc5fc4015800e2fec1b084af030617d441f88410e22337c5fc88e711c20d9c5288f8f15fe28fc274806506da00d45678f011b7500260058bff137a19f41fd8008801f2ffc001800b000e2fe454c800f17822dbc2818011002a21043818287128a2b2456280311ebe0d1c2bb8a6109bd00565fc8bff001e239c4bf400f97fa2ffc00a8bfb05d2000c0058065107e003c00e40159f22002a007cbff0006002c5fc8a99001d0046178867a801b0f4c01f8d9080132fe447380090019000e5ff800317f5003e59c80471fb62bfa006c43b000d002e0068007180600441f98bfb0a360db400585190cbe003a005c6a30d02002c33740118942300c5fd851b001a1964329800711aa003e1b68539057d003600684c5180500360038c0317f60db400686510a72228a006c5cd0017005c2564009800e2fe452f8b16800f001c11b8008800f2fe4004800700162ffc684800d17fa239c11c87a105e23f545fd806509be274c11c8635127205842a4870302be0004601861307fe17ac3ac8b271e021f9a006c00717fe000c5fd400b97f62fe45ff80070006239c004823902c224e43d0884105e20034388806500162ff411f8163006a0d62005cbf90016001c5fd8003001208e449c8841001a137c03281610e22239c3d082f10a9229445b787030002003c49c800316de1c0c5c88a5102c221043888a3f14ca29bc00688e70f420bc41ea86c100320aea007c67d001e300c3068af9146e0c9400882910035004603a80d90eb22f7405d80bd1816357a007cbfb00ca0bc41ff8dc114e9002e5fc80070012002c5ff88e704721e840078bff0fc6318c006400f86ea0fec26f82f11272072c420802717f622742d08a890c1601d42488c57017a01840788681010900360b08afe80172ffc0018bfa800f00245fc8005047608f4003800b001a2ffc4978b39041600844d086631b92260c5fd8a511d621cb4592883119be2f3c6398cd080172fec1524007802a17747bd8009001e2fe45ff802b046e2ff407a80911e2e3d9c6bf882d1ca20cf411c833f138e3edc244898500163a442a088110b82)) (q (ReplayFast.packedGroup 2 0x1b541f78005000612cc57a808b06f620da002c00300262fea001c0010daa0004003850906c625645fd4001800e0d840068009000e08ec11e8bfb000206f41b24001800e00045fc80030dd6002c0028a9917f6019411c801f0046226c0c08b7712360bc441880c0801b00245fd800706da14e41b28bdd02e9) (ReplayFast.packedGroup 0 0x600043a78bfb000a22ec2568a088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800240000004000040000000008002008a080000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800240000004000040000000008002008a080000420200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800240000004000040000000008002008a080000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 79, 85, 87, 91, 101, 115, 154, 174, 202, 205, 219, 235, 250] 0x40008000800240000004000040000000008002008a080000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)

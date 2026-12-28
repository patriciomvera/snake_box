import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac4682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd45a1246)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb4d62234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a2544681d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc5582f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf4de2258)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2844f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe65c5388)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107145) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb8d6a236)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf0dda256)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43b859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe3dc024e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xff5f725e)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11e80c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf8dea25a)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4346)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xeedd63aa)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758723e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12f82e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c45782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12d8aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f879) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c668cb)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc8250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xced96242)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd9dac248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbbd702de)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5602c)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12c828)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec578ab)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f89b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x128820)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1005f925e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a859)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeb5cf252)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd259d338)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04262)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1622b45282d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb5d64234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xee5d5254)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfcdf225c)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x102175) (leaf 0x10d613266))) (.fork (.fork (leaf 0x104147) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2c4578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x73066)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf5de4258)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be35c678c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe75c7250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xcdd94242)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb9d6c236)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf1ddc256)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc568ab)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe45c124e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12e82c)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb1d5c2b6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xea5cd252)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10416f) (leaf 0x1318b2)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x124818)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c69897)) (.fork (leaf 0x106a0b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfedf625e)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf7de825a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x20220438841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129822)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122814)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5588f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf3de0258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4d81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcbd9031e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x130830)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11a804)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12a8a4)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x123816)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f4568ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x106605262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1622b45288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5563234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635469853)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x101147) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc5388f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba354668c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4b81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe6dc6250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1131ed)) (.fork (leaf 0x16a2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb956b236)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf15db256)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xff5f73ec)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11e88c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf95eb25a)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb155b2b4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f1fb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe9dcc252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd65a5348)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12b826)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfe5f525e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb2362)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x126645488))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc05792f0)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043f841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcf597242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12581a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5a034)) (.fork (leaf 0x1c22844e891) (leaf 0x149862))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12c8a8)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2844f89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1288a0)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744a81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12a824)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd2d9e33a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x105e04406)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b44682d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb6565234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023e478881)) (.fork (leaf 0x1822844f89d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d53a8)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf23e2)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c69893)) (.fork (leaf 0x108175) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e638c59873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x79072)) (.fork (leaf 0x16629c51883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12d82a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1de39c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c738c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xce595242)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xba56d236)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf25dd256)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c1380)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c64869)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e8ac)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1141fb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xeadce252)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd1d9c336)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b45582d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105603262)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2f45682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x124898)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x148860))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf05d9256)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe35bf37c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfedf63ea)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b3364)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc157b2f4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xf85e925a)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x10d1fb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x122894)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x103e00260)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf45e1258)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xe65c5250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x121812)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb4561234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xecdd2254)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x123896)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b45582d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x106e06262)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91a213c7fb0fea092a212c17d025606e2211c49f0ff61f6a210c32f081d100621d840484ff217c200427d84fa09fc1224403845220ec200c86304950ffe2e1889d0b590ff63238a510c810fee4a4893f08150fe621f840484f7205c40d824684f309ec13c824487ef26740cc89ed032908a64d08837045220ea135c26f04d609121face411ca10ca61948c9887e70ca464b43ed865232521f3c32919250f661948c90859f0b3c5d243d1859e2e8a1e6c2cf17410f1e1678b9e87830b3c5ce42f185e22e5a1dec2f117290eee1788b92876f0bc45c843b585e22e3a17bc2f716f10ece17b8b7687630bdc5ba43a585ee2dca1d1c2f716e10e5e0058b6887170c5458b4389862a2c521bec31516250de618a8b1086e703e457a4305860a2b921b3c30515c50c261848ad6863f0c2456a42ef958e0c7c1778ab886c30c7c55a435f932e1e4a1adc9930ef10d6649f84ef0d4d0d464d289550f1e22f21a7c647147219121a6c27504890d2e2de86448693192c2da8618868f16442c989b2866332c43c88cb2865332340008c8e864f2dec2db8b7c864b1b1436386c90d96092c408881313650c365768aef05f713c44cd407b8a1201ec4ce42f796da095c5b742f197162e3407bc5c90b96267407b89a485db2dec4f38b7c85c72e9c5d4811b823617a44cc42cf9732097c5cd40fb96b62d644f08b30817b02f45a2400b80162d545a282a900160bd418a8b5501f62c1c58b8b2900160c5407c8b5501f62d5c59e8b3f16622c9458a832516090aa658d89df163903ee5a28afd13a22bfa005c32701f60c5458c82f516160c3457d830515d60b8c16782ed05e20bdc154800b1c9e393453d400b80162a22154c2a9152d0bde17b8aa085e30bc455742ed85da2afa167c2cf159d0b8e17d8adc81f70c5417a80f9060a0c245968b2f163a2c5c5838b0915fe2bdc5728ad706520bbc1718ab715722acc55380fb15490ca6563856715850c9e18a82f501f22d045a18b3106462ca458b8b09064b2bd457689cb15dd0c8e5988b1b13b22c7218fc31f1546093c552431f85c62a9a18acb0d04b62c3a17ac0f9061a2be207cc315063e0bd417782e315922b2c5618ab715722acc55380f915490c7e1848ad8862b0c14573430d861a0c2417d8ada861b0c14574430995a2000c569430595be094457042fb859e0bd456642cf85da0b3c55e42ed85e20bb455642f185ee0bc454f42f785ee0bec7268e4b14f10bee0058a8685ef0aa454a42f5859e0bbc55d42cf85da0b3c55542ed85e20bb454e42f185e20bd47258e4914ed0bd60058a8485e30aa454942ef859e0b8c55442cf85da0b3c54d42ed85da0bbc7248e4714e90bbe0058a8285db0aa454842e3859e2a6417182ed1c8a390c53842ed801629fa171c2a915190b3e16782e31c8e391453942e380162a02167ca8f05532654545400b932229f2004c009145a002a153c0091456002a141c0091452002a132c009144e002a130c009143a002a003c0091402002a002c0051386001a12fc0051382001a12dc005137e001a001c005137a001a000c0011376000a12bc0011372000a128c001136e000a127c001136a000a125c997132626ba124c995132226b2123c993132e26aa122c991132a26a2120c00b1316002211fc981001508f64bf800a847725ec005423992f2002a11bc965001508ce47e800a846323ec005422f8f52001a116c7a7000d08ae3d2800684531e8400342278f3e001a112c79d000d088e3cd800684431e6400342198f2e001a10bc76b0005084e3b4800284231d9c001420f8eca000a106c761000508263ad800a8407177c00342018bba001a0ffc5db000d07f62ec800683f7175c00341f78baa001a0fac5d3000d07ce2e8800683e3173c00341d18b9a001a0d8c5ab000506b62d280028347168c001419d8b42000a0c8c59f000506362ce80028313147400341878a36001a0c2c519000d060e28b800683031454003416f8a26001a0b6c511000d05ae287800682bf1434003415d8a16001a0adc4d90005053e26b8002828f1354001414389a6000a098c4cf000d04be26680068253132c003411f8992001a084c4c7000d041e2628006820b130c00341038982001a080c4bf000d03fe246800281fb122c00140fb8912000a07cc487000503a600384850009036e00384830009035e003848100090356003847f0009034e003847d00090346003847b0009033e00184790001033600184770001032e00184750001031e00184730001031600184710001030e001846f00010306004846d001502fe0048469001502de2328008816b117400440b388a60022056c4510011027e227800881330fec004408387f20022040c329001101fe119800480fb08c4002406d845e001202cc22b0009015e0fe800080ab07dc004405383ea0022028c1f10011013e0838004809b0414002404b82060012024c1010009011e07f8004808b03f4002403d81ae000201cc0d5000100d60698000806703440004031819a0002017c0cb000100b60408004805701fc002402980fa0012013c0570001009602a8000804701440024021809e001200fc02b000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x92c389c00504911c4663981e318e11c3e61f8c41186230cc61289ff18391c3668187fd1a091c2e43889b28daf01ec03b86b78d6e26721f2c8f107ca2692317c0f50725155e2268393140e0e4229ac4270dae092a266c93d127226ca200c26305e50fbe1798a08872f218442e89b2871f10044d34389933a141c22e41e383c61d544ce4373839206ea191c17f02fa091218ac5070ae90bde2e3863c85eb0e3c4d242f187de18ba176c24f091d015e39f86c50d7900f601e805704890b3e4ce85bf0d8e1aea07cc4cd133902f616a82d11361002e176870b059e0bc41828b8905ee0e241b9800b01f20bd418a8b6916b22dac58d8323017a2c745ad853515dd02f657a8b09017a2c745ad855715fd02f658b8b05162a2cac59e80bd16a10dce1b98b25072e03ec59c4389872e03ec1c48b3d16a6002c5b5470b85c62eca176cbc7178a1c2c5da82ed176d1c2e1828b85077a0f441d9c2e317610c161d9870b06fa2d4c1828389167d1c2e5b3837d169a2d145b28b5b13c62d621bec30516762ce4191830985de2c82182c2ef06e62c9a177c37d0e161c341828309097a0bba386c30d15e51c2e36f8b02897b2b0425e8ac28e1331fc0038c808e0732fc0028cc08dfb1ec466746f79b06225c6c244d7934637941e58de68833268c26b8e110832383a26bc4d7134d1bbe71882a71c650e2e71c80091c750e261b98b2b07161b7c17a8b0686e70e24377830d06e51bbe36f8b04866332cc19889a5043e32c20c7c18f13391ba64ce85c70e861afa36fcafd00f62bfa36dccfd1a22344c6818d0519ee2844677446b933a171c3a1846a8daf1dd43ef46d5910221f44d946c18d921b1c21346b5900e26ca359c7e70fe212c4344824b100226ca358c22d04951ab63f887eb044a1a6e258824a8d131ffc34446998d46266a344c805049512562918495091d1a0e31285218a42148c1234669933a13ec2bb81850d79199e4cd893f0d3d198e11182190cc519964cd81f303a21a7a098c64103e204c41254663934218e4535883c8cbb05b40c385768c7320d44d046358d36266a0f8c63d03e21902319c7510b8218f2318cd531aaa0b6443c89a0869b269c4958a6b126509c6138834c833306644ce44198832268a204c409134d18be10e838c8c2b18544cc41f783a207dc31f46258af21804311c585049518860b8812b03be06e230fc0f3031d0e761ce839f0491023e045808f048918761e183cf1361180e4078815049518062bc815f0ae917e641b89a08bdf105c19a840e8bd321d443d824a8bc3107c105836a8bbf038c23945dd93460e7c071836c8bb70ee450745d993460e7c071836e8baf079408681bc8bab0e544f5838e8ba713942a545d18cd2199c4d945cf808e09222e6c9a5133a165c2e38957086a22f22e5ce170896386226bce0f1c22135c4a089a08b93109c125876f0fb916e670b84471c3116be2e389a48b5721ac434824a8b2b1654244815d02be15222d4c4270fb1169e5f18bf88a37161c2c4851a8b4b15842b485508b4713ec35e45a1934a17142c8459f933613bc4d0419d833a26722cec83f1341145e3c788ef08e1084e1978516841b083410987d68b2f26743a885010d16131a251c94d094516560c281810a91164e2c386650eb916464d28957086a15be4608a67118914261ed89b0899726744cc84cb0a121afa2b5c15d02de15ea132cdf904ca37ea2b3c9fb0375158e0ee848c85b3354c16c8d548abf37246e588d711b2092a2aec24b0eea20fa2a3c32f134511fe23f899c8a8b24bc530893488ff26942e3847e8a7f349c69d453d9b1e09846c8452d9c3614b229dc341080914de360899c8a2b0cd420344f389e6132c28a44d389a63892296c4d31c450a8e15189a08a3b178c2e1845a8a3725444a589b28a331d443a48759091a267228bc4170819145646189a488ef085c23b45138e4a14942a645118416268a287c96b12a21d344c1450b934a142c45e88d312a226ca286c9990c2a07dc30944f389e62662285c9a5117e29bc461450983fe07ec30844cb8996266227ec897097612fa263c4c7133913de29084da89e708040fe8610898b257c26244499c2e112470c42a38542281415144f18496109c3d6876f0fb513863268651136513666e483a11b95135e707841f1c2113563f88a390fdd134e70f82831c41133e2e388bc899b1d4426344cb83a207c430844c98f761f1c3f544c792ae13162e386b68917209c24544c38b8a2692260c7f911b61f6225fc575148e15da251c953136506760ce818d0d8112360ba81b8891720941234489933a1b0452f86b8890f1cc44cd4485830a07ec12544838c7a295431f44818fee1fe44d9447f933a26944ab88ef0d6e1a2c3448435048e1e2c45e447d8a96291c2a4447b8f22269223cc9990c26295430844778346091a23ac7ad0f121f9a239c36d140a0dba238c7e914d21f9a201c403134111be4d2843506a111b61c88a07072511ae4ce868712ae1ada22bc28308ad11a612584270f021fba033c06709e62682232c3e307ca18f2230c93f1341117e4cc849f0c9e186a22ec99d12b21ada22dc2570cfe16cc2d644598b8618f222ac2d705a60922229c2d508660b1a228c99b0fee1fe434e86a5127a24e44d986d70daa109a227c72b0e6626ca226c7eb14ce1fba21ec93f12860a7221ac89b113a) (ReplayFast.packedGroup 6 0x1a0428184f68b43032c06285a0854f1ccc153888111ba251c4be46df91f2238a26bc9750f2910664b8877a85df0bbc40e431f85de2d2418f86df16c10e8e17783a309ae2d2a132c2650831203e407841890270994409488b901e204a43ccdc71bad21de6e28dd690e7371c6ea486f9b8a3752436cda51b6d21ae6d28db490d335cc1f948659aa2359242fcd4f1ac921466a88d62909b353c6b148479a4e34f2422ccff1a2920fe6808d14907b33fc68b483b9a02345a41cc3cd19d51f5e3eb8cea86533164194483798b60ca23e9cc5b0fa520d66178c42905b30b4621482b985e3112414cc01182d20966018c1886c30d845f8482386c22fba005cbef00162f6240ecb4907450bbe40e82ef1645207658f8b36871738a41c548179c4e0e2a1e8ce291c590ef67138e2c811302245eb43b381122f521b0c08900162f6a182c361177d022640b83b307a20ef40448305170d205e1b08bc2902b0d845e0438b9c560e2a269ce1d09a5106670684189027382c20c474f9c121d3a408ce070e9d09966f18264901f378413246b59bbe1ad237bcddd0d6912f66ed84bc87e736041f943ed9afe0fb229ecd7d0a7a1bdc6c4453d8a7a3652403cd41100b34b4400cd1d0fff341c3f1ccf10fc30cc466e43cd995a0f323ebccaf07990f1e65583c68fab32a41e343bb994e0eea381cca507751bf665083b686630f6437e8703193e0cc465a47038e06330a37ec6fd19a10ca663683288fa731bc19443a598d60e921bccc6906f11c4663383788e13318c1b343d98fa20f643848c610e2231d2384c70919051f4662587cd986a1f2660f87c198121efe5fb86ef97c20f065e583b585c62ee21d1cb5f063d0b8e36f82e307820ed45bf8b5d07450b8e1718baa8dbf2d1c26bcb1f16650c36559830c87eb2ac4186438b87ea0e2c3778e3687170e2c71f43f587ea135c3778e3489af0e2c71e426584ca37dc26b8dec84cb099470046b58d6a37d426b8dea8d6b09946ff44bd897a37cc26b8de8897b09946fe43f387e61bdc6c643f38a7a36621f6c3ed0dee362a1f6c53d1b2d0f9e1f386f71b0d0f9e29e8d92879b0f341f3833119790f9e3818cca879b1bf466c43c7878e0f341988cba879b1c0c66443c78dfa335a1ddc3bb078e0cc465c43c78e06331a1ddc6fd19a90ede1db83bb066232da1ddc70319890ede37e8cd286530ca41db871118f90ede3848c8a874b0fcc1d2871118f50e963848c8886f30fb41bc871118f10de63848c8686cf0f9c1b3871118ed0d9e3848c8486c30d841e6808917060eea1b0c2e3175d0c7e18f83c7076e0e945c0431f85c62eb2186c3790dbe0c341b3831f06c212f219dc33b13451ace6f783e51be11a2636286c90d961b1c3598783049612c43f586890d691ac6213824b0fba08643f646ad913e228435687e7020e1ac206cc257024603bc06c470b9aa63554318870a8f7b04641b947bb912e0bca199c2570666037c06c440d934e099c20b840c8f7302740b881df0256070a24ac24f09291eae128807700b5177e4d1839f0bbd1ea6128806104d2016a3d3c257024203c406c45d38a52174a287c25109ed0026004850e86930d244cc43ff84ae0ffa3d2cb5b0b162d623d1c2c9140e0b2a352c2cd139e0b1a351c54d147a154a1b6c1bb13e606fa03ec99b0d4a28fc35140599346016403e836c8eaf1d5c00488f5112a260a239c4731345147644e851c8817102c4d34405880a269a3d0c40d134d0e361c689a48d7f1afc4ce46bb8d762672350c6a113351a7e34f899a8f3f1a944cd46bd8d7a267235cc6b913391d76003875c8c37186c4cc429d853a26823b6c0010ed91e7645f89a48f37231c4d24799918226923cbc0050f551e4e45e89a48f1b23144d24463854e118a28fc25b0a3d1e1e41e89a08ef320e44d0477190762682268c00309a10da61b489a28657095c06c429b8536268214fc29f13410a8615089a0854b0a944d0426184c20caa3b5c25100b508d6002823486e30dc44d1476986da268a1b5c36b13450dbe1b789a2872b0e544d24393872626921c8c391134904ee09d8998826b04d44cc4137826e266209cc139133116b612b85ac8327064c4ce4195832a26720fcc00703f1065e0cb899c8c2f185c4cc46118c22266230cc6191331184e30989988ecf0a9c4be4765925e269a3b1c933134d1d3600489828d3b24ac4d344db8d3a266a253c935134d119e49889a6880f24b44d343b1880e269a1bec25109b50c26004846685532674363848880830104253899881130ec40448b6316b2162c5ad40898e9a0df45a282a906fa2d143a6808906122cdc58f83790dbe0c341b3831f097a0d8455889c715650aa65988b3505520c22044cb1b01122c723b0c1df038516ae6a985ab1aa91d7e4cd84ef127e16dc34e413382662662178c9a712ae1a1c1a6409b934a11144d280f505e1025e04d809704891d6e38f84ef0a9d144e25085128eb32f743298bde8eab0ce4122448f849e1ebc25c848e8697192c1a5475390de21dc4d944bd897a2b121bec37d1699106620c8e148e9f1064709474d86fa2d3a186c30d15e11b7e36f8b0083d7267403c81eb031d1d1e4cd84ed0e7f266c36486a084bb340c12e8d048e7330c43668c328e6b0f241f2832d07711ca64cd86c70b6a1a92390cd5310ca355238dc749095e191a38bc66102d2))) (q (ReplayFast.packedGroup 6 0x1fc22f4cd530bd235520c4c16d02ba1dc20c0c18903021dc248dc447123612ec3f349bf90ca223443489be93e31af40f986b690cf266c2da872b0d31216e2dd82a887131dcc3b64057933a2774049895900ae27c44cd405785e6225c15f82bb04a60954191838913d2141c4cd80f70d7a1b2412589b90f020f9442d838d10ce23ac47288a70eca24e44ce893d00ae26ca4f8c303134224fc50689f0946b07640f489aa945b2694217839b05e926fe4358d6f140a26fc6d84a2b82e205cc1224a2983b206f2211c3e508460ee22f0ca1713320f244d1409f934a155c04f838c887b1fac53287ec8847000c49f89a113460c0c1e583c91332108c288843d004a019445180310bc20e7447789a4944f224c3fd84b10fd5287625887ea943318dc1c44a17893e237c4c64a15839204340de4a0d93d22672505c99b0d8e273a504cbdd0cb22f7a502c9a51b7613644378dc11ba226b2500cc9b0a2232724fdcd77062235e24f9cc9b0eee32724d5c39b135527c618183110ab927be61886dd186527ae0e681c7136127a64ac8507071207cc35e49dd934e27744f489a702fe05f445149e9880a093421f899d0872269421b842b0a12090a082c1050c89142606880d30126109c4f382f305fa0c2c18887bd1332127c3ec88df13d20db409281c70a120ee24f4c4b30b8e23bc327863e93cf225c258844c936b219444688691ade21ac1f689b493bf01ec16149c78d8a271a4eec24d0486266c4d389df080a10fc4ce8439134a25841d88093083e24ac4f380930f7a2664495899d06060c444d089dd0b8e1afc36489e293cf0bcc44b88cd11de234a4f1c24b0a6a1dd44f0ca330fb9277e4d3817d02fe228a497c99d13b21b0449749dd933a1b0421389d193a21af24ecc89709761faa4ebc775044616724e8c9a109da05b43b8492b933a1b1c49549cf9336073c0e486990b6a26624e6c5ad048d1cce39986989397092c13f878110b5271e36589b29387352c6af405d80ba1daa4e0cd5f1add04c65be80e516f5041e06a80d1020e04c24dfc3ed1b4526f60f289bb824a06e2246c1df091926e6213824b0f021fc24dbca4d0c2926d64378da3135a36c44d7cdc11ba126b644586f709a620441de852d102d26ae1cc89b08baf07242eb49a98d92092a4cfc0f70719265e364851e87bb0f744d2499583ce26c24c9c2f3141926462f185e7048d263e6078c24931b1f6453187da9317139c1be45178976145a4c4c6c90d79261e2da84da87bb0e641ee8392930b1b2427f86bc9307224c28384bb0ae92606271837c92ff024c18182f292fb06e44f781be8927124c176497b933a16ec4bcc6c70d7d25d610181f50d7d15764d0840304fe13b42ae4971893a16142a8496784fe092c3ba878692cb04644b1c3c90bb5254644184a112a125762c2848492a313bc398854a929f268c1df84111361252e0e381d5037d25264ce85c70a0e257c35b490f8e4a243a0f5c99d088a03d40f5441f9292107c4d0494389b6060434c49418b0613a42a7409b889a026a466c8cd13390246202843f133902360468091048924d60c989e9032924ce12388fb05d924c60bd8179114524be4ce86bf0d7a16ec27d8426925b26744ab88cd0d82109c495c5bf0d7d12261c682c301ee01ec244492780f601d42ba491b843e215c16149118e3a243e2f28714918b105c462413b933204d44f2813a921b268410382d30549241e1f283e10fcd2416095812d04e1160627d85830b01240e47782f691fb125c17648fb8be617c41234115822a091247cc07b00f215d2328c8e90ca219022b7c56f134923c63f387eb044204c2473c18703121d721f8c49905d9026e4d280f5088a026c3f787eb043e0fc41c648e387ca0fac469c24b084e1e0c3f848d1934213b435081890ee1233627d86c9119714dc52986bc918f024c4554199865a268a0cbc99d032e274c0cc48c5883e101a3aac3370ea9230e4d289571339084e10989a69183038c09c48bf934e10fc20288bd82f605e412248b581de0caa0aac15102aa0922456c417081d22ae0ee81c9021a070a2eac5d51349107e20f89a2914b14bc1be4311862222144d048a384a60954122489f8ce6266a44cc217041e1e4a446cd5f1ac20b646a38d291a6520764d2839b085e0e52403c9a5088a03cc1c643798f7e20b461e87cd065231441bc86fd107230a41dd8ce50fa2211461f87091a1e1f8429f8c551a4634d41d287d519ce33ec6888d251a6e21446a688691abe21ac6b7886f07da222c6d184d31b620f446e0838b1ba214b437b8810900b36ac6de43e79b3e35ec1f348019aae35a23ffcd2f1a911f8e6978d428fc3342468f47d199be33ca384ccdf19f10eee38483ba8dfb1c2437e47cd986e31323e4cc3718a51f061e08c208f7f302c61047959816309a1dac3b517f1022e0458bd28ef72eec5e9472f81162f321eccbbb17990ede1b388071ab10d9e19888051a890cc619888011a610cc619887ff1a410cc619887e31a150cc619887e119e90cc61988367076e0f646514331866233821b3c71706ce1f4463247178dde1f3462746ef8b261f2461c459387821f0461143c187821efc60643c1876a1bbc5fd43b585c60f045f242e381160ed45e7408b87460b8c5de40078e5e001c2c9405b84a2022c030817300b5140e32c81610e2d13de41384e304a2) (q (ReplayFast.packedGroup 6 0x254c251872b0c9a18fc2dd86ce83f3306c4ce825304aa266c39c8c0517ea0c9c5368093163626844bf831d168a03ec40a808906c220a4416831b0626225c1218a0106060b64695870d13f60c8c7018cdb19de1acc6ec8d9b1ace31241dc83c9078a0efc5da877b17da2ffc6098c29187e31543e98839108a14fc426886910d607e40e781c713d626ac05e842f0546115c01280670d9a228c39480330726255c46686bf1166234a0fcca0105b21c34677899d0b7231741d287d519ce33ec6888d251a6e352c6af8d6f07da368c6d88a0509760f3a059c6cd03f1014e0498999039204640de899b127e107c4d089a307921cd41dc85d912fe0f5c4cc83c90232072444b831306360b94486806508c6299c124803b097604ec483805302d21ac204fc09f0166127c3fd84b10c9e161426843c3824a046c25989028777266c1f283e30966193c31f86410b82179c2fe85fb048e139c26d40b3849a015c69f825304aa266c04f8327133a1ce412189fb180a0c8c701870d19b633bc4ee85b918361acc6ec8a6d01262c6c6cd8bf51ace346c624848905e6225c18e8b4501f620540448361105220b41e18bb50ef62fb45ff8c13185230fc62a87d30a820694092811b18ba2f241d2875909760f643eb8be70b4e2a2c1e7884517fa1efc6dd8c0f0f9a309461d8c510e220f1c1dd8ce719c61b6c67b8d251a1a211c69185e1084e092c26a82251b9636a405946ad934a2a444ce8957112e23341e788d30d5a12dc453831f0b21178632585bb0c8d17564ec84d511de1e1440e4541849a027c244809305e60c7444b854114ae26722a0c543063a225c1dc88df0a82090c1268427049612843ed821909a9150e1f289d909762a2c21343c3933a046452b83c307720f244d1454189762a2a244c09f1336090c4ce83030622268453b80ad0b6a1b1c39886988553192c2dd834e815b109c4f1409f812602b404f8999023209341798999055226744cd86c7091212ec1f281f70d3e150c34c448987720f244d142a987860ee41e489a280930e341ca80330092228c22a82a8879f24b422643c3863a12ec44b899d07ca276421384fb097d04c669180b39a72352c4da409f812602b4179831b0626225c4cc81c9023206f412681d7143204c43fd89e7096226943f783e3043e0ee41e783c3136210bc04f85d5006602cc15488a28263024c05682f3112e266408c899b13ba04c44cc811907c60ee41e489a2826326944668a9111c604c41dc42a9804e0b1a098c3c9134502b64cc81c902322674129825513361ce41218323049a33bc60d8dd913ba359c6248303134202b415487fb096617841dc83e5087a1fac3f68d3f0912346c694870d134227cc66d8c5d180a2fd45e48867001620a441683291072211429f8bb7133227ec70186b31b36268c098830507662f445f58be717fe2ff46098c0f1852309461f8c3b18aa31441d287110faa1c0c6738ce30db633dc6928d0d1a4636a44df88b7115e1d92244c9a512ae171c233863f047e047c32f898d047223844b686df12ed0aa64cc82a906220b941818119133609344ce89dd00ae289c1dc854109122a4c4d0899b0912274427684470bf21dc44d1877710f6039416683770ed11ac631f88bb136102b64cc82a90606268412182e506160bf40e48093023206f44cd824d03ce075c50c86b10ff612c42f083b907ca0f8c1ed81410fda26944d881390f2200c44518027058602b416546b186220c0c4cc8a2707720f941f18141134a04d44668041141a28dc3584a278792268a50cc24d13ba015c50c8a26855304644cd824d13ba034c02b8a91134a25ec154873513452a46548899c8b7338642dc8a9392ae2692548c95712552a3e07b834e93c327843ef444987ca1faa177c6b31bb226942248a8d05dd285e3fd8a16951b10ec20743499332192c2da83491466186a308c4bb1336073c4cc85b5139e07cc31f88f707720f2c2508610951729f42bb8a4c8317062c02d4a89877e26c24ddc1dd137515de0b581850aed28b64d2844514592a1e49f86a0950b192c1254a838c9a1902540cdc310f226b453fcdd11ba613646dc8dbe945b087c5164a7d82de05742bb4a7b9b7e3732368cc310da230ca53cc9ab0836115a53bc99b0d9213b45264a75883a118a539cd331a8e356a526c99b0d3e293435045a3933a109c36085a2863f140435b42ef9c06281207dc2ef01f60c7a538c39d07251d76258809a8d9f109c240858d0d9e1d72536c3f500820c32534cce319ed26fe4d285b91a72352c4df4a67933204345244a5793361b1c2da87310d31294e2da873106b101964d0806505ae0a8a525cbdd02b22f7a170cd5305c23552524c9990492055401d813a947b12cc12546458b7a1e341008644947336b46df4a2d93560bd24e8c99b13420604276866692370ef440b410585ee171c082486797ba19845ef485b980e303a399c85b133912260c089d08553277418189a105ca0aa4433899d13361b1c1548957134a111c1f1812509120ee410f8a37111e1fb43fc87331345219e4ce899b0d8e28dc0fb86991476199a154c99d12ae26944cd85bb055201ec48d82e48e670f2439989988313062429b4541860e0c4418189a1084e092c3ba82290a821f72399c8670b6a1ccc25146d398621b4c61948bb81ee22ec10f8a2c941b2684213824b13ae) (ReplayFast.packedGroup 6 0xb644bf8a0117ce2ffc2d3889717fa304c6088c2b0e1e20ac62a8837074a20e43ea884519ce14fc67d8d111a4a34dc428886910d6027c477844d0506109c2bb8a7d0f3e16dc24180f706560d1c451409f92fe0c4c16c89fb1b36359c4d282ef088a26ac6d88da307da35bc6af8d4b1a7e0aec16082f500b603cc4514063812600e405989bb0f7a266404f812b02360ebc45187ab00d60184031818b000612cc32783fd0c8e269407b89a3088a29c20c5c0930f7a26645268243137609340c58a4d112e0c7425d8577057a268405684270496298c26a82230ef1062e17983110452060425d82bd0495027e1218093007202cc4dd894b0f7a266412681b9037607840e6899b013e1fec0c5864f049a12ec3fd849f09a2285c1dc83e5134627643f587ed0c7e1904179855b0ac203dc0d685e705fa262c1578a2c831726844bf88970626279c4ec84d5134a0f944d184451356087c1ca409f849a077c25d899b039e090c4cc8093041609340ef84bb133211140c58445049a12ec4cd81cd039e0784121899901260d8c22281df0976266444b83131516027c156899903be12ec44b8a8b039a07841bc89990c9618444d14379884e092c26a8785072a26ac4d1436392fe0bcc17e8311015e268c46887ab135602b4451864b139e03cc0f9863f07ca23bc1c9418b934225fc44b8a8b013e0ab44cc81df0976225c545818b1332192c30889a28317109c12584d50f0a201c1c6818b1145082e4d288ef0416225c4bf82f30622234414180ad1341082e47784bb151623c44698a5504150d1e03b805a857b192c3328646855f1e2c12342ad889a23bc21382838c96082e2de863e813f225c1f2809f11e2109c52a89cf019307cc31f40b38072277468d80b30416032409588a3055a25fc4d0893f13350326121899d050603244d2420b8166090c4ce809300721ef44cc89dd1a360abc4d2895704160494095811b11460aa42e384c7055a1afc4bf82f302d6268418880ac841727744ce8d1b007202cc15789a512ae093404981bb039a071c4cd893f083e2a444d089a312fe0c0c44b831b0d5a23341e788d3096e1f941f283b9077e02f415182a500c2082c1b188a30eda095c195824701ee0c7a157c0c90256228c156897f134224fc4cd42ad81260b944cd893f083e26843d48061055e0a82064c24d04861c344fd8cdb133a16e460d80930f7a2ed44cc8cef0d6637645368b1b1b362fd46b38c490376073c0e681c718be266c60283270e7224fc20f8305134234ac4d18da901120b644bf8a0106c2225c18e831b10522d1441680fb06521dec41c8bed108a2ffc29f8c13185230fc62a83a50faa339c67d8d111a4a34dc428886910d603244d0830307c60ee41df80bd05460a9403083630f4e228a064cbc90eb212ec1ec8be70b4e0f3c5fe8c11184a30ec62887110e06338c67b8d0d1a4634cc6a68d5f1ade0fb46d18db1140a380c21c840e8167090c4ce803901920ab404987bd1332090c24f824d0ff6000c4ce83470ff6267404987bd1332225c189831b05ca279c04f84b10fde087c05982430ff6225c25887ef043e027c4f380030126285c1dc81250256046c4d188a30c9e191c07b8557071a0e7415e805c8167268405981250256046c451864f0f52191c15e899e8167024c3de899903760ee405989a2868f25fc17989a10622285c4c687dd0ee6268c1a381250256046c1d788a30966193c481864701ee01ac0d5434781261ef44cc83bb07710ab64d283c30505032604980390f7a26644ce80c9024a046c1548243055a0324092809300721ef44cc812b1146046c121899d063a12ec2f084bb112e26641a384bb1516220c056434793421ea403d84be855b25fc17989a1062229dc056428381261ef44cc849f049a1fec4f3897f1342263446e82f30622130450b81b9077212c405b844d0a120a0c0fcc895068e223c2e884d083570e74236406b80d601720d2c2250f250326121899d012600e43de8999049a27740dd8a0b1336032444b83130636069401c8093037626743de89991416093444b831d03560c6c18988971416073c1268747084e092c04f83b913460efc2ea89ea8357150c172831b06260ee405989a2834b26943568957119a1d9446983e50772268c1df89eb00af10ac02b40c99416073c049897f05e626841888747015902ce4d0899b038e07344d583bf13d602f4217841b0546115c03386cd1499027e1f289d880af104420740538b1e16344d94039807205c40b988a2807309344ee809f007226944cd893f134225fc44b84bb079d01260e48119037900e604f824d13ba00e4001824313361fec49f841f1342268c4bf830300ca225c486839d049212c43f583e50846155c1d5804506dd00e64ee809f00a626742dc8c1b0d66376453680931636366c5fa8d671a36312467780571a7e07e40d581a50072049408c811b025a31745e48bb50eb2002c129824307560ebc451832319b60094701899b180a27ec386893f0e720c9c41489a11a56268c6d483b3060a0b644bf83031402136453a8beb17a2225c18e831306360a8c5ff8be7168a0ab41558c1317fa12ec07d8c0f079e0f646128dbb072a01241c685a7135603dc1bc80c9069e23fc32980b30d7d07e6029899d133624fc49e841f127226844d18da912fe07e41f283e30976276449787f90fee)))) (q (q (ReplayFast.packedGroup 6 0x1892329c7ad0ca5279e4f4899c93af275c4d041ad8e3e06b24ecc31913b11cf618c89e68af3149439e85870af1024633d89a70cfa19b40484a638cf2139c452462f934a10ec3174495896a1252247c499091d229e1d488a68c9b19344d044f582e6028413a87aa863f0c7c4ce44df8cf213d426f88a486b70c841ad477b8fae1dea1fbc3f71339163e2c7899c94b7077c4ce4a5992aa129a52bc09d05e5295649f846694a30d0c1a28244947719ec2034a2f893a1f72516c5b309b5289e3a18687121d286e6b783ec943312ec31e4a158e8623c2051c0a3048928460d2824a8c87193c32143f783be0fda323c1290206191a506c1e303790f2e1b5837101ca0f2c3094a0782ea2a3219ec33d067e09124c4c99b1312136a502c0a10ed51f7e3ef872c94070b8c1da85a714962f22500cd5b13f71cac6b5853c926b24d44ce49f38a9e28bc2a849e38c9e2a124eecd4b138327041f649cf89b2157c4d249c99a061ff468249bf9a062844682480190020f9a4dac9a70762286c20549ad89761faa35dc6bd149e1aea20fc41f1335267e33885051301045e08981170489265e13d898a9313296c31a406d80da09224c3c99d18361ce46128c3a8ba3266425085d0930b26941f18391140e0e4a4bcc0a1114525de6e886f692cf16f4477863f14b2190a262c4c51339252e4ce85050d161172497c3c515111c3e620870f18363092369c267087e17ba368c1c113aa06e22f3c6d10da6092a247c5e7091d12562f384948c3f2674222861e8b6f30c433a8c3282cf26640e4813482c7058c0b389b081cb03942db8998925b01d43b548a787420e9c4d2824911ae229a488c7291b61240e50182a091ff26941f1838c872726941f1839281c3266c06f80e113321c7426d45cf82721b3c2e748e993420a944e4829e91c7081c12448e18e8a1ada3ccc9a50f3629443cc48df80f20b22464c71f1335230e38f88c189de152a45bc00305ba0922459c0e101be26644cd871d0cf622be49f84da914f000c125435191de0d42445c02f01b203c4461486d83c61afa391c99901ca04da2abc71d0e4604d2072c0e5134505de2ab81771339012604980488e831d04541486b97ba2f7c0b08169049121a603c82c28c47160c311457d8af229042be483981ee171c17a4829897615e2075c0eb065501fe03f8248904b1d244884515934e105c28a48238a6217b425b83f08537268414d8a13053920764cb824a902b21fc44389b28d670c842c6876c8ab723a43fc843c87eb268c3598a8082631acc2ad83f51a263494686813090271acc502480f8d6626b23f2c6b3101d1f7e2ad886887cf0fd42ad83e6897b1acc25e453d8ab614f23ebc32710291bf62bb86fc8e0715dc38146ef864e0c343778c528fab15dc3ea47d38aee20e21d9c32707650c16193830481170c34193808a81130c9c0444331861a15dc19383311a851f06193830d0f81164e193830d0b250d9e1868577064e0d9a397c30d064e1cba38bc327061a1c5a3c8c30d064e1bbc62643b5864e0c341da42e3864e0c3417143a3864e0c341d140fb864e0c3407d43c1864e0c341e08c268f0b0d84414477f86c220923bcc6b31115099635982648eef1acc40946b58d661ad237bc6b30ded1dbe1fa886c8e5b0fd443543ed8ab60fb21f9c55b1aea0fca395c3f51b411ca61fa8da28a2314a429582468883221c3b343218eee14444d041ef88820f7c19081ef06111b7e079832a8dbb0914138821b05851b3e099802102711ae64d082470c961dcc2fc46b1825604b4122404393320f54099803f008611f2356c70f180a303a312c0d5095e189233ac6e10dba092a23dc99903920464099421f843e11ea329c78b071119363bc8a630ee1192e40f8821048d18464d0826308aa0a8a2fec4bb11de1f9a200c303080117864ce89570b8e1afa2c5cb5b0b162d622eccb1b0a4e2c722ebc9a11a560b6453945d5824a07740e045d18e62184a0dfc1df010a06fa2dcc30d064e0b8c3ac85a684bb097467b8cdb19c5163e35c8a5b0d6d0c7e3a28685063d16363d687af048d155e33a899a846308c4119878c86c30c9c411858d179215ec2ab83608b1b0ecc1b0457b94962ed21facd9b06763672193c9a316f62df41fa832713350fd60728998861b0c3425283f48aef27cc50089a08ab735e44448d768aaf0c14044454392ce26822a0c08503ca285205bc9a5071a0bd405b89aa8a1f1d645db414f829e050c2ba4213934e10e4109450982a22302244c0850bad1186032890d0491115e3f681f1084d108e10a82d30d490f3e3b7877f0ed906960d2878c878f26144ce43c38b0a12744b883bb947615321d5c99d09f626221bcc5870b1226ca1b1c2fb09de0a8a1a3c58309f615ea177c319112e109c4f388d2857b1f743ef84a503f604ca157c5010a1d0ab639884a108f9082e3c788c883f70f2c4d141cf8b0e1cb42a941ad8e6e1cc40de810d1331062e26d81fb0d4102ce4cd8731130d027e258803880c7266c4ce866512f100e628384be8017346c04989dd007202cc031800b0256228c3d5806108c2266a005c24d04861c344fd8cdb012626ec5e487bd13321d64005894b176a33bc5368b1b1b362fd46b38c49037206ec0f081df039e07345a28c5f1336301425d8327127e107c4148305076603ec4d08d2b134636a45e88beb07b2) (q (ReplayFast.packedGroup 6 0x1dbc1f38577061a0c9c1db8d6882632a5c2e581308b732bf42ec85b89027172c409480f8b96203a3f0ca970fc11bbe2ec8afd0ddd211e54b88468a7f2a5c29f408b8bb2022a198ca970bb22bf43b783308f83176457e87c08b27176457e859286cf2a5c57e85d90ede0d9a397c5d90e5d1c5e2ec8afd0e2d1e462ec8afd0f210ed62ec8afd07690b8e2ec82e281f7176407d45a795fa169a1e0cafd0bb20f023c2cafd0f090d8657e836118023062269c5cb09a514b62e5852c966f2a5c6914b3595fa2ffa599cafd17f92cbe54b8d24965b220c252854a96571e0c4698a370fd92ca624e8554964f224c25b87e68857269c208842b0f412c96288899e96470dc41ba87a093fb269c3d089fd07612c8629286230aa9100e0c58402963f08a45814b1d845212124d4c6c713512c6e06f832a954f1a8403e841f154d2c6607284da962f28ac4634b15987a301c3df48ff888a23fa589c4bb0c0223c2254c4a909252c463df87c98f921c0a587c0f70c790f564cc80df07aa04ca4dfc9bf19dd172e2e58b0f134a385c4b08e188b97172c4ce4b0f9c2e111c70c477f95fa2ffc3bf4b0d98561c3a585c99b0fea1fec21384e916132c0c5824b0791f61d2438a48c5882e269c20f88c514de119a582c54f1462154a0d0c6cd03422672242c6950eb6152c08484849607136c24286a09603037c45a4aff93421dd431c4afd97e605dc5fa46ad933a307461486ac95f7269c20b826d07612be64d38273087e288228ac9a704da1452510c9a7144210123e6c44306111e663c18af684f312ec3cc411d9222370208ac11d022909a63e686fc80b701dc134805a811f091404782790f552bde25c87ec95eb1e0c3f649d38596274c166419f9862067c6194af383be02744be408583be04640e4808503851e664d28897063223bc3c18799045a1fa2578c09d13752bbe2ec8b450b160b8a1d1c5d907452ac66088c251561063e03c818e95db1cac67d46399342220c277863895d7021c1794ae9848a01dc1614a21944210221d1c58b07452b9e19a896495cb094412346e38e6e1b8c41547b38f661edc2a549498246049c13e48e3933a1d444a4403f808200fc3ee4869888a21a211ac8e308aa08d41244ae385ae01bc3d14235873a08d2570c0e513112b7e68886db1a0634144048ce3100616dc509c70318763142162c2c314260b1256ec5d713f5108e22a8423059201bc1244adb9b5a1d3c6df8dcd09792b66072813294e31cfc5384ad781be0da2016c29d005a0a9256ac9a109de2b42569c0f306651c0e3b787028dfb1dbc37e43a58ede0e9241bc76f106d0ca63b78328843b087426a4ad1934224fc2fc4acf84c60b0c163831b017919d630f8171133911261f08448832f2b3c33a86c7032d2b3e12586750d92065a023c2c9058e225c10f87f0808b011c022813887eb1f541fa8da91b592a264cd84ef15112b360ee81b8959702742938982959300ec0b48166958f26743a885c709f6163a015c2cd00560b0a3b1c439088e1d8a562c4a113312b0e22684b111a52b064d3893f10321d9255fc5250e3e1c5255ec7211a7d216e61f870f0e72216a55dc99b0d8201f2261c43f0872130c4ce486d837a159c4364ab9934e1a1c4b5895308cd2ade2138535093e263255ac4b50cf9190e259864293ab19d44cd45d58baa27544dd466b97ba19ac5ef4ab389761d240f848099a0620246824ab1987a30143df49838ea2260a557cdb906f636ea555c76f1b721e5461d8c510e06338c67b8d0d1a4634cc6a38d5b13f61f546e088790f7e1f3437e87d10fc21f8c4008daf1b7e2aaa556c7510b8e1b0a555cdd30dee0994269891b0a5a1d3c25e8aa99b9e36a440248a79b92372c46c88a6954f0da4072c0e51335150e06a80db0a852a964cd84e70d02136a551c4b30c9e1902026c04d06e12a8639b84da831f077c0c748ff934a03d447f4a9f8cfe1a0412346039a06180c6824a9d8b8a16b254dc079063a0b0a54cc59b093a15223b7cc5f0e6e3172044c76f011227e45e8408981122faa4fccbdd17be27e45e44a979a3609dc68c48a79b92229c6e5467d8a5623f2298c99b0cf624fc27780e50e3e136a0a3c1470362091a297c66d0cf619f44ce89a7087609b429d41578a5e14c4123415382ae054c4d84a9589ca0df2549c12503852a364cd893f0ce62932544c99b127e1cc433f8a2c8c1f183430784da867b0c8c19e832a950b2edc3bd899917ce2fa45258bc907b12a0e04981c90acd2a060f184bb0c81159e2b381bc94e3062c1254a6d92c210e43c94a67933a255c339892b13521afa4a7c4bb129d297e36486c705dd27fe0f181dd0d7927a6292871493b7356c6ae87211a7e1f8a4a7c75105ed00e64498038906b1154163482b8376276c0e0472d906a20ac6188c33185230744ff8c1a82df15340b7854a894f269c2038a5f094d1ca65a285d901f502d605a894e87970f2c4d1402193461da409c813300420e720fcc4b103f10fce1f987288e230fcc39647038e221c0a1d9c3b317d51dbe0448bec8e531ca43b747d58e5236ca29ec53d1aae35b21e6c7d50aee0f3467649978faa33a2395c7d519cd14f629e872a87db35c41f640a38142028a32dc2d9134217a432f865b0e151cde39b899a91a3032c4cb46458c8a2692445c8d1133500ce019888a8a1314244cc462581a6) (ReplayFast.packedGroup 6 0x1aca0bdc33f02f51aae2718a968baf05dc371446d88da269201ac7af104500ce01a8032828f1aac2eb40ff81fe051a470cd331a9a357c3ff892c8d0b180421344ab933a1a1428287430989124e2558492919f233c6e54791933a141c47046fd8f221bf24adc7430cda1c523a5c95b0e95270661d87c88e0735344e0467f8cfe2ac2312c0d50c491bbe3778702975f105c4da4b73983a0eda4d7c86f135d2cde2d3879494e734a453944b5896a18f24ebc52712f9271650d8b7290231bdc25e88108eff05d457943079a520c1a394c2cd05e610041cf8885173e000c4eb824a826f04e44e28136860f359c5db830501121dfc59a8c130e5a267439c8c1b185230fc41b8da9134631541d283cd108a14fc42687df1026244450d8d5f1a9634dc5978d1119f61cac4cb8cdb0e060c1c6288aeb130e1ca46078a85950a2cca531cd0f166d1a6e53184df058701ec023c4270fe2011c10f82950586193444b88750d361faa5d6c377073e1a940018a710eea21d442043ef84e60fba5d5c911102519fe56d8c3a86cf266c114867f03160d9a1afc21f06bd008e01182cc9753091451586de974f282443385e8974b188c290855097471ca41d1854116612e8667d8d11165e34dc6a5886502621f7c67b886f19c6203c3818dd118a237044c38911181e286c5998d5f17ce196c5ef491b9b5a1bdc6df82651b9a134c48d44fd80f613f24f2c75109f90dae4d1837113ca0daa5cfc4ed10f619325c6c41f082e17e20b3c0b902cd2c06422853f183630a44ce8739187e36a44d18db9134a34fc607898718ae0e943958cfb1a222cbc69b8d4b10ca1f7c5b08c511b92372c38188d90752338c2728cf71abe343450d8b8c86170f4c20a830b03a6118a085c10b16012e762808a6297371dd43fa87dc8ccb107c20b8b1e84072334495824a83fb266c49f86650f1a07f41018666948329041674b9992c2255c5ca4b978e1a2d825cac9a704e628825c9c86d0e6e1a82081c129020618fa54cca99138d2e461bc8b0495b71ce460e452d93f62b6c2964b59934a1e0c112879a844f1e0c3f8822b044e210245fcb31176e26645a2858b064d05ee0858b58807b269c1398af9117e05ec01e4b8f934e05d45104b8d87ce2cdc539ca7313f52e2e1d3837095d70c745754b898faa37020e2c1c503851a264e3888f0d112e1e3c585fc8a9f153c2a544898e520e8c2448b3086e7024c1b94b8599ee2dea040c08105e52e0e6a98d5505b70b6c16f89b09703098c05e87a296bf33bc3868b5e845b05345e44225845a08921cfc37706ea0e7c03f406d83ae26c2015cc550749008e015802300d92dfe5f38b328227044c5694ae984e22ba25bec50317bd2dee6868b3696f30f642d34b719a66351a5a1c883168524b650d8d5b16e1025e04b892c96ef169c608407180e224d25bacb450b160f025b9c3f316e327ec1f34b6f8e9228625b6c5a70f7d0fbe18e809d07dd0d1e27d83469237246c25e874f8e9e14b2587c883084e092c3ba82bc83272c3c0c94b6b8f7e09a25b4cd4716cf343459b8d3296cb12bc31f4645820a19125b1cbdd17be21ac12d857e96c334fc614885b18aa0e943958c25187620fc67d8c511a221c0c5978ce3108e2d7e67b8130962b304460d8987184a2c52508cc510e05276e2d38c11184901fe166802b00fd1f065988b450b161f021fac71f07e91c5e5db89991ab6276c17082dd0fc221ac3e887170df919163228a10935f26bc4074b5d874e0ea41244b43884e2d0a3cbc27f1372092c2138a650eea1e5a5adc74305511aae69a8d4713b61aac6ad44b782ae091c25b82ec95fb1a8434f873715f92d660bc8b008b7f26942df88d90f392d5e2da807c96ab037c03a82448aef107c2bb83b101be09f24a3c71d133525164a3894513650626364818896a71f443f04b5184e6002a2cec22304321672338c66f0ce2091a431c8630c9928ee4d3893f14751d3661881a1186501460dc805103751d2e3a5874c94b705dc3398a5b03712d3e4cd873101660d9e445824a861b0c341b38d3f0e4220025a6c1df013a06e20c7c18f13392d2e2e085ac96330dc43b4841f16312d2646b879c937b02744de43f984e60fe245bc685116d123604e848c89372664327849b0c2902a65e480a88a9f04242a74a958ce6266a40ec27f1039290e1918404916f141454a40a98e5e22da053c0a9014d2046132874f102128de170824905bb354c16e8d54916f169c2878326814f029c09944e59aa6355417088b70bd10abe27282ae92cf1cdc0e046598cb2259a112c2250fe115fe32c866104950d1e06d80d70c4615fc51b83468c4b188c31284af148615fa5a3c103025219025a1c98d093a14d25a0c93f133518d60fb8635019307fc0644b3f845206041254b2b91061ae24f9c9f30aa2129409946819656092a33fc67f0d021ae259ec1c503aa070259dc0df08f52ce66a982db1aa923560818548919f233c46a89b295fb039409c4ac3897618ca555c42715851fc63f68a370fe12aa60e281d7038123f625b88fc952f19c41574a2991ae092a501c1c514511aae16c8d288d531aac35487929023134c296891a8edf233c3b445d99b7236fc55445cb902214b2208c411082a26c22bbc41f06d10fd62778951165a04ca1f3c5cb07e90ede2e58a9715550c9e57e85d914050c3654b85d915fa))) (q (q (ReplayFast.packedGroup 6 0xf645438c0f09de220c624808906c2304c396824319b6134c573870d0f6233bc6ec8db91ace0f946d484bb0ea2089c563863f0b1e0b0c10080d31b96299c7028b60875f095c45142db927e15da161c24b178202ee08f85a4816309cc4cc89a3017601ac1f28ae71332268c19a83c9133602c442b80a68163268c19a899b012226944ce80b1173a1eb205dc273141e01ac4d28517134601ac4d2833513360f9404880bb083e24fc4fe87a1133a112c3d886e90d921b0416140bb9332268c19a83c91336024403589a507ca241c21f80bb15362ef446f892d0f621fc439484268177266c19a809107920f9439487b10e9212ec21f833507ca0ebc1298255007a24c4369840f0d3602ec31e80f71636023445180770f560bec326804710f60b6c32e490793360cd404883e50f6202c242bc41f127e27f2394c7490976266c0648ab30cb217d452d825304aa00f427380ba85b7225c16440bb8be623ec21a86528173266c05c80ba85872e743f8878b17a902c64ce874309762e744a7872911f6094c12a82110fda1fec3fa820317320c8a03fc99d0e8619b4402406b87c226644d183c9066a17744cd83e5087209cc591806b110613bc058831d05860c744cd84ef1106268c19a8273164610e41f083e501221c7c0c58b1909b60ddc0728369082e08a444584270496000c259807f0f6210f2161c77f023202744ce87b104a609541918afd0bde06ec47f864d04521cdc0c3818b163229c42138ad9175902c65db8305011226644d18335079230146098bc917a201ac59883a307b22a1c6078c2b0e1e37644cd84ef04e62c8c21c83e10e1a33bc1ef83d71ace0d8439683e51b5222fc25d87950cfe0e941e68845014e312408c8a110f62090c1298255132e336c1918cfb19c62bf42f78057081e344467b8d290c9a10544238b7b152e34cc6a688650fbe02c459e8ad313620b6c4518313179e01dc1648893120d02c63868cef176e0c140448c0518262f245e88b3107460f645438c0f18561c3c45f8795133619fc1d28c491422265c67d8d11152e338c67b8b7b1a6635342c58b4509de267460d87390ea200e433981871a7e351c4468a1b061a36ec54882c3098d029e4cd84ef1106268c048871f0a4a136c1e1875b01ca19941b4406b9332268c19a83c9014e2a0c13983af04a60954498803d15a60234451806b0f5614c40588020814f26645f0899d0ea20f8425d827313460cd44cd83e50f620244053843d100a224c42b85a2814f26644d183350792266c139899d0f622c8c1d780a697c304641b9817d02fe228a42bc857120d2c8e20f893f16451ca64ce8b9d0e8623343298bd4814f09cc4cc89a3066a0f244cd809108720f841f284ef0e3e1a8426d818b16321b0407283770fe22764053872891bf09cc46f4bdb8a4e1cdc582452d9ba209a437b87d104ca1f841de81470a5a205a5ecc8a3011a1eaa5ebc32306e52b6e28085748a2f224c28b47c98f1e224c2fe46ef8f922b6c3774bd591f612ec3a4845917a919f625c867c8d37139c34d4a9b843e1e3c54d4bd582ae23ec1238ab309522f4e2138680979f087c42482cc91bf0c7446f4bcd809204640f183730f6205dc0054bcb878e1c5a431c4ed10c52f0e32e8a7d0c991eb625d87ad178527ce24e8ba48ccf087c16541878ce613bc44186c90e8e061c333873701ca06ec29389f2978f05fc0be88a28c4b034c3124bc584a6025c4514bc38b1a23ec3194bc1884e234c258844c977f051c1f64bbd875a10fc136831d11be24c414a840e896b1d2425a4a8382322a0a5ddc99719f52ee625987ec966713bc38f818a900b26742dd86c716651c5e2138ad913710c365e48bb713320c9c38b87bf13f609a43ea87d11b821f8443c830d10092b66259843c939b23ec4e64a45948a14da2d6cad90b592ece4ce844b14da087c35b807b0595237e21f88de976319b44d4807c974f13bc38f898895c31e5433f40bb817613bc38f8ae102650bde47d824709721d0c17b4b9f8cda26a435348e194360fcc4704b8d81e6063a5bec5c703492dae1de8816969f1c8c26d4b478b7a1e7259acb4704952cce29b8a4512f5195e4c38a108cab195432b89b2965f220c24b88c286ff0e0c1bf8404944b28941d849d781f60f6240eccfb0afb344454b409f89de141c311881d1126027c25881e313ae15f257ec27315f92c7613e838e80e701cc3b548059b5e36fc6e986f704ca0ef4402881695fb10e42024a6396f6298c40487d10b6e09a201cc4bb0ea200e2564c99b180a1ce45b548058e9e12f46e68dcf09b2369c402430d8fc60c345d38800956b2ac46a54a3f9a9a357a0b2cbdd02ca2f7a384c7090e1a2dea47ec77317191e1e51f8786916f14a445b483796fa2f72349c4af0c810cf64d086931639004e009800f0679148e3d7852311f90f3641b83cc86530ca41e647d3906e1f4a269c3290fa50f4626983d0877b134c1de4847965e211a558cb2f1a712a5e5978d3687670ecc59a408981122cd21d2cc5707492a1e5f48b328897111c4d2896108962672033c99b0ed61ea40338a87134106260c4899c950308a45a744858d261212047ca2b011d0f2e1b583ca94b7293457e492d973e268247fc67b14b502160ba808491a323fc4d24823959226622a1c0e90a851b8e2f98ab48187030c46846b383ba2a0219fc0cd019e) (ReplayFast.packedGroup 6 0x1ba44cc89a30792220c298816082d31e340d28975049505864d289a70d0e255c4cd893f09de1c7c3b289890676226c44e87690a2212143c18b488177266405d83c9134502ee01e89a7133a2a54010803d07ca04246d48bb7060a2f245e88b3107460f64543899d1836022460a8c2910b60d843968c4900560f344cc81191bb2269c4d289571b72380c4cd8c05127e1ce460787650676176c12187b119de336c3868d6716c237246e588d9133a171c277888309761d444668bc1044e18fc35b80bb040504261f2803d004204244ce89a70d0e26944ab899b127e1d9444d889d0b2e0bda084c03d00420f941218cdb133226744d289a70232024c54a89a3079236a44ab85c7039221b402481e3098e05ac1b98c491bb236e47018d3f176e0c145e48bd1183602241b0899b180a24fc39c8a911826119c3b2882d0c0630a419d84d3187e176c3d88255005633bc55582ef0e561b04422823f19f6359c00584011a2209c4694884700622c0423d8b7f0082219c4c6855f04722e82010c2430041011e60d8ac91339008601089990792268a010cd3f00420b641f0870d19de011c6248cdb176e0c14044836117922f440848b3107460f645438c150e5a134c422899d183630a442d802b0e5633ec6888847109a37644cc8119144600f470189a71336301439c867309de303c0b089a31b52261c3df8a1104d2338c3e887090fc22ac40a38d4b1abe1c441f6891110260e1c1c1837b0ed20dc458c80df03121cdc4bc8a0c82c3098c4ce89990b4e22fc5ee8bdf063a2b8c0b081690a061d4421184470755042601082631332011c5118bcc8043090c4cc80210792268a010c0471892336c5db830501120d845e48bd100422cc41d183d9150e305439684d3110637644cc803d134e266c49f8ad509de1dcc3ba8d67134613646d4899d134e19cc39c83e10e1a04646248cef1446380c60d827d12f230146078b611b76171c4ab87651726227408489a884b72c640f18737037904262908970804300844cc83c9134500866ec8bb7060a022412a899b180a304c4d180471892336c60d8bb7060a02241b0899d0e7220b4269803d134e266408c8a950092078c51183e10f6207243868cef1c062f245e88d67001609c413e80df16fe0084504886704b62c3a053c387098e0e0c4ef4047933a1d0c0538a231332268c1e4803d134e14c41b4876906ee0dd40c48b411336220c4ce89a70d0e1c7c2778201021208a43b987070a22129c02381a30d8e0d620c4c263052a0b3435284fd058d042644184ef0eb6230c11481091605029e4cd899d007a269c1f083e505b6062416d8243133a09543d88093133204640e489a3079200f44d3893f0e860f8451183e509762e7431986411046029c13880df08f6008409c804104b615fc25b877d08ad029e1f083e5156612ec3d889a30d0e1d0c511838b110a0b94053839f0ed203944e8824b0b3a115a1c5caeb05e6225c5e188f085b700f44d3893f133a1a1c3a183e50f620b6c373874704c625fc4ec8427157612ec0fb42db933a00f44d38b9d11f61dcc100427d934613646d4899d0e72306c06f8769155e2d846028c0e8403220c56a418984c60c0c49f87b10d0e12ec3a1897f15d6225c50a87470dd618020bdc4fb0a6d041e1e8838a814f1d0c08384af0c66190408f87dd0ee6055c499409f9332268c01e81110402027c0bd8189134605ec19a83c913360954498827d05b6029a0c4c9790ac5027e4cc803d07c60fac1f2899d08ca0edc4d2895f0f1e268c19a83c9133613bc44187b104a6095419189bd05b61aac1138b27013e16fc0c4836b11fa091a1dbcd3f007a0fac3868cef176e0c140448999180a304c525820116620e8c3bd8b7f181e30ac38783610e5a266c4c383a5079a21142328c491422265c67d8d11108e267439c8c1b07c637646d4824304a6095466d832319c626f467b8b45117e2dec2c587bf156209a46a587d110ca22343f08711028e0fb46b383319b5224446dc8dc110f2094c12a83230486336c69f8c491332268c19a83c9180a2edc1d1877b16fe303c4d289fb1b5a29fc6df86f704ca0ef440b874f097a37342ec8dc91b9623641d484e5076e20046948331082e08b41b4897d01be25e2232c201007a0f941f583e3134a1ec4441899913460cd41e4899b09de1c7c4ce866d154e1b1c36486c1075f11f424e86808587094c5eb4201807a05344cc825304aa0c8c0e48093152506264cd86c70cde16c434f41879666266a0bcc6610c7d02c62138bb880d705e45694047933a19b43a185f10b8211940c48a3c807b09cc4cc89a300d62b9c4d285171332268c19a83c9133601ac058825504a60c8c16d8ae70e1a33bc6248bb7060a02241b08c0518261cb41218cdb09a621145e48bd102322f5c59883a307b22a1c6078c2b0e1e00ac3958cfb1a22211c27788831bb236e46b383e51b5234fc100877f007a10fc3698b45117e2b542078d29045219342c58795152e19fc6a58a1110ca338c3ef8cf716f6223450d89111b8221e402380d301ae28244f789cf0b2614b2023cd3f133613bc1218cdb0e1a33bc6248c05008e03440c385e90b6e2dca023c7731106090c3d88b43008e1f3c03b83af174908064d1806b133202c41298255064626944ce8b990b8e266c39c8c1b180a2edc1828bc917a204645eb8b310746)) (q (ReplayFast.packedGroup 6 0x21446af88e0844f09541614217802a006452441ad807a027c40c8d3f1ace31244cc802114962edc244877b16fe267460d830501123054614885b0056266c6028c0f130e28444cb83610e5a0f341f58cef19f620ec612810d0486336c129870d15be338c12a8bd70646211c67b89bd16f622fc55880471a96059c432888d14360fcc10b403d934600f40108c49133a266c39c8c1b176e0c140448c05182630a461f802b1332292c5d1877b16fe0d8441683cd021a093467783c91bb2269c339881914d6359c70184ef0486336c3868883028a2c0407e8a5b1a52129436088310fba1ec20d2cd11108d00f6010899d1bb226944d389571c06266c339893f0eca090c3d88227189226645258bb717461dec5bf899d18360c140448c151852216c015899b180a303c4c38a11132e0d8439683cd07d633bc67d883b184a336c56f884719c636a439c8d671b72269401e81a5029a37246e580470092228446c88d7117e027427781ad0e7e02c4538423784d21ce44cd421780420f8c4ce83eb133204341298255064626f45eb858b117e2d14598899b0e7233bc6ec8a4b183634fc0a383308363336c3868ce31a22211c5af41a59a7e336c0d28709156a217a0d2ccdb0e12059c55881471a9622344e2415b8ef62dfa07ec13b0e462a82040c339014500f66778c1b133a336c5cb402181022674010866d1335008601e8021134a23cc4d2894f133900864cc8119189202040bb803d134a23cc0108bb7060a2f245e88c1b133a02241b08d6706e62cc41d183d9150e3054614872d10b600ac1e689a302ee06c46248dd902b626744d285c71336301433989a71c0a14541408ae71a522884677824312c2336c44c88830e1a091c07f8b0101fa260c08c899b02ee20ac2eb81c911810206040803d134a2674479894e81030204010803d0349083e19a8962834b17cc2f8864b134e0a044d288f3133a171c0d288fb042e083c53689a3134e28845e341a5933a1d0c2e3825102861adc4b089a7075a228c0be8404814f1adc05386be810300f44d288f3133a02044a741699412219c5e94081933a1d44040409582fe02544be416799de1c345a940818486059c702899d13361ce460d8bb7060a02246028c13185230fc624802b0102008408d803d134a2f245e8899919b61cac11b824d05022694479899d0b8e1ec41d6825304aa05a4191840512c2069211bcb4511c603ec69f83d9150e303c4c38a1119c61b6c11b8ae7134508de624899d13361ce460d8bb7060a02246028c13185230fc015872b06c220b41e68cfd1076211c6b38cef0e1a33dc5bd8ab11a9621944468a1b07e6359c62489991bb20f9c4fd81470fc209543e882c3117e011a0d2c5730d6d05a64cd899d134a171c4d1899d04a609541918b990d6e1afc495816b1555059e4ce8751048609344cd899d007a26942f086c50042020448c88f30b8e24943c68237098e069453389210236266436084b30c7e047c32f87570daa1ec41298255089a1f745eb882f0b49029e0b581688103090c1268021134e20841f28dd90236206469f899d007a26944ab82771c06029c3868cef19b600844d383e51bb2046c40c8d3f133a00f44d2895704ee380c2e3891d034a1d4404040a7869a10d43a887af0e1a33bc66d899b134a26742f080810d821e62040c99d13361ce460d8bb7060a02246028c13185230fc1b0882d189200ac1e688450e5633ec68888471ace26942e38bc917a22664533886709662dfc31f8c0f0cc2261c5088ce319ee2dec5588d4b10ca223450d83f307ce268c4fd83c9028e1f843e880470b4e0f6407d83a3168a2cc40b38aea807b00f40538a2315fa05fc0be88a2807b267401088f7007a208440f808111f612ec31986e30c95096e2888b2e826714c409940a7933a008447b803d134e0204410881f11f612ec31984b7092e192a040c8210f5900f6010803d010224a414081770872288c2024081807a26744d38673133500f64d180a71446094c12a832315fa0f84677870d1332029c511824319b631245db830501120d845e48bd1023209541298bd716620e8c1ec8a87182a1cb42698845133a306c614885b00561cac67d8d11108e0c8c3d88dd900420a0440c8a6b124a24846b38d3f0ec617bc207899b180a34a420a873909de303c54b89871a96284442f8ce319ee2dec699888d1a8e286c1f9803d07920464511809d105625f439b8b1906ee020201ecb450ea2162c186803d1b7504c65088109981e261a053c0a71345020618e86a5010228d2053c4d90042269c40c8d3f04ee380c4ce89991bb20f8451183c9048633bc2ee8cdb0e1a04c43a882e9014e0422098c021134e266451187b104860f843868cdb0792177408c8cef1bb2136440c8d3f04ee380c4cd84ef02120dec12d803c8213312460d8bb7060a02241b0899d13361ce441684d3108a30146098c29187e00ac3958cfb1a22211c6d48d6717922f446dd813119ee338c5088987181e2dfc5438a0907b2139407d83a3168a2cc418e897f060d00f647b899d014e297c2f040218042042401e8227934e267454a88e31349062613f865f072d04261f0899d0042266c01e89a7152a1ec447b81090ea22672084c99d12b2224c08441618d0e1d92084c805179502ee18e808705e5008601e80bb004204241f2899d134a171c4d389570d0e) (ReplayFast.packedGroup 6 0x10264d3832308111dbe39f89a68ed30f2427c476785f62f123b1c25504d51d561ed83e913610c5e18b82f905e51d2e3fd844c8e7f0d04129825506461baa39ec2450eaa2c6a394c7fb1439087610f821c8357269419681aa895b224c26a42ed895a0bb21c4c58d07111af64aa86bd14ba1a72393cb7b14c6200c681472393f60b646ad45ed945617521f8c5ed07e110264d38a2508111c3e2228ae88e1312ec4778458801323ac00445df93460f242ef4009912a002237ec4e3048d1bc610f878f13a50c2618d830882a326640718151026d16e64d3864b147502a61d180a8864f16e419389988d2f0f7c4d544eb8a4a13ac441858309421c942aa45e7866a268a12cc89704b211c22cec7370e3e06ea1d9c3b317ba02241828bb7176a27dc5ef436986d2269a202c7b50eea1edc202433d8d2e0cf21dac59d1335031606285e686630cc44d042bd93c20af21a1c3b50685129e06284a68b43034c2d043d187a22662058c0d30161102e5d8899a80271494205400d801a004a33ec5f30cf91bbe43189a08dd72bf44d342018402268235dc8ed0e95177635d899c8a8b15144d343ff8be20ffa0e9c1d30bb91b964ce8a450d7d039e46e80e685b7207c16d46db903622da36ac8890f751af652c89a68033006400a8536803b007400d85368d571b340cd466f934636a45d5444387920ee2219c4430866054a317c5b30c5d1376477873513490d5e1ab846c86fb13741be43958f9a02f2054c0a90cdd0b3616689a6872326941ca89ed07211a9e3fd84d08d4b0c0417c89aa8d371f2c21387c702dd0a4e34d899a852328ac3b0422185220a4c1b84219843208843ed45d1933216cc2e8469f93460cb44d584728d3713a439f455383be28ac0dc4161934e255c0b0422b934e09cc5c74223844608ac3f4429d8d46154c2a682fb11120a7233fcb7f0eb22a12337cbc913322ed43ac8b7887ff1a341ff4653933618be38e86188c5335744fd4619915e266a30bc9a307922b5c4d145e78b8627322eec30f07a513f64cc83c916750c9627e880b0649176e39b81c90a9517664d08903053d175e60786ad1856216a1e0c27110d10d0e1d187d717a22dfc60883c10cfe266a10dc9a504360d0c46845d3933217941a445c5933a1d144f345bf85f60184326415d82ba05b432641b199de265c0d845b18ff628ba2d3c15f017116961318aea8b43035424e8b208b3b164c377457f983a1bf22bbc8cf1b9104de09b89988ac7220c2e944f9865a0f8c1dc416799b6059a1bec4f906f914de4358759133114b60bb8acd113e2672295c0a314562b321e9c3d314e914264ab84fb0d8513f64e3880d064912a644184a10a91102e3a4890e86d32694317843b06a6102a026c04d06d1129e21a8a9c891316d45cf43ad8e8a1a1c1d64485924e1ea2232c53f1099039e39380e6888f075c4ca4423938e1a9a203c4ed173d10164f1861487db193c30b43eb927e15721f0c9eb03850f464cd85b50c3207fc03e43bd8b6a2ec21dbc9a70cf624fc16643ad8e4a27a21c9c9a501ea0e4a073c88101cd0e7e31486148717269c33d8a54870727ec5b48d5a81cf25a449d876680270374073801286ff26946dd84d914f50dd633b8a2c8663157413f8786862b376437b430d8e8a0c52183c7fb0e790bf66028c0f15c2266a172cdb906fe36ea16dc89b0ca50b362338a6f080d0b1e5d3899a858733bc422883d1a0634144048cfb10061cac2f3829598760e9213ec72b103906c667d81b084b712742c2854c836334fc0d842178a562cba0adc3a302b502e6465899c80db141c35e403d85fa0c4c1794021933200841e489a28043268c10b87b104a6266c4ce825500420f9401e866d0172027c14083e3134a0fa41ed89f513321d14466806c842f02e419a899b133a0f9401e802107c60fac3d884ef134a19b438f8aa70d92220c36386c1075d01b64ce806d06460bbc5cc892a80db0c2c19a809306460724179805703860bf403640b9934626741f2803d134e1a1c4cd893f00420f8c4d28243042e09dc410881f103234fc6d480b905e21bb43a386f90e0e1c144cc83c907d61ec44ce8687134a2a44213896912d6255c1f28bc10d02223c25483ad0c9616842e28a9d0d7e03943b789c681730f8c4d2899b134e227421a825b133a266c39c8c1b176e0c140448c05182630a461f8361105a336c3e983eb19de1c3442289991496269c49f89f50d0e0f8c4d28957079202e43bd8b7f181e261c1d2872b19f634444238dd91b72380c1f287451522266c46687b10b460bbc13e4217933a269c1f2803d0d0e00841f189a507d6255c4cd893f0eca1ec410b82af0a4610d213ec9990792359c0e4897f0a12011c6948a37152e21346a587df1abe286c4888dc110f2203c6e88dcb11421fc210bc99d134e255c343899b127e119c37887010dca2a443a384270d0216142778883165102e607d83a3168a2cc405c8aea807b00841f1803c835b07241b9809302ee21b2023c017042d00f64d181ad1c0a31244cc802114962edc01e84890ef62dfc4ce8c1b060a022460a8c2910b600ac4cd8c05181e261c508899706c21cb41e683eb19de33ec41d809f05020fa41ed8dd9184a043419a8d670486094c12a822719b60c8c3868adf19c62aa44de85150762211c67b88bf1a5210445bd8047152e34cc59c81671a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x23403087aa8a17220c2d844f38f62093404b44f1883e105c2a242a185420a7c444849186421f7204bc427089a23bc25988d280230044007809685db1244176424594562b4c12243bb87761542257c7b1049a1f2223ccaa3149e190a22dc5c108b50fe607489d487b3354c4388d5487ab269c40c838a85030a0440c83b0871f26841c7809e872312bc268406d92b201b21c7c3210bf10e1608c85668703107c3b8436397921d6414d40838c3a26c41dc8083026d0606114818113c50d76444899286af22f41c741d983b20712195c3d707be26c2054c0a90f7d0bf641d883f137e33ea17ac8ef129d0bae1d183d885d312ec3a8858111e10b9e129825506450b2e1aa835d026d0a6e5e88b7e84c3055c56d824682130e940844193926a064a109c119013a23fc4cd41d187ca0f8c2f28640839f07540f089b083630e4c1c882f501ee06c20dbc4bb112a23d423841b5891621643c488a5048d06c61f28a18835f30a461f41a999de1c345c2419f934e099c109413f85b2268209ec623008904ce30f86dc81e314ec4d340e187f2269a06ec31304c1013e258874a8097012c0278138814b1af44d340458e3e03c2021c24b135213fc3614033933a1d1428389f0805f266c33d8698805b2c744d34029980a0ed200fc19f0e2616da00ac015066e0ce4051401581260b9c0508015003e1ec40db81b5035e14cc0d480290dfe1c1437c86ed0a4600bc004824304a625e412682570086128401980e501be184c4cd81fb0f32236c07084e3048e03743c5802d0fe20d2c34d403391de0cac07b825714321e9c45a8033133a0c7c022404393320f2439e80df01d60ee409c80f7027a2862017c0290dda1bfc04982eb0f6206dc0da853303520ec457d841f133626840c380a5110613bc585899912820f0c26d824b01ca010c01740e193362c140e784db0b12133206ec435048e1e2c3b687c30fe1011635b86bf086a1aa4123402f8eea0af2014c09305d602843d881b7036a14cc0d4802907622bec20f899b13421c7c052888312820f0c451899b0e3e13bc59689991106037c1ea83f503f602440c38534805300a4299899b0cf62092016c99b01ba037c01a82570c96128439280eb09f200b44cd867b006a095c25087250012160c2c285870b1200bc2718539086a091c260878b041a172426688dd03a2142a017c99b0cf600bc07280e10f3e240448581b0805b2c142a682fb09d2138c3088435048e000c3c584f10f8e1fc2014c9990052037c17e4029836e00544cc83c901d606d4126802901260b9c29981a90d9e04e417e89990f62095c58d80f7008a1d2437184bb027e192c31e86590c7e1844373866105f62c142c18bd28053093404982eb036a14cc4cd80910e3e0d8c049899b0e3e06dc29981a9005202942778999165a0f240994029802a266c04982eb05ce0ba43d881b7036a14cc0d4829b06ae25e4371871f160a02444d088c509e6095c1c082d7005a00a419f824709ee26041658561043e17f21c0c01307010d5e4cd82e705d6024400a89a1118a13cc0db81b503520d5c15182d700260e021b1c9b50046107c4d0888309de0f0c58f875a85370b9c1758091002a268446284f3036e06d40d482fb09c60d8c1ab829b05ae095c19f8247006a0e064cc83c901be173c58d433f91361e2c19f43578142228a17ec0a1114506c65ac819681e313a458240eb87ca0ee2011cbaf134d00564d2847901262cc41d187d701120d842c58dd91b7606dc0da809d05d6090c4bc824d168a359c66d8cef01161c3425d867f182a1cb40788bc901521d246088b0d0fa6211400a870d19de024c59883a30fae02241b0809d168a022c33f8c150e5a336c6088b0d0fa6211426c81b501be26645da899b180a0bf43ac80a5074a0ed40d840158dbe2c541d281b5036e25e419580f7134a1b7c07880eb1ace093412182e705d20bac0498dd91b7614cc0d4899b0f1a0d5c39a83c909060ee41fa86cf02720e141c089a1002a008c11a435789b206d44cc80a5036326846d4880b1c0606c2078c9a50f4e13e41f180f106ad11e640689a50f6206dc0da809d12f2093412b88930072267456986df1336266407288c909ee128401a82470f1212ec3f3879908f120364d281b50dd5005600a801b05ae184401487a29017105c21040eb81ba03aa354c78b0d51202620b8267087e103a343c99d0d0e1e42279c9a104c62432278c9a50f1613cc27845d1933217ac2e8404388fa182c021437586ea266a0f9cab3166907460e881f28a07091c2c6867c840f2f7c5ee8c3118661d34370850281c7268c20b8b5d040e11cc0718248840f268c1038b8a83e707cc34c480396fa2692400c99116951f363e682688e4f33dc5bd87271a091f363a687cc8fd30cb41dc47e1912e0bca186c8930619108621c84208a7710e429d416b8d7e05ac35b47db8232137232ec4bb0cb91f4613688ac814b024c05289508f9f254439884ef148e12a23e6c7390b6e2674001819f04911f2e257864f07f91eee46c8b468f6f233449585a30d011ed6191840e821305d44cd8c050211118e0e684628dcb26742e0874313521b923d6c99b127e13bc35047a993420c0c30847a183c61d0c0de479983f60f941dc45af933a112c21c85af0b1d1e364cd8c05133a306c39c8b108f0f0f1c4dc477f84aa094c45180f10e79) (q (ReplayFast.packedGroup 6 0x3a424447bf8a161dcc288432f865e1efa3bfc9a712aa2b023bdc9a70efe1dea3f4c93f103221023a9c8e70ea517262c685c9048d169e4ce89570f6d01164ce866d0d92169c02247e7966e19aa372cbd10dc91f764ce895f125504f606d813c8faf236c30a42a5983a0a923e4c61b0af62dda3e3c7c30e720a523e1cb77074900b64d3834100591efe1368417140d1eee5bd867e8f5f1f4c422853e88831c7c4b4893d08811e9e43f87f70fb11cbe444830302dd0fae4d0881907d50e9660e8c250e5e0e9212ecbbb04b9006650980190cd51e5667187948f4b162c30d42a596ee0a923cecb77166d1e5633887248f1b0cd43c64791918e016c0b888a2876f269c32583b68e2b2db438a478d926220223bfc821076d1dee21a82f08e9f3074612899d052a0e9400c872f980a2db225ec74f1bb212f2287cbc90d2a1cbc287476d8d2a1a2a39ac34d021a24da345cbc9168a2cc42c5872f0e6909762be825d0d150a96612866a853f0a94474829f05f6222438f854a87d70fac4d0419583c61d0c0ca415193320f240a84755934a0f8c0d5474d803e301c2eb474b99c619ba343c7910d0e05dc28a473f86ea091a063c2670bdd0006063826f134a10e41398341000209543da415f8a92057c2ee459f8f5a2682066c0cd1331033e2f28b5a819b1c742e940c7818e0334067841f082e167c354473d83f613e22d4c99b0cf61262012c2fb004a167423e416f82de16a22e6c1e30e8a06e21c4c967052509be1c4826f02fa05fc451426f84e60b6c137438988720e22267c957099d0e26477878b018e17344d1889b0f16033438489a1021a0e2239dc4170f691a864778af689b71a8426d895d160907ce25d81f310511cd65a287a50a1d051e69f81468e57069438c867c86c70e8c1b18bb68d2b2f2434a47258afa1a2c38cc9bf19ed1c564e08a68892f266c4d084ef127e127424b83668e27078c3a481b88457269c21f822a8e1305d4369450f96ee143c30d45af934a1e742d78a2887470e8c5bf8a8713f20baa0f2c09d03ca06e2335cc051336284c3358739183a2db22abc557169d1bfe5a2858b0e5d1b965bf857b01f5029624580a48dc70c0c44482ac8dbf2db42bd864288c3268413184608313218432a8188896b17cc25a46dd8cb21ab2367c73f134d1af61758b6c824312ec09046b7984a0a52354cb2b134103ee07d8b7f150e27e44eb4695894e2f445438363176e275a0adc999176a1d640ad46918c362ddc3ac8bb68653191432c872d003e0ca2346c6450cb21cb435683288107020c4cc408b894e022a345cd13152d19fe6898ab08cfb344c42346779a222ac2338c99719f90bf639582fc8cdf1cac67e43a5987a0e92335cc3d14210ece1d98c128cc70ecc60a436187660d82044c089182519660448c148c8b02241b04327864e1e52321c3270f7d186e1938c1087470e8c3bd45d987461f5a07dc0fb0ef514ce32289a48687098c29942a18bb20a82014c343005114e6088877e880b10144cc433d8d2a0cf21abc6770a7109161ab89a6822f045c122454d8ce215321c4c0cf071117ae33b86e4876b0d0c1da40c5819e03122f1c5e50e761c6438a457f913a15fa034c68d00d1116e2f1845a87ef267403c83f68bb7099c40545af8f7626921a8c35113490abe21f85ae81630344058401184ea004212cc821055d04861f28258801b048400645938f5e19f21fcc0d307f107ce30081f28a57209c4cf438583920e12194c02b0651129e07d87d6803f267460d8739035d00663a680190cd6007a212c66d019617ac2d984a683fb02241b08c150e59025604a809d084a228a0c8c3e507c618f2086c10d125224840c887490a72266a0c8c10d0c9617cc29141858be21d24384410d830a064408681fd04ae2464492892914d609dc2c987b104aa094c1268243044e25e42958323133a25f40dd88831336078c39b84ef0756018c26d847d084e2d0c4d1818d093a1e6453880a70fe2202c331451994821eda0c8c1fd030a24a412b89791336046428c825504a60c8c2ce84ef0c32268c0c681910fb628622c9c335134507f60fe864b030a24644948a6b103e26743a881190f62090c1138883092e2e6c4cd84ef00c62e922aac883092e176a0fec64b030a24644928929103e2a0c0fe89a30aa907f654189a511de1ec41268b591106125c4cd84ef03f915560ba811915a6266c2778883092e11f44bc859c8933266c277861883fb07f45d244878c1e2ada0c2c18515122662176c0570c85061632588210b1a207c2908184846f164c11b4185933212644948a6b1106090c5cd848713361eb427785550316136c0c28b03168617ec17645c39b5221443ef89dd0cdd15fe2e1835087970dac56283ca8203040446a402f928e0394459802f13361a4403e434b91de2a8c1a5824a846f08dc2bf41ff9336266438e85b500fa07fc30d415981ca04440ac8605079204da321c755125e0ee2317c31d08010bde47782f6822b045439e45a586061692309c2db048d09be4d085ef134501a6317899a80bf017c034826f02e6281218cc3190801108613984208bfb0f2408883b88b9f290c4d345b785f60184568899a82df12840b74581933a19b43a288cc8ac30f8c3f445518bea0ee22a6c2470b66200229dc341081d14e62f88abe8a6b20541e142af8d160aba299c2531146) (ReplayFast.packedGroup 6 0x268a055c7b10899026e14a827c805f0efc1ed83b8800f149412a89a3000e026c4d2821b015603744cc844507260e6c07a83dd07c607b446881dd018200545158a9313d60c4c01e840104ea09c415a89a102660364355802e81bb095458b40ab93460054003809b134a0f8c22280f507ba0e4c468821b03ba0494055895109422684131825514562a4c2b083c506a60d5414f82ab072a0acc02a819a8157268c4d281250ed2266204dc0ab0182026c06e8035134213bc4d0893f0cf601a4325880a81bb268c00a8007133222ac0b981711145026e4d180150156001c0ee824d018219ec02d8791080216944cc88970e3a00243d8825504a6228c1838a2b01de0364072809b104a1be42b5810e813711443cf809b032e18ec07480db178102ae38f80c10cf6268c09281390182268c07582430e0a25a44b5871f000e093433d81250e1212ec0558523133212843d8814511121b8c28984c105f6138c1bc851b09ea10d449c88a30eca095c123820d0e7a1e6406e414593460054126871f01561ec409e82630fc2043a09cc9a1127e25442778999165a0f242fe81450aad043e2e9809681d71c7c12680c10cf603ac060867b015620944cc40eb934224fc27788830a9e23bc3d88b090316036c3fa83ae815704f400389a3049a12ec06082630e3e19ec00a88ef0f62043c4d18007049a1ec447784bb01820024131871f002a24f449c80ab01d609541298a2b0216228c3d582fb051a2e4437887f90fd902ae1de87e10155043e09c888904b619540c582fb09ea043c45141398f6223bc3f0825504a61c6451582fb021613d4451410f82e2042a075c897063a02ae2bc8481013501661e2841d061e118a022c2950e721d3a003c525134601144d282e31a56268400a81251a7e001c0558560800f26744d182e31342016402289a507c6090c3a28015049a1c34092873d19de336c1298d670e3a0b6469587391836030433d8d3f1662162c22085d91bb217f432287b104aa2ed441683a30cb2007c3e988450a7e03ac25087a704c626741de869b11121b1c26584c1000e128a075cb4515de1f24612829504fa0f9c2e140ab9346269412982550646380c60d899d0e7218bc5a284a70c8a20b41218cdb049a359c16c83c91bb22ed407d8c050cb2303c2eb8c250fa60a5416183e0808b0b8c4d0899d018219ec4d18015008a0c6420088970e8a16043d88a91084e12ec22640458a4a1ec402c82e31342268c00a84a104c6093402280c1133a10944ab871d024a02ac39e879909760fc406e84e30a961b5426440dd848e10d43c5810e8157090c250824d04c626744ab871d0cf602ac33d8a910de61432055c16f0daa1d142d184bb0899011602c80c1133a109438e82e3134219ec4d18015024a0f24292824d04c603ac3d884a109760fc405586f9008a2a44177842705e61fb4444878b0dfa152a055c4a1133a255c33d8745075a1edc2fb86a680b30b8c18489a1134604940a889990392011c3d480610606118420d845504c6019452481d3079217f41f488a309fa037c055813900b203740a94309934626641f789a3049a23bc060899d12ae1c7c17189a104c6149433d80150f621d1409e87b715220c245e043ef8f0e26921f3ce0306470c8c2ed43098daa096a171c99d0182268c092893f05c6090c18480c105c61f344ce4309934a1cf43d8871d09de122418443e18a7e09f42e142e3934604944cc82e30ed22692171c9a31332093412187b1133a030433d895711de17f401083210e8a142c3db40c1934608ac4d182e3002a269c139803d0856049406089a702fa05fc45140c1972a26d421b841507c2030417643e1888e0f82171c2e30f9e269c4d189a1004605f40bf88a285c7203c3d8899d134626641e4824d10260f8c4d2802106420f942c587451ace301459885d90112007c3c28739183620b45db83a3181e309414a83cd0cda3814171824d081a090c225850b0f6d0b8e69482e3134e09cc1f7850b04a609542e787b685c72d1417189c107cd204e09283b8901f269c4d189a1004605f40bf88a287cf36a44d182431bb20f9a2e7c44b0b9d203649f8a8909de1aa2184c4eb168507b60f6830890171c7427788830b422a023f9c3610e5a30141d94509935214221f3ccef19b6338c67b870d108a14fc69f827d0cfe352c1f347dd93ba09f666d8cef0e1a09f23e6c425100200d430941a999c606a2043c0870c5d1df63fa877d0fd90f9e4d287df07ce1c345bd46a78b0a1a9a09ec52501ae04f236fcd3f0dbd1c6626d818b16161e0c3f946df911a16b46a5467f9a7e217c4268d4b05b234a43ca42e385c61b7a2d6c6770e3219fa1ecc63107b216b23dfc8830f7e153a393cc1d19de34fc1528b6d19c61c9c67b867f1a9622323cdc2eb05490fe66188c3307f21b845e947938f9a059a34dc3bd0c5e2224250816e8cab109c57a824a87cf36e469f8d33111a351c50d891107ce26bc4fd8dc91b96356c46c83a909c916b632a865a877b0c7452b424f8e3a034c07483bc83eb33bc5dd87dc821f1fb43cd879303ea1a6a01bc999049e043c01b85ad0c9520064108b9c857b14c415e43f998660fe461847dd8e1a15f23c3c3e3065a17f22b8c99d0e72306c5bb8c25138230145b642cf8fba15c41674147828e27ea019c0330f0d05ee364817a885b10b4207448981a6))) (q (q (ReplayFast.packedGroup 6 0x63e4ce8445031e03dc25d863c886f23bc22c8612875323bc2e38482850723bc14142cf9b5a0b3a061c7df1436047443b82ff041a37246e58b6b075223640f684e5018510ce50d8da910a2280438881268737268c6d484d9073510be4a987568857187419583b8884b34cc1f142cf856a0b0c167441d84c60ef220dc9a50f161052206c0eb1a66103220ac9a5086a05664d288ef02b110366718da91a7e19fc36f82d91a8e1f7c50d8a01024f36a44d18dad056a29fc37b81ed024e2daa204c5c711de12ec3a88482880f03dc2d743f18f1e23bc05887b087df26744d285c711de0fba0bcc4b302f10fbe255846e87d32664551879909350aae4288a010fbe0aaa1f3c2530d610f8e16c832686c717641b14235846a09220c1c6c9030629321edc9a712b20f6a1f0c9a712b22b021eec6630d590f6e40c846687a310bc05f42659a7e0b6413241318262351a178cdbb134a268c6d484d905e1037644980dc877f24fc33989570e690eb66778cdb15da03ac1b6439b9b5a37441bf82030d6a0e560f68b6a826304c469943938cae03aa098c13101d508d610a823486f305c4566436d99c619fc36f82fe84cb213413243618daa013a176c8970801075e3d88033024a0db436881e305da268c19a8361133a075c339810d16a1075e019812506da1b440eb81e713460cd401789b50822024c139803c86db05f40bf88a286d3013c1b48bc085db26841bc8033024a1b440eb81e704ce25fc049831306da07344d1833505d90de60be817f11450da628c899c82a7054c509436182ea17521abc4b101810d563638b5686a71c3433b41ff9b5207fa132c7df04c90b3e10682ce864f214451f82fe83a7074c453897685c703ec2bd808a83ff36b40ff428784a624c45ec4033849a00cc28b8004850b0a14143861704d50aae6d682c3055629fc10682e2861f12c406c41079ba2041c37b81d284cb270c193424583da2daa0ffcda913460aac53f86f703a62dac093c265024721dc15984d91b71030e50086f71b5a29fa046cdad055500ce4d189a5065a090c002803313420d4c061893f10321bbc3c38999011a1cf43d888d101260aec15b81a9019a2ada046c9a3134a1e1c0198353065a030c4cc811b0246049c00289a1127e2064377867b049a224c38e87b104a602344688271057607fc0d484270eba1572061c9a7134a0cb41298255061e030c1224353800a2674283866d134626943c389991342224c12181250ac21ec450b8353103224fc2e289590dde272a1a9c9a50edd0cde677870d10890c3e4d283e3065a269c4988368806709344d180050066269419688d101260aec2004033934a14bc002899d061e25644d18687133a1d14002895911261ec431b8032864f21bc50d820d023a0b3e0838dd1059d0c3e4d289a3134e105c136825304aa1022184c27d109a0c1e4e182ff8fbe286c178c86f023a08346e882e396d60b3e37b81ec83ff26641e88a3303fd0b266ad853c85871f5443942b58faa370a159c91110e50aae4888dc2853f35346b042799a96217a12ecd4b1ac1096e322882c849f0d8441642318f0a20b2117c6450e59086e1b0872c841b380c3bc42039c061dda0f6ce030b950776702877883a738142e541a991120bca0d0c2ff0e5d02fe05f8a7881570344055418990ba06220cbca31092d029605289a6804b19e4012417b82221da20b7c0fb0f4905860bd899c82b3133c4d240cb8e920d5a062c0cb01890556127899a82a704cc19341458afe269209cc25d03e904ce1d1861a821f29dc05640fd933a257c16740338e5200ca045c08b16fd03d629f885081df1e2406040eb99b606a206ec7291371036644984708187252427c40c191261fba055c0db080d01c62bf8502806f267460d87390d6d009629480c2800f0cb44d14005800e001419689a2800b268c0608025000a00d44d0893f0cf62034410880a800b00140038337133201c412680c1134a001c01289a1127e0014004899903920cdc50f85e70cf60cec4ab874510020bc40b0870512d21f6c2e384bb006e192458b815904621ba454e858d0d1101c64ce8b1704a900164d1802513421f3c0608025134226642988525000e287c277871f127e19ec19d8125042e220c59683f51186155c0d384970b521eb426d864b1042001457f818d02aa08bc0d085910ade26742258070804b268c0038339004a02ac02d88a2815700940038015018219ec4d2833b133a255c12684010f62225c027874504f2080a012c00706720054012871d0182269425d80d9049a02ac37182fb09ea228a055c5250012098c33d83bd0fc202ac45185790fee1fe43fa84f5099a0bec26d40d98976005401280c10cf626944ce8957084a09341218263094216042928745006a2a442d180ab0dc6222427183c30b9102ae3f080aa804b268c4cc80d90f2212ec38f8525018219ec4d28007002a287c19b8339049a00244cc81dd04c604943d88255114628ac03b84f503860bec0e58b050b0e16240128b050b12161c3fc87f5099a136a012c44d112e1f8436a82f9051a009437882c9094a1fb421988e5099a03f206cc263018219ec4d2899d0b021d1454880d912fe093444b87b1084e12ec22640d9934612ec060867b134a26743a28a910b02098c2928015049a1ec421389a5089a1b541e188ef0d0103064d38007066a) (ReplayFast.packedGroup 6 0x18a0f2c9a1110613bc2938a470b3a065c2a44153933a0eac0f18388805b268c016899b133214543e789a082730abc5ca402d823200b4246899d0ea2268c4cd8515134213bc19a81e5091a20ac39b86cf172a09344da87b1134a112c20f88ef059100b608c8c491336336c59885d9168a162c6ec89a30a2a0cd41e48ae7134234a41dc8cef0f9e1c345db83a302661964586822f0fa600ac422853f005a14546b38d3f04e62be407882e50cae04e44d240c78602072c1e940a78fce1d641038bb702a5008e011899b014e031c4cc89a3066a14945138951133a20244d0427b824a1cf20a1c4a10e3e10842ed841f134213bc441856315121ae2063c0231336029c0a1867b04e6268c1b782730cf610e4063827b0a750dbe4d28335030610fc369827b081d050e0a180231336029c4d180010299060e33d899d0e862a420a6c67b0e3e149427b8b068287008c4cd80a70cf61c7c126800504e6050c05382730b26266c38f8023087214ec20f89a30bb626842778883021a16841b341438a4a268c19a8143087e1b4c20789a1083e13bc441810d0f5a153c59f4143934a268c19a871f07921ec400a826f11de149433d899d08d61d0c4ad85c712ae23ec0b5825109c6050c04b88a3160a1b5406f8103049619943c185af06dd029e4cd80a7029a26640c189a2877f224c04b41838f9e1b4c4d0414d814e10fc139814d0bde268a0a6c023133604644d18335016726842778883021a24fc3e789a3071e110a053c0231336267433980b3134a029c3a88a90814f266c12680230166029c4ce8673134a255c136842701c726944ce85c70f1e1d444a587b10d421052053c99d016626940a6841313460cd41398023133a02cc4d289570b8e0934477826f029a266c3398751079213243d882ef030617bc053889d133a19cc2f086cb0d8a171c47784bb085e169c07183bf0c7d104e204899887d7222420e43bf8cbe2052198c8ef1b96273c45080b081c7267433985210786169a053c9a50ade029c5d9800305ae038a0c1c1190f6219cc4d084ef1106043449f8b430772183c1c740b38046266c4ce89a303060d0433985db0842268420f84ef110604340598999071e04641e483b884db267427f86c90bb907a6260843d11ea0e5a028c99d00722b2c4ac83410ce61f6c08c875112fa01440dd83c70f6207a40e58427087a12cc1d7826d062e0cc421543af9342220c1f541839336008c4d1899d0bb626840c187cf1331060e2ed89a1021a220c210841f09de19341a0867302320f243d883b9071e060c2434331882610a429d414d8046266c4ce86730ea2268c0008335029a266c19889a2829b26941c085e1075e105c0a589990a3a11fa0a5c5fd04a605340a5825512fa028408a43af934213bc441810d127e0efc59f8229113a27ca1c9c737134213bc441810d127e15541b34381933a19cc4ab8a4115210cc63c385db13321f3c4d042818b06267427488cd03c617345ed81c084f726840ffc41f030d041e4af85c70e86010a035c9a104fe01ac13d82810bd6107c57f406b934213bc4418543133a01fc2f586db06621dcc28140239346266c011824d04e6288457c844b087214544ce89a50b8e19b43a1816b12561ec44d0888309de269421388ef0e3e0eba011c023133626644d185150f9e2682011c24d1346008c08c8335133614544d084ef110600b4246899d0ea201ac0ff89a280d726942e3895f0b1e26d4429884b070100b608c80390a2e26744d2806b005a0952011c99b049a268c08c83350f621f6c0ff89a5004634a4677870d1892336c59885d9180a119c26988450a7e26842778089136a107c69f8da904562e54240899d003e195c01b844b0ea2338c075867f15da1b7c3888107137a20ac39b82c8820f26944ce8739183636e45988b450b161f3c5db864304d2059c6ec8106859326742e3858f09762b1c2b98635155507fe19a86ea83bb0e4c56e41079a66351c6d48bbf0fc607fc08e82c910ee354c6aa82e103ba21ec083413999de04e2240cb31181e12044de836289fb063432344e18eea1fa2267c9450ee113362e387510a1103e62b980f88997050c23b41cf8946286a0e2c1cf038a26c2216c4130859057e4ce84e90d92057a264c99d0ea205aa083c8a7020d12963ff872289470b6451f449785b22142244c99d134a1d0c2e388ef014d12062c58b451662303c171876c88ff26743a880010a42123c21082470a0211fa237c66f0e490d1e2f4813f909a36a44d189cf0c0604fa155c0c309b20aaa167c68f104e1a72036c06d13390aae6d482ab1345074e2928745068d04e607581d2814704e4167400d801a028a1c8c5850c9e0e42233c089045d0b3e67189c319ee286c5bd8b71059d118e6a38432889b13843eb89b2883719845b2430797921132054cb3101510b3e4288a010fbe0b3a14fcb310dfd074e6d489a3134234a409c8d3304f2351c3ef829f143607fc08e8a0110ee354c6aa82e103ba21ec0e98b6a827f15f418340c39b52268c6dc8a1b023a0fcc43b820d16d607b437b8a7f1b5a2694061813f1401003e08b800f0e1d007600e84e481532d142c580a887d3266444183e9015a1ec2038c593134a106c0384011836600443584459934a106c0c282f688a3224435d444d93322ed43ac86bc888323ec21b435399de2eec1a9824301d5)) (q (ReplayFast.packedGroup 6 0x2cc40538ce301d619fc1b686df0fbe37246e58a1b074e08940938b63028e013456e410b9b52042c3868cef1892336c2ec807106c6196411784d3108a2c340158aed034a2bcc5a28119167a34fc1e48dd91ace044c222832d12f2228c1dc81bb00ee0f7c1eb8387180a072c5c18acf014e34a467180eb03ea34cc36f846282171c346778c4919b6176403883630cb208bc2698845161a00ac57681a515e62d146ec8d67134a36ec26c83ad180a029a048c24d133a1d4400689a713461f6c2c58091020a1ec2048c24d0e1a33bc6248cdb18362cc42ec899d0e72096c2698845134637646d48d67001a26946dd809109b20d8c32c801f00562bb40d283ad0cae30146074105933a19cc2f086cb0d8a2a44466842712ae131c25d85a706d212742c284d1112a15a432f853482070a2c1448370812309343868cef1892336c60d8b310bb2267439c825b09a621144d189a5065a36ec08c8d3f1b52359c0068aa9137a14e45a28c0504ea028417180890902175c4be81bb0cae00ac0a481e70396338c0758aed130a1cac36f8399135619fc50d871117060c4c08e82f301220be453940b381d602ca080c3c30ca903c626c8424818713bc49f84da8167336c33f8ce30ce236e469f8da90dbe0db406189cf1a8e12742c28d330d4634aa058c9a51b76136413240958e1a336c59885d90cb208bc269801f00560bf46778aed034a34fc5a2858b0f9e1a444d08d2b0cae0b643ca80eb0cfe270c6998a1b1a8e0aaa048c9a51b761364437839a8103268469484ef110625c41a3407184a6052c04089ba80d7094c08b40518216228a011c0db0ce61332006c9a300d6266c0068023012a014403f80711212298448f80910876061c3e889a0812326942de835080e3266c011800d00d6268c04a805101c201fa028c00504e60244038890912d6248448f891500a21b4c0c389a080e32bec03889a0812b0cd44d1407183fe0ec2035c99b001a1c7c01189a3066a0254035824d016602c43e880710876145c4d240719336003401189a3012a01ac059899d0a5601c44d180231336003438f809500d602cc2ed80b08167149400640b193420ebc27788830a9d01ae4d18af91336008c00689a3012a14544d08217110613bc19a871f133a1d0c03584b3093a153c2a48701025202c437589a48163171c4778648812b0cd438f800504e6024404a890912d6248448f891500a220244d08201032e13bc44182170932158c3b985490a960d9c47d82470dea13f204ac005066a09cc048871f0a2a2be45ca80f1136a26844ce844b134a107c2778883042e1d1c16387430dd204e44778095134a171c3a185290e0204142998477167d02562a7833d09961222028c33504e602444ce87430002164c028833504e6024438f85db028626844cc84ef110612643d6819706ce0f241c7833d0a92154427e851080a3269424485250dd2171c477849d09661b2c362856f020618fc1198815077500b64d08397099d00364cd802d001a268c02889a30e12268c08c833501650146028899880c726642508731134208041d786ef09de220c254812f0b32040424d84050c9a08e40f440518da61f3c4d0404d82ce1f3c5db8236801b266c4ce800d0d8e008c0168915124624844848051134604641c0804c80a3266439885b50d31013603189a4801b1ec41268051133212844cd873113460cd4006899d004600b448a89231242242400089bd013a0c7413981a902be130421387d90472013411e879911de04ac4d28bc50bb60a7417d8a991501013611c8731122a247c49189211212013412589e308f212cc26885fb13221fac2cd84e3047e108a028c9a3001a2674011802d123e248c484899b023220ac39b8293012a2b9c3ed871714ca01440ac4095804600b400689a3133624244ce8923023220ac39b829315ce109c1e48335122a247c4908001137a027418e8273012a06a40f187db009a092c24e85b1096602c43ec83210fd608e411f83b912da25cc4b784d708320d7c1ad83a90041013640185db134213bc114400d933a00e43d8804d1332268c0a985850006266c3e789a10bb6269413384a10e6226740e0888904fe149c00684088383008c2ed89a5005a099c2f7891513360f0c1268001009e14842b685690986163a0a9c023133601344cc87cf1342268c2ed8db9134a0b6469f8cdb1a56267439c8b310bb22ed41d18659003e306c5a2858b0266309414a8c490cae338c23789c304b6134c17e86710e56125c6ec802d124609346b380eb14362b7420483f31712049443b8281139e37446d4891a809b1ec44cd8023005a24244918915023224844ce891f04e601344438a3110fe09340a985850962268c0318253134a095413f804f0142225408a80f70ade07043a886be82a7266c011802d1212248c48a811902a6247c490824b041e268a026c2731336008c01689091246245408c815312420abc001849d0786149c0f2859d08fa0bec27784270b621f644d1832103f60cd420b804d05410abe4cd8023005a242449189150232054c48f89210496083c4d142a188aa0a82107c119066a0f24031820f07720f945ac429d8bb6167a13fc35d06c10816277827f09c1070619289c704661342006c273082e2c1414e82fb040a0034308406382a6176c4d0820109de220c3ba81e512e20e4c12581c103c6) (ReplayFast.packedGroup 6 0x1b1c32a87b080bf00344d3804d1346266c014824d027a02cc6b38da91bb2011412a87b109b21c346778cdb166217641b18659045e2d142c5850f161a1f4c42280391a7e2f2439c867b0232004c26e8bb70186268469582d90a7e028c5988037052a01ac02f8b7481472bb405180b102d230141da405f80be20da061c4bb0a4a19ec38f8259160e1df406140458e1a33bc66d8b310bb20d8c32c822f168a162c2878b0d0fa6211401c8d3f17920a7c4cc8bb50eb21f3c2048b75134234ac4d28dbb008a0b6429f84d9061102ce292800509760c32014c99b009a04f4292858b168a09343868cef0e3e268c6b3800d134e336c59887490976376409987b1028600145e483630d161fcc1ee829f0fa604a44228aed034a00a4126899b009a00344d389a30266050c002825304aa1ec4292899d027a051c126899b009a00344d389a30266050c002825304aa1ec438f85250e9212ec4ce867b0232137408b825109ea2c1c17d877d160a188c06481f70f3d00a64d280b311de05a40148bb70bca0a0c5518654828f12ec3a487050fb6044c22b8b13043e225c38741438a2e26940bd81430fb502ce05989a2828712ec3a4852509ee224c06c87810f1223ec0f94133809a266c0068dd90e9204f4292858b168a09346778d6719b62cc42ec8999176a03340ad87590f9e2bbc32c86dd0f862684695822f0fa60bf4576853f0f62050c25d86250265050e0028bc900521032099c89308d104be4d3851d076d04a660e8c25052a081c1d2410b8e92164c25d82db088103c625082f30f620682050c2770ec90136026899a80e30cb44b2404d934631240068cdb166217646b38dd9009a26645da815b0eb236a432c822f09a601c4094802b05fa0934677870d15da069405089bd17920bac5bb80f1009a1f3c4cc40f1934234ac13e85171b5231244d28dbb09b20f8c69980eb180a1f9a050c70d19b62cc42ec8659045e134c17e8cef15da06943ac81330a2e1f3c67180eb134a36ec4d08d2b08de03c204ac205049501c6026899900e2025404e862102710256126870d1892336c59885d9009a056c32c822f09a626643ac8bb5025200ac17e8cef15da069469f8da91bb2359c0068b4515de1f3c0b789a11a560b6413e884d13861f7c50d812715ba03ac60287e680e3312466d8b310bb201340ad8659045e134c6d489990eb22ed46ec8d67134600344ce801f00560bf41268cef0e1a2bb40d28071137a2f241758b770cae338c075867f0dbe1f7c50d840905e101c65988aef012901366ec80710676359c4d18c49001a269c66d8b310bb225940a58cef06c61ec438687db0cb208bc2698845009a0274579821312fa267400f8c0503c600ac2408aed0cae069467180eb0b5a042c4ac8805078e109c21e84b3097216ac1d7824b10a202846958d330946286c1f982f1098a141421a410b934601c419d8965009a2bcc6248c050902195c0758cdb19c61c346778b310bb2052c1b18659045e134c422801f00562bb40d2809d12fa078c00689a70fb61ec46ec8d670cfe1b7c0828a1b07e60bc2050c883040901364d18071067625943ed82550232094c25d804d0a2e224c01c80d9134a267408b80a10e26216425f404d825e268c038833b12ca1c346778c4919b62cc42ec814b06c6196411784d3108a1a2c586802b15da06942c58bc9053e2d143d88dd91ace00340858db9180a0132097c9a300e20cec4b2870d19de312466d8b310bb2052c1b18659045e134c422868b161a00ac57681a50fb61ec46ec8d67001a269c4ce86570ea2338c075867f020a1b7c50d83f305e102c64d08d2b0afa02c2071c2a514d101c6126870d19de312466d8b310bb201c40ad8659045e134c4228bb513321d64097812900562bb40d280e31bb236a46b389a3001a145c3e789a51b76268469584d904fa0f8c69980eb02662d3409581398f9e268413183eb0ece0ab2099cb3100722bbc152412f81c609343868cef1892336c59885d900e2056c32c822f09a621144cc8759176a37646d48d67001a269c4ce8c1b003e1ce4339803900560f844de8aed134234ac5e481a504fa0bac24b8b770fbe195c0758d330946286c09384a502ce09a4602830681c731240388bb51662056c4cc875901c604a40158d3f049a1c346778cdb0bb2196411784d3108a37646d48d67001a162c3e789a11a560b6429f884d0fbe09f44e18a1b024e0bc456e80eb025e2bc45e484090f3504be6248b31168a2bbc0998c050fcd04a659885d90cb230142eb40e3849a1c346778c4919b62cc42ec807102b6196411784d3108a26646ec8d67001a269c4ce801f08b600ac57681a5014f267469f8da9134e1f3c3a889a11a560b6413e885113861f7c50d82f111de02462cb858d020901c612689a30fb60464038809115e6145c25d8893134a036408989790e26216425f409180e2268c12687db1bb21c346778da91ace312400689a719b62cc42ec899d18361ce433989590ea200e412d880507c209b44de84d3134234ac2138363180a211429f80e30cb212042eb84d90cae00ac3d880eb03ea1c5c69983e31b76215426240718f622cc400689a3049a02445798b4500e21db42c58bc9053e042c6dc870d19de312466d85d906c6196411784d3108a2c340158aed034a37646b38c05009b336c6778aed0b1634fc3ed8da91892)))) (q (q (ReplayFast.packedGroup 6 0x1f1442184d48053266c0268055000a0054477801300be00a44cd824d009a004c00a809d04c60c743d881a911de1c1c25d813d0201017e37c8705097607c202ac24d0a2e0052028c5931332147424580cd0cf60fc408380550a5610d4028850280ab14a4288843500a316341e7404585b6158c2814015801a269c026801312d225ac12685930052266c33d871f13462694022805f134a00a4028801513460f241968119013a0ee41ef83d70165005659885d913360134028800506c619641178bc904c60b64014831d1a7e268c4d284d91b7600340098dd9049a1c34677871f1b52359c66d8999176a1d642f2801505d60bcc5bb8b0d0fa6211402a803715da069442682ff138609f438389511a55017e4d08883127e13bc02f878700c6268427789a7127e220c3a185930cf61c7c36d83e110321ae432685f10b82068c1a7806b06b1018e18e870700ea230c2a78197010229c202fc9a109de00344d3893f110601343a185930cf61c7c4cc806309421794002805e810309dc57f88750f4501ce4d084ef127e220c3a185930cf61c7c25085e500bd01ae104818880bf158c35c85c108b616cc1a7891d03020d6202ac263063a268c19681ef00f211143d1828d05160a245e283cb01e61a940ed819b00aa1ee2028c9a5001a269c02689a300a20f240228959065a00a4126899b0cf61c7c08c809d03b21f6c06382530f620ee412a83df07ae017c03f826d0e2e098c05e8855062e177419586cd07a1017e1ef809d13460f241968113022e017c135807301ca0c5c17d879f06561a5c3668431044202fa028c029134a01344cd89a30e3e266400a84a1019a0cb4009824d0e0e0c74129826307d604f425d80f10f62152c213843d0f320bec00840439332179425080cd0e861c7c021404593462694006804d005209344cd899d008a01444cd8045134213bc00689a7127e220c02680130cf61c7c40c870700d5014602880a280d7153c2014063934200344d38819127e01344cc80cd0bca018a022c9a5009a004c4d180450f0e00a437c87db0e0a063a028c99b133a2694222802913322e3409c4045933212844ce89a5009a004c014899b0e3e1c1c0ef807904c60fac30f87670a95004e026859313360034028808101360934022800d009a266c01480510026020403589a70e8623bc3d8810481371dec4d0406b80d60c744d3809d04c60bcc44480a70b8e1d0c4ab88ef0b2619ec29284bb0f6204f41e184590caa140436386c281030144026800d133601142c98081134206141db4081801a01344cd824d00520144009806b0e1a33bc66d8b310bb201141b18659045e2f241ee87d3108a26740538db9183a164c6d489a31ace14941f587b1180a303c612813d01960edc695853f11de00341e18dd9139e0fe404d826480d7268c1e48593134e25541ea89a100d60cb4040811907720dec23980e507fe0294245889b164a10d2040c99d03de268c4d3895507aa26841e48593023202740ec80c70226017c07283ff014a020421a406b934e25541ea89a10f1e268c1e488ef0b2619ec0a280a509160cec44d84350a2209441be811911460fc406f8b1b080e11ca009c04d001a269c4cd867b00262662028c04d049a00a400689a71336268c4d2805100d6029c4ce80c300522694028806b023202744d183c9065a0ee41ef83d70165030e4d087db0f62030a03ac9a109de24fc441867b00f601d445182570d72192c294898081670c7413182f306020c5c4d18253079207645c0869f04aa2d52053c31d0b2601e422280a7013a02cc08c89a307920cb413182c507721e8c1798377020502ce4d089a7127e19ec38f82c70f5a1abc1a6838b0346192a053c9a30146268c03c831d04c61e8c16882d503de0cb408c809d03b2031c21540a39342269c49f831d0cf61c7c3ed811307ee1ec425d87ad030e1b8421387ed043e0f0412a406b93460144026824d001a269c4cd87db00d5020612888a280d7224c25d84750299017e34f83170ec501464cc800d134e01344cd867b002501160268593001a269c4cd89a3000a01444aa845100be011408889a307921582022c14507de029421a804480a3268c4d28787001a269c02689990bca12844cd80cd13462694002824d0cf61c7c028806b0a5225643a1804280d726940f5802880bf269c33d871f133212842f2851d014a122c44d8435059a1444271893d1272178c2a5887f0899010e3d8827b0ba2126c30a85030c4e18ac316877d008501464cc85e509420494487873d073d01164d38251059e0cec0284029849a00344d3804d133619ec38f8525027a00a40598593097601ac4d1800d1ace36a44cd824d005201342928745027a02cc4d38dd9008a0f243868cef19b62cc42ec83630cb208bc5a2858b0a1e2c343e9884500720cb43d8825504a6017c0408037028d020657681a5010236ec17a818511de04142fa855115a60e1c451870f04a2225c5c382f68103017c006804d1346266c29280290e8a093409e80b31ace36a46ec804507920cb412982550f62136401c8d3f166217641b18659168a162c2878b0d09762f2439c8cef19b6046400a87db0e0a051c1dc82e90c6618f40f88457183600dc07b88bb184a2bb405383ad066627040408bb704d61f0406387e102ca0be4195406b934a11644ab88ef09c614045828aad0b0a) (q (ReplayFast.packedGroup 6 0xe006802902ea266c0018999008a266c00a8005000626644ce85e500622cc44cd8015000a0d8c00685d90cb2000c4cc875917922ed41758b77161a00a4084824d0e1a33bc66d822f0fa6211457681a50ae219fc6d48ce301d61b7c38889a3133a179469f8d671bb2286c01380291336005400189a3133200044a88a890a21009e56e8dad056a29fc0918811004e0dfa018c03111de253a022c7cf134100a6014800d02e205cc45140299336005400280031332269c4d185e5094203342c9871f001a26743a180551336005400289a7000626646b3824d1b5237643868cef19b62cc42ec83630cb208bc3ac8bc9176a0bac5bb8b0d0fa6211401b8aed034a128469f871f05b221343ef804d19c603ac1a986df0052286c6a382f11a6614740228d2a80ab2684039888309de24fc2b1812f0d5206cc4d285c1065a16541f4404d93321d641b18bc9176a0bac5bb8c1b184a267439c89c1180a0c1a01cc17f02fa228a001c003001a05f40bf88a2806326940cf89a28007266c00a89a7000600c40c1800d02e205cc4514031934636a4126899b002a00143ed800d000628244d38b310bb20d8c32c822f17921c7c3868cef02ee336c3a484bb156603246ec82531ace07dc2f2870506b22edc69582eb04aa2ddc5158b0d006e1f4c17e8aed0a7e02c2001c00d0062000c4d3824d002a266c006874311de1ec4129825514560412018c99d02e205cc45140278b8e1d0c4778a1880070034026800d0f62000c0b881731145000e126870d19de336c59885d91336005400283630cb208bc3a687d3108a36ec4d28dd9001a269c69f871f02ee000c12b8031180a303c01b8aed034a268c6d483c909b2359c01c89a11a5213bc49f87470f7e0d1a001c24d0e1a33bc66d8b310bb2266c00a800506c61964117874d0fa6211460d87430e7236ec4d28dd9001a06cc4d385931a7e1c7c0bb8c05181e309401b8aed034a0954451827104a2009c4d18da90792136419683b91ace0eb44e080a9063a0ef402a89a50f46268c1968dbb1bb2005469f899b05b2177c571828f05a604f41248d2b000604fa02ac9a11a5213bc49f85a90e8e0d1c354818d096617c40c8404d933a05c40b988a28073005400681b3034e34fc126899b0a4a0b641fa884d1a560bfc13e8012804b220c04a4015801a00540be817f11450056006801502e605c44514015849a015428b824d0e1a33bc6248cdb1336267439c8b310bb2306c12d84d3108a00340bb8055134e256413680151bb21c844d28dbb004a36ec4d2824d0e1a33bc6248cdb1336267439c8b310bb2306c12d84d3108a00340bb8055002a0f8419d8dd900721c8408c8d67013a280c6028089003e00ac57681a5134636a41e484d902f60ee41b183df181e195c67180eb0b5a0c9c6998d29083a0a5c14c86a506e100964cc8bb502b61cc44d18da90cb21d3426c802b15da06946b380250cae338c07585ad064e34d40b38269180a0d54026830680ab266c00a80550f9e266202ac00d00aa05c40b988a280ab01544ce824d11de266c4d38751020a1ec202ac24d0e1a33bc6248cdb1336267439c8b310bb2306c12d84d3108a37644d28dbb180a022400f802b15da06944d18da902f613641b18c0f0cae359c1d6404d934609ec3d88b42802b093400a804d0a2e2692026c24d002a145c0068dbb13461364026817102e6228a026c24d1a56312459885d9009a2ed41d18659004a2c34015827d133636a46ec870d19de336c11784d3108a14fc4d0865701d634cc6b383e2809b0034026817302e2228a026c24d002a145c1268d2b18922cc42ec800d02ee266c4d389a1002a013402a83630cb21d34015827d134626746ec8da90e1a33bc66d8c1b0e72096c26988450a7e26946dd84d9180a303c32b80eb1a66359c1f14055934626744ac826d0f0e26943d880fd077d0136006804d02e205cc451404d802a00e44ce4015801a00540b88173114500566ec89a105b234fc695824d0e1a33bc6248cdb1662176400a8bb70746196411784d3108a14fc426899b0e9a00ac13e89c31b521c446b38a1b180a049c60781dc8053286c15589a2802b003400a817302e2228a012c3a3180a303a00ac9a105b234fc1268d2b18922cc42ec8015176a0e8c32c874d005609f44e1870d19de336c60d899b133a1ce412d84d3108a14fc6ec8c05181e195c0758d331a8e359c21940159a5609343868cef1892336c60d8b310bb2266c4ce873904b6134c422853f13420b6469f8dd9002a0d8c32c874d005609f44e18d670866301409840159a56268416c8dd9002a0934131831d0f620fac6d489a31a7e1c346778c4919b6306c59885d91336267439c825b09a6211429f884d0e6212844d3800d02ee1e1c4d28db9180a255c044815f003e00ac13e89c31ace0bfc19888a702b20b5c0378666802b09344d187db1b52269c3ac8d3f0e1a33bc6248cdb18362cc42ec899b133a1ce412d84d3108a14fc4268b450b16022c32c874d005609f44e18711002a0bc46b38a1a802b266c28e899d0ea20934048899a802734fc16c89c2801b0134292899b049a0134009800d134e00540148025000a2684277893f1106164c33d871f0a9e1d6c37c870509762c7c4108436804b269c4d082db09de24fc44185930cf61c7c3c7877f1032227421a85f90c9a144402280250f66) (ReplayFast.packedGroup 6 0x1a4a06bcc1d180a263a068c85508b9005e4d282e109ca17a432d801709660d3c0e880f7035501be0aa8a7700dd01c66d489a509b236ec66d874b00e2030a05fc999093e193c4db80be819726743a884bb0b4603ba05fc0bf133103261538d2a8077266401d81c9023201640b1813a818f268c6d484d9005101be037810e8187336c677870d018503162f483d90e35030e5348012811703a406b80d30ea2022a05fc49f07d902861d0883881131d4415440818e1a004a03ac4bb134a1fec24f864f142e134410e8449077215641c6811b151d01be55b879908f1004e69f87bb00c600a450d801304ba34a45b4404f933a00342044049938e2a32023c695179226645da875913ae276a019c305053630144c7400d801a2674019812501260de42ea8173114500a63ef8074801b090c4d18d67049a1c346778cdb1b5230140eb89a70ce61ce405f8d29134204940198c49001a0cec19683e11b7234fc01489a303ae269c0068673017e268449f832d067200cc6b38c0514ee011c2ea81731145011e0198093049a1c346778cdb1b521ce405f8d291892306c11884d3108a011c5da8541168a129c044801f005609f402787b0808f01bc3d8402993322edc0a881c90a822a0c1828047168a306c0448467146e03ec0d7898f005600a4509827d08ca29a44e187df018500364d18d67049a024c6d48c0503ae269c33980bf13420494019800d134a02840068c0503ae269c33980bf134224fc53b87b11ace268c126870d19de024c6d480bf1a5200cc62480c5176a150454180490bfa2d1411684a70102029c19485d7108a00ac13e804e818b359c0498125006601bc2ea837902e6228a050c999176e05440e48a83009217f4477804703c605040108a37119a0b2c6e48cef0e1a336c0198c49060a119c2698845011236e44d280bf1a52075c00f802b04fa03d43ef80751436270c69f878f061e0312037c24d19de1c3466d803318920c1423384d3108a02240498da9017e34a400f802b04fa013e6dc89a5017e34a44d081d7134e0e04213804f0f1e0d5c062404f9a7e01543ef802f093e013c4c68895111e236c46e81f9048218c42bb806e805f36e44d2855f0bd201ba006c125134600bc6b3824d012636a460281d7134e19cc05f89a1127e34a40198c4909b205ec27c87b113322ed41e28a1704a6095453b83050bda0224233801f005600a413e800d017e00cc12982550bda075c4d087b10126269c4ab893f0ce629dc1c08427021e13cc34088890fc222a4050400d9b76003406380f50fbe01d450d89c3018a34fa063cd531aaa139459c82df1416032a062c1d7134e19cc05f89a1127e049401989591032224c28389cb0d8e282c06440bf9346093467780c7134a090c66d8033189203145a284a702f62ed407d8659024a094c12a85ed0e9a00ac576899d0e7207f40148c1b0e1a1ec44cc856109b236a40eb89a7012614b46b38dbb180a263c5098a690f76024405f87df1a5601d449f8a77142e286c00989590a0e224c40c89cb13ce282c50640cb888e06f2063c1250066031c04985d506f205cc45140c781260c643d88401133a075c4d3838112ae225c06340c993fe06f2063cac7012d0316181841c80df270c03740bf81221f7c5b381cf00e90066677801914d2031203ac11d056601d205ec2d91a7e1eec0098a1b07e62d9c06340b394362d9c05f406f90de01ba046c08d017901be0378a1b01662daa063cd47140201fa062c70d16cd01d60398075072902f603f80bd1b7213644d140c394360e0c03f40bf9a8e28041f9807e817b0b0c05e407f971221dc0378b6b03da01fc6d48a38816702cc0f640bd80de01cc12240b3823a01ca058c78b05ed02a6331821a814f020433140a58f3a19aa051c9c304ba354c6aa82e11a8e21ec41b871516cd02764e4805080bf038c5b3404d809a2af402f409b933a1d444668ac702ee2e6204ac54707f5024616c804c811726a412585bb0d85008e068802281031a5425386e480ff374c18a40759ba2080a039cdd1062901be6ec820c80d737643f24063834a09e202fc67d04f1015629f827880a30694426404d8cfa2142022cb771619010e17d80610c32268201bc273050d00c60b8811280530f3419b4027832a064a012c6730d8e294a00dc9a7127e19cc1ed401582c2106c125400d8036005c4d280ed0ea9000e1218003001a05c40b988a2800b05c40b988a28007000c00682e680072674001899b002a1c7c0068177134e009c4d38015049a000c2c983ef133a266c4d1832d12b200340bb800511de171c255843500a2082c1e483a108e6039406289cd09160092013c9a1110613bc1f082170db624fc35c81a30b51009619f84f106d500164d38015004e14944cd899d0e722cc42ec8c1b04b609343868cef19b6001412680031336005403f800d02ee26744ac826d084e268c2c983ef0e722cc42ec8c1b04b61c346778cdb0f0e1f6c3d88363087a19643a684b30fa600944228d2b0a7d00164cc815b12a20012013cdbb002a14944ce89a7049a000c00a899b1346164c1f784d91b52359c4ac800d02ee2cc42ec852b1bb2009c4d38015049a000c4ce899b134601fc006817712b209b43ed87b101b9009e4cc8bb502b6010c3ac89510cb21d345e48d2b05d62ddc01b827d07c634cc02680ea800b19643a68d2b0f5d))) (q (q (ReplayFast.packedGroup 6 0x4340418365013d00a6014899d0456268a014c24d001a00244cc851d000a0064292867b0bca267413788ef019a123c12380290e12268a014c9a1127e04344c5815d084e1d2407187b10d0100264ce800502ea002408c80930392070c0f081d5134a0d04139803d13460c2c02b842a801300144ce89a502ea0d0407080050012268400c867b133a269421d8175012a266438e85e50682024c25d87b10486094c12a80cd006a268c00082730052094c09586b1006e094417d873e805300a422f89430ca602b421382fb0daa0154047402981ca16cc5728ba8801300144ce89a5065e268a002c24d001200644d3867b00762684002800d127e268c3d8825500522084085402984a6267451589a713420b6c0c28157097623bc16686ed0e0a2acc5b780f7022a094444182471116124c32a4027801a12ec3a4893f0bca1c7401a83fd086e181455240098032269c01d89a1000a090c0168d3f127e34a40068999176a033428e8da90012179447789a7006a2dbc32588b111721512004c009097614742f289a105b623bc49f867b0e9200d40ab84370c96262c27384df0ae61934111834a801333bc3868cdb17921fcc182875905360f743e98845134e039c28e85e51ace23bc5a28749097600243e580350e82275c21b86510e16192c3e184df08ca09f40144005934e00ec4d0893f003219ec4ce8093134a01340e4811913460cb43ed83c9006200141dc87b111461d840e1825109ea01dc13a805d03c60bec25d802703a218143294027804e17c42f986e711f6192c0c5877300b1009e25d81e3134a0cb44ce8445004e1acc025882304920e7410a81b080b316dc2df86d50e522f0c111824a809b00b44d282431a7e269c01d89a11a5200640068059134633bc3868cdb17921fcc5da830513321d6414d83dd0fa621144d380e70bca033460e8b450e92011c4eb87c715da09f4031804d002e17a447a8aa280b3267403c81df0cea00644cc871d134224fc01a8255114609c412884f501760bec18883750d7100b628b803b1342269c40c893f133a2694121802d13461f6c01888a309ea16fc25d884901b100b64d08819127e1bbc4ce89a5088a006433d8093001a2664066871d01ce109c4d1832d0f62094c12a8a2b00b2077c18e807907ee19d425d88a304e210f42ad84f500ce0bcc47a82fb0b7e1b64188885d0059016621387490976224c256846910b201d42ba404d87ba1d646dd89a5168a275c6b387c30fba031a01dc019134e19ec4ce8093001a0c0c026840104c6169444b831b06261d2425d805911de0614238821f0f161e0c0ab81f311f218042f287050be623ec22983b7029e0b3420f89a30076118412f87b1178101664ce805b134a01641298255022e268a02cccef001a2f244ce804d0b4a2d1434a83dd0fe600644d389a50486336c3e9870d108a0b6402d8d3f0cf630744cc8bb5008e1d6438e800713ae1f1c6b380ed15da094c12a8051175200bc50d89c304fa1d7c6954055934a08742248806809b12bc4d2899d0126100415f82c105760c4c02d825304aa228c5158a510c3e03cc4d181d500b202da00cc019133a08ac4d14019849a024c4ce804d180a359c624800d17920e145da830513321d6414d83dd0056035c3468c1d19de0cdc02a870d00d6268469482db13461ec4121825304aa336c13e855314562bb45a287130a2e275c69f8b6d0e4e00640318a1b07e6351c039808d066a0434139800b092a2a7a046cda9011901ce50086291aa603bc6aa406b801a01544ce8093070a266428e804d0f62094c12a8553145612ec389828305da025c5c380db0d050156624899d01260e145da8305001a2f244cc875905361a341ee802b066e33bc0268567180a071c6b389a50e1a0154694806b1a7e090c2228cdb04fa2bb4031825304aa154c5158b450372275c0f08727143600bc1a082730a7600f405a89a307720f5c208406b80aa268449f899d01260e144cc87b109de13dc54484950d5101564d28c49133a024c1c28bb5060a00345e489990eb20a6c34683dd00560cdc677804d0ace30140e381cd1ace01544d2899d012601342b381c7039a094c12a8a2b0372268c196844508020d0c18982bb01e602da02acd3f0486021c200826300b60b6401e8cdb168a0c6c4518aed13ae02740b880f3068a1c9c50d802f085a0cac4f583b9013211b2026c24d133a024c1c289990256046c026851d01da268416d88a304a2148c123404d825604b44ce890501da030412988a3145613d44d180af134a13644ce8c0509ea34a46248093070a2ed4182800d179226643ac829b0d1a0f740158337048609f469f8055134224fc66d8dbb0e1a33bc6b380d7183a2d144eb804d16da006450d8d4707e621bc017810d0b7e36a408e807300d62dac25e8dcd1472280431480ef1aa502be05780ba81df0b743f188750f2503064ce8093070a266407689a1127e12ec095811b10321bbc3d888a30ab613d42df885d10c221240db80c1089e0d2421340ed8256016c45140af815e06fa02fc05b07cd013669f89c304ba0b8416e8d470a6e017a017c0ed13490056477899d0ce61d444ce89570b8e24ac20480150269004e694857d00262682014c7df005d004e0268b67002600a4390870280a72534029408199de2bb4534808081db36ec06340eb80420d9423d40e38c9e) (ReplayFast.packedGroup 6 0x33bc6248cdb001a2f24002873901260e1460d824f09a621143de8177023207243d08009176e268c60283b3003e00ac0058a09100a00cc5098d6700e1002e00b8d29000e26941218c4901260e140068bc91346002460283b3003e00ac13e8cdb19de2bb44d084d9134e2edc38680050e72306c12784d3108a36ec0058d3f00c6359c6d4802f0102286c50989c3003a00ca008c70d04fa336c6778aed1792093c269884500c61a544eb898f0146284c50d8a6907e601fc0098b671aa635541708d4710f620dc5b6801080170cb400381190f621f6c04987bd02ee0e1400281c90f422564136800a802f00244d38093000e1ef40bb8385000a046400681c90f42005c12f85bb100a25ec399844b00f6098c4d183c90fb612ec176863f08e2208c10f8834802f0c0c4d1841d000e04641e489a5065a0ee404987b1000a07243d084bb05da112421384fb097d002604980070f7a05dc0028119001a07243d08017134200242da86c7055217fc03e40098f6200244d38017134224fc6948007134a090c3868cef1892336c0068bc9000a1ce404983851836093c26988450f7a05dc08c81c90f42268c3ed832d180a29dc1d98d67084e007c0158aed04fa002c69f8063005e286c4e185e90c9e12cc24f84d10aca1faa005c427103210f438b800b0966034415c82b701421e5a004c00d0126001400389a5070a1ef40bb800918922f245a280a7003e00ac34a82430e1a33bc66d87391836093c26988451b76268c26c8d67180a263c5098da9010100264d3895904da00243d840178126001c0028119001a07243d080190b76005a00cc303083a001c04987b1134e00141c287bd02ee04640e487a109760bb44d187db135a109c3fc8019127a2a2a00bc4bb09061f6c4d140138e1a119413e89c30165002606e87db1345001e002800d133210244d2876f002e268412189a5000e2664002800d0012033c2f28341127e006c3d880130256228c12880090366024c00382731332001438e87430cda00d44d180010a9a091c48b85c10b661b5c021876a8027004c44180ac803719b453b4017934a001c21c82730682094c12a873b134500264d280090edd00460398abd140100264d28007001209cc0028673134204341a0875100161ec2004c007134a094c12a83231345001e4cc8005001a1024121800d1332004400389a1134a001400480cf0bca268c1968013110613ac3d880ac8027004c4cc40078012269c0028017001a2f245da830513321d6414d8663010e2d144eb8045000a1ce44d28011134e002412187b1000e2f245da89d7060a26643ac829b180a1e72003c295000e024c4cc8009010e00d418187b104c610044d28005001a033c4d3867312b2006c4c182b10576268c0cc82a305f60184451825702ae06d40658121100d001e69f82d91ace1c346778cdb01521f4c4228aed00a200bc50d89c304fa34ac00385e50e8612ec32880e7127e1794339806f10fa20cc024401792d610ba009c4790f3202fa008c00500121d0c4d389990256241400989a1127e005c1de82531112228c008825105f601a401a86b8802f269c4cc8009048600340028743002626840738d290e1a336c6b380cf0bca2f245da83050eb20a6c054866319de1ce45a2803513ae01143e98845003634fc00b864b1586170447a80c508ca00bc50d89c304fa0a54602879c802f003400289a70012266406782430e86004c4d089a3003634fc3868cef19b62f245da83050eb20a6c0548663168a275c02287d3108a039c49f8d291ace179439c8ab9002e11940178a1b138609f414a8c050f39006e4c187070035004e04981b30256100444b88a3097614942424009800a00344cc8409001a2f245da89990eb20024182829b0152312401583cd066e33bc0028739012626946dd89a309b200941218cdb0e1a2bb46b38027010e094c12a8553180a306c4c78a1314d236a400940279ace31240068bc9176a26643ac8009005633bc4d189a50486336c576870d09b236ec182829b01520f3419b8b4513ae00c4014800d17922ed45a289d7000a1d446b38c4913321d64004802b19de268c4d2832d0486336c57684d91b760c1414d80a9079a0cdc4d386730126098c17687b100163014052802d004d00c660280a514d236a4009402d8ce62564427850709aa022c2134029800a26644d386c90052001427d809313ca1002014c9a109da2a32012c999000a269c3398905048600a44d0893f005a02ec3d8888914ee00944d08999015a109c24f8390805b00344cc8b450052359c6248bc9176a1d64004802b19de26944d1824319b62bb438684d91b760c1414d80a9079a0cdc0168a691b52004a016cbc9176a275c624830513321d6414d8c05014900a66b38c49001a2f245da89990eb200240158cef134a268c1218cdb15da1c34482811b09b20cb46dd8305053602a41e68337000a269c33987390126017c043840118361ec45a288970ea212ec04480470ca2002c5098a690f76024401484bb0ea21c344d386730d9219a400c806d1226032405e4029884e135442780279b52030a00cc4bb0ea219cc364865d14fa13ec1d5851f12a6014a004c3050536198c60285d6800b26740028175005207240498119038607840ea80090032268c18583350792094c12a83b9045609cc21f878d00ae1ed44d0803d004e)) (q (ReplayFast.packedGroup 5 0x3c4d389a3045600e45cc897a801f0014000800d0812001c08c809303921e8400488ef09761b1c17a800b0b8e18fc0fb825f12ae268c0d683c900321b9c411879f05f61ea2004c001000a001c08c89a307920024121800f134e0cd401c8227010a1ec41dc8afb0cda26844da8b991106013c07586e9004201043608490801f002400286730126001c0e4811904a6095414880010f62255c3d085c702d603e404b40099346003400088ef000a171c003811905ea004c00389a3000a000400684090a2e002469489a11a7e2f245a28bb713ae171c08c809303921e8447780a70d2a0bd41e4873900460b6c2138d67048600440068001000e268c00284090a2e024c1218023084e00244d085c7023207243d088ef097618fc17a800b0792094c19687b10772095427982ef0d020e1c44a800f01aa197c08f85e1004200544c68689064208ec01f40119b721ec4340816902f2011409b8c0501be1e74451829504a223ec6248385044e306c0084013934e08ac01c822701361ec45cc85f1063e109c05887f0801705dc37d83728013003425d800500020bd447780070232024c0e487a105da1ec42388729170e025c0058783135213ec29280ff070a02e2000c9a50ede003425d89a5000e0464009834113460f241dc83d707be1ec43ed80390616005c4d08009000a024c0e487a1000204345ce88fb04e6015c210803d0c822b0c25b81c50c0e01040754017934a004c4d180390bb5004e0028009000e0464006809303921e8400980171342268c3ed801981d2034c25d8ab303ee1b9c2054017801200140068013000e269408c809303921e84181801713461f6c1968255050a16942dd84bb156612d43f087050be2098423882110b71005e0038009001a001400985bb019e097c4d28119012607243d089a307921f6c3d88303012612ec31f826305da019441187eb0ffa08d2009c9a513460cb4003811904860f243d88017001a1f6c00c842713b209541dc8253002626844d38009000a024c0e487a109761fc410f800f0036179423c81d10496182430382188037008419088830579006600389a513460cb412a811907920ee412187b104a6269c00989a1127e0014004866d012607243d086c900360a4400e89a109da269c49f871d01ce006405584b90b661814305860d0c96263455c864d0ff21d4a00ec02106421c7c2c982010c720d64325816d0339006e00481d30009006638e81d10c0a02aa00bc9a70026268449f800710321bbc4d187db0f620372009c009000e001408c809303921e8418185250f62268c3ed841d001712ec17686851359002600380930f7a00e400382430e1a) (ReplayFast.packedGroup 0 0x99b0006093400280090002001c08c800d012607243d082f50016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000008000a000000004000800088008000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000008000a000000004000800088008000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000008000a000000004000800088008000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 75, 87, 91, 107, 122, 157, 159, 175, 205, 207, 218, 228, 234] 0x4100400a00000008000a000000004000800088008000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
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

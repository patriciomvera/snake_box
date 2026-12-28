import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1141f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xce595242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f636c5d89b)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc6d8623e)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623c45883) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ea1b)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140850))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xca58d240)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba56d236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd95ab248)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x1da2f45682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x122894)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1de39c578a7)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35462855)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc8589310)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea35469895)) (.fork (leaf 0xee1cc33857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e195) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb4561234)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623445883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744d88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x121812)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1131ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x1da2b45282d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc05792f0)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b857)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xcf597242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1662ac51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5582f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1922a444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43a86d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12581a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11e88c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd159b244)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x120890)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f478881)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227448821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11f88e)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb5563234)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1111f7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcd593242)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45582d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xced96242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xee19c2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758723e)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6d66234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x15626c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4346)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e899) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10f1fb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744a815) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c63897)) (.fork (leaf 0x19226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c457831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13625c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x104a07) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbbd702de)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd9dac248)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x102175) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63897)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x120810)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11f80e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x121892)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4e01c)) (.fork (leaf 0x17a2b45588d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7506a)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239452865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10c15d) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x122814)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17e2dc578a7)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b869) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc7d8830e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141852))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x124818)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121fb)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11a804)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x128820))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12589a)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346284d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10d1fb)) (.fork (leaf 0x16e2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x17e2ec578ab)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e478881)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239471865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd8daa248)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc658523e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x10f18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2454a44a79d2e0fdc74c449d90aa2c3c429449590322cfc40b42a39dd60a8c776448d8c9a1c32245c64b150912260ea81fe890706040e0827488df1ad459686b688c7216c42e8a9488c31f7c542445f830a09d222ec18f04bd116e1e78ae707a111564268b3f1095114e53d876d08790fb61f68a8087cf0f9c57583e8887b29ec499859b0b9901b60368555150110de1e583d300be0fcc13243bb851e0eea218c44908961ad220ec6490d69106e09d8405868e0d0c13244038e620ffa200c84f1676214a1ffc85f10b209d21fec1db02fa07fa1fdc5d114f50fe624d84688783237c1e042f585ea0bdc12b43ed848622cc1e0c8e104e90ef62ea8a7a87770a2412b43b38aaa154453d80d9076304340878264875f289c23843ab893e11a21d4c87d10fe097a1d3c46905d30bc4177825684872a04457824311650b9e17482e704ad0e967868f1c857b0af46b643a3857a35aa1d0c2bd1ad10e6615e8d6687270af46b2411b823632121c8c11b19050e3608d8c808713046c63f437d823631f2158c2b118ed0dde1588c7486eb0ac4639436d856231c21b5c2b118dd0ace1598c5886cf0acc62b4359856631521abc2b318a50d3e1598c50867f002c6244311859e2fc2187c2cf17dd0c261678bec860b0b3c5f5430385762f3a163c2c7177d0c061638bbc85930b245d842d185922eba15bcba105a20adc5c942fd85a22e3a027ca77009d0bee48d8b41123d0a16142842085f31afc58786bc85c3190c35e42d784f21524442853c8597041453e42c39afe1f7c6c042bd9ac200046b1402994fa0404014810685732f1c5e482b58aa629fa159cc4d04f6313a158cc6b0c9e31b2157cc5b1596317208dcc7904fe31ea079cc39186e302c5628c0c8017002c6198c2280170b5c07982cf17e60b345f282cb17aa0b1c5e2811b05620acc15a82b9055e002c78d8f1916a9002e0058b62855f0abc5b842b9857a2dea15ac2b917110ace15a8b9885630ac45d4411b85862eda079c2cf059a0aec16382c9180e30245fa8bf717e22f845f18bd717a22efc5d880f3056e0acc5c88b93171a2e0408d8b7e81e72e845cd80f314f90b5e16782cd0576307460f8c0b181a0b546018bf117c62f3c5e38ab117910b566068c0b17ea2afc5fb42d185a22df413b8b7e85a30acc5c042cf97ce09f45f442cd85760b2c5e942bb859a0b3c15d82b705662e8c5d28b9d17222e4c5c68b81022e2dfa167c2c917650b361638bc085970b2c16482c317690b2e1638bc285932eac0018bac858f2ee413c8bba85870ac415d8ba685630ad41588b96856b0ae415a8b8685730af415c8b78857b0af41618f191e2e2d4a161c00b16c10af61578b6e85770ac415b8b9485630ad41588b84856b0ae415a8b7685730ae415d8f171e2a2d4215dc00b16bd0ae61578b6c856f0ac41598b8285630ad41588b74856b0ad415b8f151e262d3a15bc00b16b90ad61578b6a85670ac45b982b3056a3c447878b4a856b002c5ac42b3855e2d9a158c2b105663c4c7888b4c8567002c5ad42b196d20abe53b8b64801729cc5ab400980122c0c00542a580122c0400542a380122bfc005428380122bf4005428180122bec005400780122b8c0054005800a2a94003427f800a2a8c003427d800a2a840034003800a2a7c003400180022a74001427b80022a6c001427980022a64001427780022a5c001427594f229d4548426594ee29cc547425f94ea29e4546425794e629dc545425194b2002a126ca130015092e508800a848f1fdc00342458fe6001a121c7ef000d09063f58006847f1fa4003423d8fca001a11dc7b3000508de3d48002846b1e94005422b8f46002a0fac7a1001507c63cf800a83d71e7400541e98cc6001a0f2c661000d078e32f800683c3197400341c18cb6001a0dec659000d06e632b80068363195400341ad8ca6001a0d5c651000d0686314800283231894001418f8c46000a0c6c61f0005061e2c28006830b160c00341818b02001a0aec57f000d056e2be800682b315ec00341578af2001a0aac577000d054e2ba800682a315cc00341478a72000a0a2c5330005050e2978002828314ac001413f8a4a001a09bc521000d04ce28f800682631474003412f8a36001a096c519000d04ae28b800682531454003412789c6000a092c4dd0005048e26d800282371364001411789ae000a07fc00709aa001207ec00709a6001207dc00709a2001207cc007099e001207bc007099a001207ac00709960012078c00309920002077c003098e0002076c003098a0002075c00309860002074c00309820002073c4bb0011038e25c800881c312bc00440df89560022065c4610011030622f8008816f0ea4004409d874e0022046c3a50011022e13f8004811309f4002408784f60012042c2770009020e13a800480e3091c000406f848a0002031c243000101860ae800480bf056c002405d82b2001202dc13100010166046800480af02240024055810e0012028c063000101360308000808b017c000404180b60012015c059000900a602a8004804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc142b882b906020b4417e857e8a873af42258ebe873f0e7c53e43a7951212641d3453f950a1f4c29f453d800220143ec87b48a4705b4187452184f2150c29e43eb950a12641f5426d800209b209ac27b027204d228fc0470a26148a239ca8908fe11ca269ca8905be11fc239446d88da2a22140c27b09a5094e4e489cb0a42147a124c00104a609220bac28111da258a0a6c27b02ea053409a41df83aa077a179ca8905e60eaa1fcc3f91511105e20b8a868c0b0ce4575833a8c0716b437382d68c03015402c83368bff0cf455a83368bfb29fc37f8b150df917ee2398a88820b0414084408f84fa023a238c471151117e62348a888bef11cc54443e387c62a122fac6fb14fd17ce37c8a7e8be31bfc53f431986322a022f7c0010f690a0e1418a148bdb26f454245eb938a2a122f4c0050ff1179e4dd8a848bcb270c54244b7854a12da06ac0d514f517362e68a7a8b97172c53d45cf8b9e29ea2c3c27d0b0d178e45a8a808bc322c454045df800209222eec8b31501176e14089628bb309ec09a4317862e2a0218dc31b15010c861908a808bab09fc332406584f2019206cc0d914f503460688a7a81a7034c53d40d781ae29ea016c27700590fa61f48a84883f107c543441988322a1a2e9c27b0c5510862108a868ba30a9452f45c78dee29fa081c10314f904060808a7c86b311ac544430984f214f2164c359061231040798c4314fa308c6138c1105922fd40588bf686130c2461145c5925e166c17d45c185260a6412b45bf815a02a412b45bd94f61d9c2a883fa8b7729f41188047020112f665c86cb19750b6e16d84050645002600484bc820f041c53e44e784ee1ffc28784e685c31b0c17045b7883e2a1a2bfc57f173d0c261848c2a8903120477045b189023b7a15cc2b9179515c62b88bda8b572a043e38941115d16a653f854f0b4f29fc38f86fa8b4b342c3918d0c8b472a1c216844b083d168653f871d0c6e1bfa2cfce2311c638922c8c81f09f600f453d458f8dae07342c6c275000a09922c5cd47045e35122c4cd191a162b8468645859ba221846e940cf94f6034455d80ce889728142258a8487d709c41f545838892105a2afc3ff0abe09d22c0c0af0411105e20f8aed082d15561fc8a8887cb15442aa8a7b01b22aa406a434188a20594211433f89e22062117c22f14f90c3e10782008607083c10082d583ba076c12b42cf8c9a1ad2166c3e515090aee13b84e6856729fc37f8b250df50ac631a86f6855f191438e871082372214441825e821729f41658ab5021503761a28341152502e648e8b451231002e157858102360ac41638c6905660c3c181800b05760b341678c4918960b5406e8bf717ea30e461b8bc7179202e42d88a7a81bb2f3c5f1833f17ea30dc5eb80dd14f90cfe5f88bdf17de301460c8c23185d0c0e1818bff067e03cc60a430f867e03cc1878c191862002c625458182e6324a157cca5194616041578c948b030b1c632837707220d9e0b98c90858f0d9c2c0830918620b1c1878c1a8b03311c1848c2b18450c261638c17182a0b54164c2b717f50b1e15b830318010ade18485810b060b1c164857f056d160e15c8bcc8b0315c45ee457f9736144c5ce40079aa6001c6aa457d9b1a00146c7457b9b3620246ce457994fa39541cf8e528aef3acc2178eb489032a2476e84811db515d677e82a51dfd0c4678280091e0d0c3e1818c05062215c41668be086070c3c2ba82b9060515d62b88bde85732f1c53f8bc9057201b453d4173990e32240b98a86858736041618a8504e635fa2b9c64d0f0e1c522b8cbd701022f622b7cc37187218742b6c61704e915ae6e58ddf1bc237446e98dc515e236f22b3c803126613bc40c456584ea158613e826484db09b414982488abf1f04410455b890211ca2acc71f0e3a0ffa2abc001050e094c12445538dfa29fa29fc9d91389101e74b84071d3114ee29a873308c514e64568a808a6f1bd453f41ad8d6a06b435c45358e6a1ce41ff45339c46389426288f115010a165438447050902161998085067114c60d581bd0d6d14be2e98a7a8a5b10b41e5452b87e60fd413244338136027c12b4427884e10cc549452990e621e413a4527915e2a02292c47f08e9148e50186b48a43186430d8a948a3f273c4e589c9139a09d4309851d8c2a2a5228dce9713a23a6228cc3c1066a145e47788f304e914564908b21124510be2178a868a230fd409d83ce8a1b2a1c20f8aef0831142e11481610405141e542826b07e614161f58acd07c911b616f846c8a0325244a98a9489ff09ac1a8833489fb00141d844f38dd61ba4274c80104bd13963268a8489c70ffc40d44e18c8e10c226fccbf19a904260848a7c89bb2a1c22384ce89b722dc54044d98fba280c22a44d7950e112426744d5937e2cec4e144d38c6618aa268c417150d133e20b8a86899b3b1c1418ec889972b7410044c9844a1222263c7fd1241131671183491c49130e74b8e9913b2276c13a44c1821629f225fc2750f8222da082ca7d15660412040c08114f912ee6fa8e0a8973397c1408e6089673b9c25944b595ea11c2151c2a31de112ce1518eee863b0c7454044af9396272454a44ad88fe11ca22ec9c1150908ee11d845c83bf077c53f84ab8e3a1c5a236c47f08d91236372862a863f28cc246431d863a2b9c18f44a98d8a) (ReplayFast.packedGroup 6 0x207a3f1c71d0f091f862e9825e8fbf09bc28247d594fa08a408047d18e422a523e7ce1b1c5d019e03380648f9b08a40bc81fe8f97111c2104489844e12223e2c0c115251ee61ff82750fa221523dbc6991ce21ec43dace7f0f673a3c74f47b18c4e15e4151862906ce12cc1c843ef87de2a4a3d7c20f0a151eb60ea87a11632077a3d5c71f04e9199e333866b04bd1ea66758cfe8deb1bd454347a790362ccc40e47a58a9e22e20d5c1ab0bf91e8e38f85630e2504fe53d84f510361e3409f8b110a5d08160ff8ad1040913ae27582ba8f43190438e87148f3f07a40dc8714897f1f1c09bc819026e20821f6ca8107da0f042a784be8f3b0f0413a87c10bc51e6e543816d0f332a1c216850c8f2f2a043e38a230a4d1e4e22084228f2329ec49f84f90f1f29ec2a887750b99077e32081de890f289c2438a808c472a042a786228f1b04fc09b85ce82b7171c0ad85528b572a0451185aa8f170f142fb478983b2075c31947858c8a1c523c0c7650eff19a43af4777832e2b240ce476f950209641a183208ea3112c223884a8e97280c167474589de0aea39ec6730ce2097a39cc67508311cd60b482568e671ee43e685ee8e630e5404b836489ab1354542472d8cde19b412f472989e20aea393ca810a92288c31142818cda0a02311ca810f8e188a255c64509551c9613a83ff0fa6215238cc929126212ba385c55907fe1c1e31c85f28e0b25944b3825e8e071ef42f746ff9502153c2fa81870bb91bf638b8b2b0e2514f63dd853c8def259437b46fb939a273c13a46f98f7a14f215ac2b514f51bde3df853c8deb106456b8420814300c4050816300591bb613785de895b12b454446db8276066a364c05b0bf11b16544849f0bf21b060ec81d704ad1afe0dd81bf0809052e0a585d88327064c56781948d6706ec0df82648d6311fc23a46ad844a083c0b082088a0b1414542403980721aa60df81988d4300cc0bd802c87070e0c4a08a808c670a6c14e82568c4b38bc71884c51c2e37e47014623950224b4293428588560a12310ca7b01b22abc069461f80d60352308ce791d150e667368e4b0731183e7138e388c1b37fc709460b9bae37b2003c0071b8118266d68dc08af736b46e34393872615ea303cd111a49163e6888d2a8b17339c67d457d99ce34021b5c36b19a905ce0b98cb08aef3264658457582e632aa2b2cc9919550db618086251c510c0616186231c290b0e16186211c010b0e161861f1bdd0b0e161858b1bb10b0e003857d1b85001e161830106da001c6bb42c3858636ba180c4cd0602184469e44cd899a183c69344cd86fa1834689437d86fa182c67e437d86fa1824674437d86d6181c66b436b85b20df466042d982e60dac6564173869e05cc64d42d385b2219c43682d30ac912c636881c50b1d1236338896704f6192431a848c854b1ddc152893d13ea288452f423994a21dfa029c23900a51046258841084c712c413142b7856e18ca168c2b7184e0b442bb8c3e869f0adc1a785751851120626684808c57133431546278c4e18aa34fce951d491a767498ea48d373a5475146999d263a8a34bce731d091a567398e828d27390c1d146919c4238d2346ce1f1c691a2e7108e328cff387c71946799bea383233bcdf71c1519966e68de28cc7373c6f146619b9a379232fcdcf1bc919761c68db8857b34c415e465b9a660af232ccd091a39195e6838d1c8cab342468f465399ba33ca328ccdf19e9002e0058ccc8c7b002c6654633984e0d3a15bc633056e2ff2319cbf918250c4677a831087233bcc18843779dea3be21b3cef31df10b1e1638cb485fb0b1c659400b858e002c65b42c985fa3272163c63306ce0e441bb82c9058e319a319c2fd194118be17e8c9e86233bdc18842a39dd20a8a240ced9090118ae76b84808b633b542d846299da616c2266ceb10999189e75784cc8aff3ab42bf45799d5615fa2b8cea90ae10e8e72883a28743393c1d044b99c9a12e42bc8e58897312e473246259c22188e6fe86219bd6187e6ea858b9b7e15f61618daa871b35f41c643899af60e221bacd7906e915ee6ba836c8587001c2bd857d1ae60b0c6c1457d8afa36422bdc57b1b3d0af66a182bc86af35041ab43059a7e0c121c9cd3b0601001e3088393000e34e42c58d48800f001c6ab46119a46183e687860d99f2182e672860999a6181e65e837d99520dae0b98c96869f30f416841738aee05cc1be836b18be30ec1a7417382e6322a2bbcc250aeb2fe460742b9971a0ae21d2cb8b05710c461d283110aea3c0a188c3111e150e961d285770aea3c022bbc3111e1113362668ec50aee3aea266c4cd1d9d15fe2bf8ec30aee3ae22bfc4cd1d9915c62b88ec10aee3ada2b8c4cd1d950e8e1d185791cb90e8e25c8e6887430e842bc8e5a874312e47334399873215e472b43998972398a1c6c38d07320b0c6c543998afa36621c6c57b1b4d0e261c4838d058636221c6c57d1b2d0e262bd8da486eb0dd41c482c31b0d0e262be8d9486eb15ec6d1436d86da0dd41618d8486eb15f46c9436d8af6368215ec2bd06da162c6a8436d800e357a1abc3a306ae162c6a74357800e3572182c3a1060a162c6a64305800e356a180c3990602162c6a54301800e356217ec2fd071a0b24631837485fb05cc64742d185a20e241b6835718c10b460b98c8c8573))) (q (q (ReplayFast.packedGroup 6 0x26a65988536934f0b7c54088870b89269667b85a519fe34524d0c0b30c65267e2bc87b5922a1ed24cece9f0af125562ce89549233248c58e8918851b0a3454049978c86280c35b8b2f0d75168653f87750b41265636186410d79222e444888b04bd19ae4458569061100ce0bf800d051e00cc335487d885221f22c4cd1b0b1233dc67f452585be127c2924993840e2af40ff4871815600b2335c257086600b215dc50f0cd613b415d472f90e21cbc13a4991925e246a032c0a700c91cde68587371a19072e1078196838f071c0e58a9280cb01ec032498f8122024c12b495b87ee102c542826513b2256a4c6ce2f1d3e38fc74783a11317245473f49858ed227b42e843e9950a11241f449838b5e16b412f497b950209644b5497782022aec081497181ae17fa4b6c33915d20cda4b5ca8106422abc18d496980fe0ce2290ca81101e14824b1c767056b15442e6406d80da0ad24b0c00304c9257e001835104c9257643a810892b7000c13a47db8fb617ba4acc94d09b1255e2cd89559266246a4a8c935125a0c624a7c22f0e29114e53d84f908a520b62cd882d14f51dae53d876b006e034a4a5c13d033125163b2876b032d0b2e1658055020100a649e8029010a099204cc09914f925064108137048a09d249eca7d021a01dc0834939814622823c9c4250f250eae54481d5075524de65c8cbb038a0734132492b80fe0cca02ec19500ba065a494c7fd12662472166c64f0c9a0b3243ac11102262a4a431c08b04c911ae544847f08d51ede0b58194869f03cc1a788cb18410c5e540831715e60c622bac27f04e90e961d2887486d7150c6538a7b10c630342ba84df11ca0daa1c1c3a5070639ac6f08df31bb61eda3f8c3a50fe11ec61d287b08d270e0c34943999cd60e0c1cc4571874a15c225cc383097118be2a1862e87270fc41c9437587e20dd21c4c3f1071119761f8865c85fb150c17e42c98a860b220b9c2b90a8605ca163c543058d0b0e15c83f10a860b0c70940078572150c1f8800686fb150c15c837c86030ae41f885430601249615c85430ae913362a182b90999247e2a182b906d50b662a182b905b10d3e2a182b9069d03ce2a182b901e5194e00586528ca3002c3284627874a189a240c3a5090118ae1d2862a8aff0e942bf4579874a15e234bce6b0d2d1a56735869487430e0c1d043a3870639141d149179cd639ba48ace6b1ce11f262c9859704bd09763e4825d1501244e53d810f006e0362488c26f066524260ca802b033523fe0b68a868e7705f40bf82568e6f1cec39b827491fb29fc36e871f0565118654282750df61f4c22e4273841e05b40ca40d784e6118206ac0d7154e0352148c7d9052123ee2f08b330bb923e653e8097020d0b4e6e882d31ba522de543845102f6133a146c92f116d01b60368a7e850f0a1c146825691ef2a046fd84c510d123d64978599123523c621a816d083123b66e28da91b6123a66d4860891cf0a8c31484b311cd1c3e3878b310e191fbe3fd87ff04bd1b8e3718a7e8c7b1d9453f400b8a8618f400581c3194d002e17e800a8a87316c09e8c5c874b150c54342b98572218c53d84fb07490fc61f887ef15010e0e7248e470706251c53d48e79df60c423cec79d15011fd604a82290fe9239625e8c9487c72a14138844707c5238e32086d10d7923660b588be91ab2a042a788f30a71233e544849909591ebe1bc838115251b6e0dd86da811b027404683388edf02543d7431d863a1dbc13248cd84d60d0c2ff48cb9872045461b424184821792464c36f06c9231605280a31235230e02488be918328dc2fb48bf806200b245ec93506de248245dca810f9222de2a88526916b22c458887069167207c41084fb085e0652383ca7f0e3a1c1a458ca7f0e3a18e42a948af8ef6058410141c18b8e07042fa4073806a00b2033c07300cd090612085e6915b1244451c47708e92286107816d0405227e543816d113b10b420c48958d86190417c47e787fe1f9a3dbcdf11c12386c3db488d87fe09d43e18820833b016c0ce47e58fca2082440c44b109d1fe642f87f890ff126c23a487d884a2a4a43cc52b079d21d6748869f0f6221ce74f8ea1094e3a1c74643e7950a05241fa83e690e3342c3958d0c90df29fc38f854f056d1dc653f87710e3617f2435c485096d21a670182d19c2e38aa15bca7f0be62c8c2fa40f3856e03cc1684863874a00f415c48619b623712429c16110850c76540806b068e0c720e1ccb9038632ea425ce2306aa3892421c2650d6620fe01b8776907b39ec746483b94fa01fc080426195021f24539826090730d9c1c8412d859e1934096483799721b5c65d483599c633aa0f1c6410e2a078c35e483382aa09d2416c10f14f9205e407871690270094408c3b102111cbe685872f1a19145e71185171c49203e0ab81510bb90a5e1d88a7c82bb136c0ae852685231eec2f741d3852e0a4412b41d183a2074c12b480b843e080a402c84f167221423fcc4f713ee1e9a3fbc63104bd1fd6107816104051fce65c86d119751fc65428e89094e1a647478e9f0f611fbe6b7825d1ae10e0e72383831c910fc66b787c91ae10fbe1f883ee8fdb342c39b8d0c8fd70ec4069412d825a1af23f4c39514f91ede34886250d2638fc34a83a10f6d1f4638d87d08fbf1f7c54247e784ea157c3e087e59612) (ReplayFast.packedGroup 6 0x120a3d5c71d0f55176609c85d8958b17d42fe848714751f1609e85c681bf0f3c3e283cb01be0f3a473cabb0c56239a561cd1719c6162a560c09514f92afe2c5858f8b1e0c1255ec03b027210ec0ca49bb937636f255dcabb150a3b8c51a8ee495773b8c2528ee48ca32ad466d86509573152c379cab7077b0fec58383bc89071bcc2de85cd0262120a276c4ed0fed2ade2e384830be9052e09c814a95172a043e08a8a956b333c3718cd095672a1c21a86f495632a2423f82e506b12abe54482ed093e17e2556ca8905ca11aa538c93f14e12aae4c58e8e95532a2424f846c8e6b05c439a4aa58c122a8e3038392900f089c4e882048577166440382ba95431f4c4284a9f951e24dc4df89ca953b089c05782049537089c0b6820f012a082254cc6b3152f04ec0cc4a91951e29f461188cb05b129de53b8a8f97ea2fdc0588a7c951b245c6e44a8b950224fc2a88538950711fc2358adf0bed29e63ab8d208dcf1b94373825e8bc32a0429c8b450bc129de0798c2294eb2a0449684da94e71b8c1ac4a7189de207a39fc2190e7e1962537c17102d20bd2531c07714c51ede01887b68aeb0d44477857494db00f401d881e8e8b143c3a247b594f6043c3da44a3894624aa3a2c5990e8929ae06b885094d325540578a7c94cf377c2b58dd11ba621b46d888670e6e29961828d151a51298e1aa860494c30ccc579833494bf23dc4e24a5d880a233419c807704c9296e09e819493fb169c4fe414f829e04d2182c91506090e4e48a839286af24541ab465b922a196a15ec9150579001e48a800694b311fc1e9427184e212723f5ca7b00ba1faa2bac57504c92206223888094af09a42ef433786720cdc1cf80d710a902b67438a8509723a3c1d2869f1cf61ec473b851b1d3d00b60568047005929560578a7c839b00dc0e681ca94a711f425b47b594f600dc31042e385c6221c54044f3900613ca02bc33d00ae0cca268c4010a121c9214ac29508a2134233bcdb11b9615ac32f8df30cee381c33f8e1b0d2638bc34c89e30f6a1ec2528c59f1c1d20d668c85890b4a20d24a7ca7f0ab217f2245c4990915132e10184cb129d291e4258517000614aa522c3ff0abe13dc3d349df8a12277a521ca87086a05b420c486d9ba221b46e945e7950a179c5a485ec948324b43fe8514947f3a1c1ed8e88907324547438a850afa345469483051b6237146ed8df11c06385c71589c509723a3c34f858b0c0e0e4c304860b0c1a183c73e8e8d1d4215e424082a3107212cc2d885710c233a6c74e851b1cee184251ece971d32276c50b47cb950e1f2c56984dc947704f41e546c7925a131a35cc5090d8e1ae202fc05f07a528e647f850c946f2a1c21a816d0a19131e4a684c68a5337442948dd2945b18dc38e86c30ba928ae32585d2944f01fc1ca8332944b2a244d88a7f090e11fc14646198c261864261471194521c8438849159a6e086469a42c7922a0b1c50e8cae858f0b1c6634a1d997232ec56d8ca6943337a46f382e3110e2a0250bce970ea63a6250ac5970e89051e0a3819104bd0d961b2837306d22a4a509c17111850c262a3830894232a543908a0f943617d2506c0af14f928260bc82088d131a1434485c6940b0b542ec4a01992a15dc6618cc50386329c2b244cb8996080a4c8c11b132127fe16f89b513222a024fec1c104e927e651a84990bcd17be3dd811b0bdd27de16f80dd06751c2e7158e2d0b3e383c306465984022b0410346558cb219546858d0d1a062b8467b469788fe17ea1a7c1ff13260d3a0acc5cf02b21732015c3cf03360654015852a8d2b1c2c53f43a387461a5a1bac3a30d290c16182837485fb0bf46634915858e332234bc9150d2d12e648a8e80871b12e47138e3c87130e241f8838d1b7527761c48db6922f0e246da44b98972245a1d0ce41074102d605980b4934f02c453e477b816229f210cca7f0ef6086453d495b816229f23d6c6e30f591bfe37f8a7e8b3b24fc2ce48fb93ba29fa478c2ed134d1dae3b3876a9187024c461442194161082148c7fb052123664788a86916b22d453f48af8ece22ba0b5c7670ef605ac101453d910614f237cc9650df11a8614786a082c7011c0b14753881a256a2aec2dd04aa09b22abc8fb1501027e04f88d88a831b842a0855d06110bae175826f0aad19b637286310cda174a37bc8830ded0a161428a8682df1b8c0b7875303fd15de31785768c3f187c53d49f3845e089c387410394fa042456081028b3b15442ce49ef89ea207a2cec7c7144622e2052c9210a2a080c2ce80a514f5279e54383bb13cb10ac20c49e39c7e0e8205ac0b504ad278631a85d2927724ec2ed49df8d8e1aea2e8ca210ba12776316871d0be121fe0ea887e935329fc4d485c693a3029c0558256917f29f40838aad02111a4e349869482c7024c0b188be939b146c54249cb85b2247c26f81c3194d271e71589c5922e38ec25c49c3823229f24e0ca7b07f62c1429749bf987230dc08c8a7c936726d417d892d136526f625384c3150926ee6e88af11ba5183e3078398936b221c16f8a8093670b7c54044e9900613a24d8ca8906b22bdc23849af822a185c53d466b8e262c9c3884487890e29fa1a7c95514f5026604c859d17ee03cc611409994f6303404c8bf7069d15162ca85450dc219aa4d5c16702d6095a06ac0d514f5)) (q (ReplayFast.packedGroup 6 0x2b6c7038e1b0d221a4c5b58d291d2e3a6418289db081a36c44af8dc51c5e376c4f1886880530ccc01480d704fe0ffc4284bb7887211ec5db4bb9845208225dbc373042e12da06fc1110226037c1d84bb5898639dc5ae4b618f82216440f411f986e047c5b04bb3890e11fc5654bb1946a2eb25d7c58516d528465088a7e975b2a2417685f89757132c10c85f497432e841c945619d2e3a64261840d08161582502c72515ea213a055c0ab13a204e45024ba98a1619640ed89d092ef25dc53e415f961a0e620a5c15f02952e9e54482ed0d892e9654481d50bf111861cf87d481f303fc07c80fd08c121a60568ae310d227125d1c40b07a528ee02280d093af12e4747424b9d2e3a644eb824b1529278610582088ba7192c2e989e114752e865bb8606973f08644d44b8d89be0e625a9c6df16a52a7e54f860b173d19de6058c95171a137c0028676973f3a1c7078a190c1a0e84056898b071a3a3c425869f142e3a7c3d84a9f9ba2374c4368a9e973b048c2e64b9b94fe1b842ca89fd026304c42e640df8276037a187c433061d2e66051830e972f37145c34b29965229f25cac9170a852e4e7118e25069b0d341a9c35315252da66de858516d10fd61eb83d507ea0cf25c8ce2f1c06278c70b83a3138e0fc25c7cd2d06ad15d61aa85749223126412b82e9122102d66618adc816702cc05a82870dd92e366058a7b192a137c1b687f30add2dfe1788b7e971701dc1aa8334971312c465d4b879bb62b8a5c2ca7d10860ec457842fb925a260c17d4b83807a00ec40c4b818b2a264216bc6e105ad071e7118e25161a0d4c1a681c696ff01ec19947a7927e1e9a5becd29060a36c25bdcb5b1d31191632289cf0c721c742ea4b7993c62d725bbc4df0b152dd61ca8a7c8b63388c712884b0ae912ce2d884b2954b2a94305457591e615d25b9c93f07fe09d43e088b296e3162c5514b6f9bb62b8c7014b6d997232ec49b827d16012dae7078d03106a34b41ab891719fe34543318dc91a52377c1828adb1b6219e45b4cdc507052b0e6768ac296cf1a64586898d0f6120ce4198a84958733dc4d28cff15852d9673d8e17138d2d8e694830490c7137c6768cfe867b0cf402b886291cf278c34c898b1d1e3a7c2bc88e696c3048454940e18922038419e470b992a38ac385884b1616182c49b8609099b13341c940a9815201ec0804b5f87422d7634c898b0f671ecc3d84b5b8816103413247a787fe1e9a5acc4f510352ce61e087b904ea0ffc59c87c10bd12d5e3c3889496ab0bbc3764a199c0a385c3858a191c552d4e32589e095e301dc45f46a1808e024c35045358bea17cc10c8af08297075c0a544038a6a100a5a8ca850c8a276c2f64b4f8c6e17f25a6c46705d2016c1e549cb9396095a4bbc07f12ed2d2e289810a9693121c41c835902720bd25a3ca2114362a525a1c72904bd205e38f8816967f18243054b3d8f761f6a11ec23f047a136a59dc6df0dc2097a59bc8e10aad2cce4bb8a7c86032a241728a8285730ae41808e0f0b3e183a598c2ed06e21cc2597c6470ba51f161e983cf090e1f12057c0af0f992cb61cf84008a731f1c29c43098dd60c22592cb2514fd27fe17689fe965321d40854b2594462c8e31d89a8963f02bc2444b1d8b36122453e4b0596562c12583cca7160d04c609883fa835f06bc0804b1b8aa20ac651182b0962f08645624b13951212643768b1185aa17e2587c92f0b990c262b48308960f24945834ad38aa22b4a586c84b04ca2c2e71183511c4920ce0f18573048220cc3864b0789be23941b64b0581f203f44ca495f9c463894425895f0a2d2c0e07b80fb13292c0636886d704e9265654286fb0bd613543e9864504e9238e32284d48f4f1e9c27a855e9147238c4ca819a8a5f270429784fb0329124e24988a295ff17cc00187aa8437082c10d820695fb0bbc4e88a7c95f7388c1a68e2495eb13d409585ca95e727544eb8a9495e304f40cd45038a06097a576c59909de1732268c3ff09a12bae12f87bb14492ba623d84b695cf288c45a45218aa224fc2ca86e1110a14842e687a1048613d413a4abb890e0ebc1ea83d2956b1b5c0cb4a9f90ce09d210ec20b043a080a547c87b129a2482405c20b1015123e5448477091e17da50cc4c51bf1219638f871d0fa2219413a413382661ada4e5c2e904d918465428e871d1a1842314c629096511c65448477092611c248ac47708f62a4a41cc48714460f2a3f8c6d90505013e289804e8cef2ad454f454394322aec33b40ad957602b21f8cabb09721fc21cccabb143220e21b6cab5151e272a15cca19151e2ad448a839907e20ae42a1836d1c710e9655d83a48707286455d838286d72a3c55a836a95cb2aec3f847b195761ec2305ca190c1519e650c86788977286425d4173951e05ca161ca19151e2ad448a82c2800f2a3c55a800686fb2a3c55a837c8603286455a8a8f122a0c02492ca8f124913365478ab50999247e5478ab5123d0b6654782d881e72a3c07944df956a137a329cab50ca5002e55a800b19ba33d2151cabb054512ce55d84b295c728646f84ae1956a336a56ecab519b12b6e50c8df295ab24fc27d85cc95a724fc3cb4ad1825613d42eb4ac585662b12567ca8908ee12442fb453b87a60f542fb44038a76100c2314acd951217dc56f83589597090c55b4ac78486) (ReplayFast.packedGroup 6 0x18d46d48a7b14fe0e4c71185510b3a33842c28dbd1506308c67b89a50cee16942dc858b16c61bdc5518db115da1824570860b0d16381470e8e2f13c60e8c3eb8e0f028e27145fd4635898e2484707839f05be126433f8605184617fc03f867707be33dc4d285a50b162d8c5518db115da1824570860b1c36051c71789c513c60e8c76883f08afb19dc542857d0df22b245b189dd1b92377c33c8035098e2484707839f05be19fc4b48cf70b4a162c5518db31b8a2e1c5708e1b1c5e278c1d182d7043219640ee81db077636a4304860b028e271476880ac85af29ec53f8551125a2a6c2e683bd09ea06145428a7f144619344d486390c6a09d412f87d305ae1b842f38709158925a624f8968806b2a1453f8551144620242cc85950e0a16e4144803497f73b441f847d794fe288c470894d0fae21541ff86950c7210244d445b98aa2288c49687c70b32165412f86350dbe0ac42f985b90ab2207a5cdc4a517352fe64e88a7c97ef06a4107819697eb0b54107820897e71b743d585fc97e315443b389a897df15f45644bed91621c1c10c806d019d2a9639e8aa504bd0fe60ec83f8954b143c3c382ce812329f40488aa491a72a1449e8a330c9a234c2f34beb8dba1eac3804865825a20ca3f8c6dd13fa26a41598b05129621943e889730fe12ad63b3855114461b7456582df119d00d6542816d086a1dec2cc859514fa097c58286350dbe192c4d485f304321eac10082030a16142416a822f0d6e00d455a47bf925e1544511816d0ef616642ca8201043226a431a825f0f7e1bdc2938a8505be12642fc43918c9a09021b3c36707212fa6542864d179d2c165428b0501f105ae117816a97cf190c2f64be58e2e2c643d04be3934a2d8a5f0c6cd0d9e2a525efca7b127e13bc4b14bdd87ba17e258dca7f0dca1d9c58d4bb9841e05845dc4b8988fa2e225edc5090d692f66079856497af37245eacddf15b925de1768b90896739f47468ea10af212041b384b307210dc66e48ddf0cf219fc4bb40d180760dc40684bd385aa16025c8c4990bf12dc616a820492ef371456e8b871c362e422b8ca7f19c216945b844b3896615c474d84a68573183415c89770c1d2d4e2468b528b570364069862100da16aa5e8c94d14812a9603d810886fb329c07a88370a520df45524bcf950a28cc3ee85e6979b01741d94bbb86720cec51a8b9b81ae179a5c4ca7b061a0c5423c887501a92d4e37b8982963b387471741c99972072465d4aed8af616145c34adb8dce13d455b4437821a0444087843694eb24b453a85e3962a178a184c59306112b1e5c48cb88ddf083c53d465b99722c0465d45ef95021bbc563414d83b60532078c80101e217ba077c0e901dd00ce008800f00650e2632d8388857b0af41c4465d8cb619721bbc2bd0cb90a8e151837686cf0a8c1b3467995b619e2570cadb1c112b7656d8e0685fb0bf457042c7858e2b821abcd2f06ad2b566628adc894b129451a8a8494d32e6c53d452f8a5e29ea379c6f314f5120e37784828a3b147474b4535856e14d24b6c7fd14d10cde4b683368d2f1a5c5444ad397762a02059c0b3150102a60548a7c95372bb453d4a838ef62c7250cc1d515351df656a8a7a8e8b2a0c544473f90061d1214ac295150d0a7e404829e8dd708643be45d18ef21742374c96716a515a65698a8088131b8c39f43bd877a29ea140c6e912ce192c1404147943223da093c127028d037e088811310ea037c48a840907990c7e53e887511f1099e37585690f0e0c7a0e9ca7d072e025c0ec81d703a6095c2ef82bf04ce2f2e06f810483631d9c53f41ab836206aa473ce1b11cd2bce5798e98979329ec49f896309de1b9a5dace87150a1bec5da4b7b873e0402158c2b114fd250e5bd8e9691cf1a4c71788e68ba3250c2e8493d94661e1c49e4bc78f0e1b743af4bc59a2a163a28ece99098618644ea851c978300145e04bc39312171a17ac27b05ea17e24b1c96314f52f064ec840e96f338bc5bc4bbf8b2a166412f4bbd8ac623725c0c47f1361215e42f850910ad1ece34c87b296cb0f042ce42e7951211fc56682e707952be611381d504090b9e09c82e6953b075454e493d8c9a1c3a168c2d107410ed60db81b5021500fe53e83b103e60b5449e810b007e09921d6c3ad076a2a9e0cd8aa7033128065008adc95c7377457143f587ae0fd42ff800313fa1f0447788b88c0f29ec01d820f01a50fbe1f78606886f044c21b4abd841e059c55e4437922a10da564c5a51a290d4e0ab88b8816f02dc1a949778fe620dc28b4651841e058428388428c0f24541e6439395a62be42ce42879872047461b4135826a04e41ec83ce81671f044778a7480e70bb424c85f903b60774059828700e62c4a003ce77192a0b24163865115c233bc32a82bd1a0634646968357071227746e4865f1bbe2b6c33c8e071c361a443498c0b01e6329c2b286770b16181c1c98db31b8a376c5718e030c4a385c4f1898b074a39ec4e28a191c56182c4258b0b0c1224dc6d48007087630e461b8511023a2c32077c0ef17010b4e707895f05a638bc6ed89e315c6262c7018b6507490f361e98ac90799249e4938949124500a653e807f12ee144c0144bbb8a9e23cc2ab4869890e11fc29343058cca12ec67b8d030b4a346473b8e87150a383c67589a51a5e0d5c48b8dc91bbe)))) (q (q (ReplayFast.packedGroup 6 0x2d543988373083202dc21785ff128209ac13f803f12ed094653e844b068a0bb43e3892d14462a14326848d072a1be455282510e4d0d16542864d146624f446d85e6862b288c3e388b90b3a01b45c480d506460d1443a430d842e294a11ec44711021274284823d04e90bfe2ba833885731ff4496894d10ca0716320871d17c9057e065823f150e05b45cc81dd03b618cc44f40cb950e112c4968a7f038a032c0af8a85091a193451187c705720b7c37c8a41154a0e7c12842b994fe071454280cb091a2a1c22587270df22a92128c5490c0622e404083491775057e27988d30a29032e0e28a7f047e24b40af87fd14fa2a1c2258be905be083c0b68a850c9a288c3e380950cb2228437181dd03b608bc07380cb15de0942065c89f08260eec15c8133094a17dc18a8307061a11e423e85ff00de0c0c018819701b6032c43a415f9a422a1c0e28e3714fe16945118ce119ee08fc64a82c9194e32bc496844b1bf215a43cb862314ee159456a8ceb134a2d8c5f48e0f0f3629f42c28c9505920b1c6778d031a3234845c789dd1b7a37246ef8add0016195c1c486630976386c34887fd194e32bc53b856515aa33ac036820f02da3a9c49687c71196025432c891303ba076c44f8413077636a46d88dc5170e18944f183a302be09fc3f98b0d1719057e1ff8a6d184601741b5815e826708bc542864d0f42179c38a84d107fe1f4c420881f02661eaa15cc54f0e3e0d4c38b4251841e05b4461865903ba076c4e541c594fe2a1c225816d038a0f7c1ee86f904a212345208bd1073e2a9439382ff0c050946543844b14fe111c11f816d038a29f41ee83df088a10fc51187c704a21efc20982c284a329f44968a7f0f2e01b451186230f8e29d42b4823f041e2a1c223816d038a0f741ef87fd0896196404a86e303b62284489822f11be227c2098251073e24140188a6d05d2217c15c42ff81022982161c20f0cb20254450880b045e237c16f85ff01ba0bfc52942b98aea17fa128c22f0c9a29fc49184d10c721c744e788b10f42175412889b9145228bc36684630939071654384471b7a29fc67b8c950592338411f8ca7195e07147538c2301e6159456a8ceb134a10b420c82b90832111421f82df093229f456082c317a212645208a7d073e1ff453f892d072618142fc807b15921722161cb890bed0ae62c285a5192a0b241638cef1a063464005865706ae0e243328a7d1196308c5e88e0f125a37e42b4879709760dac036858b0b1e27746e48ddf15ba386c34882b91b52083c55a42b98ad230346fc8a7d1196308c5e88e0f0b0a38dc2d28ca71b6237145c38e030c4a385c4f1870b0746271476883f0838b3a2454384471c6e08fc225889f08263a9c15c8a7d041e34843fe85851b7a29fc2d28a2319c233dc64a82c9194e32bc49687c70cb202540ee81db11420eec1178da911be126416f85c914ee159456a8ceb134a2d8c6d88dc5170e308c7078585192a0b241638cef1a0634645c789171b92377c5708e1b0c4a131400586570712199433c867f13c60e8c46688cb041e329c606836b0b162a8c304860b028e271425c8e8f0d3e12cc30782c3197232ec5b681c510b229b42d542b99a4229fc2d28a2319c233dc64a82c9194e32bc3e38df90ad229d43118c0d14ee159456a8ceb134a2d8c53e85851b7a325416482c719de340c68c8d21171e27746e48ddf15ba002c32b83890cca12ec10787fd1c6e232c32c809503ba076c45083bb045e36a46d88dc5170e380c70e86910fc2383c3128e1713c60e8c15c8c229593076c1dd4ab585560aa4067490580da2f3406c80e509fd172624c86e3041e29fc51187c7072615442ff826f05aa1edc09e85f3135215642e4881e91bf1ff4496894d0f5a21963eb87a591c21e923ebc3ff0fae1ee215ccca7192a0db4385858b138a2a8c25c86091d1e182c34f82b909651f8646f87ad07fe09d43ebc50910091efe5438419085916ae04a88cd076216aa399c48d04bd1c2639e87e08beb03541ae842d083115f658c8716866f14241f642458e7a1efa11fca7b125a15f42cd8a7f12c613d42ce85bd030a2f7c3b3855114461f5c543844b0dba27f438389a90bea08fc1238073150a193422e85ed0e0a1c2430140738b3a237c122823f0ad20b943b383930b36112c22384990ffa12744288337120a144c0408bc702da180c39e873300e625cc3d344f3900613cc54247d78afa1ff453f892d0a2a29ec2cd8bdf072615a41cf8a870896131c16f87d714f6258c27a85bd15691f5e542848d0c9a1be412f860301020cec5cd83388f7f193409686bd17c209d231ac4a513f2035c3868081067513ce1338705150a200413384f30f0e1934519873d10c915f65438a7b089605b42be8a7f0b3a18d43df829b053a0b544bb47bf82da10642164635950a227c209829b053a0d8c16a86f90f7e080410c82d68afb2a1c0b68d21192a0b24163800b194e32bc53b856515aa33c432a8a7b1d4e24b42258e37113e202457784131b7a161453f8ce10ad216741c98ceb1c4634142c48b8f057a199453e8c230afa2bbc2c28dbd192a0b24163800b194e32bc53b856515aa33c432a8d21125a20246708ceb1a0a16245c782bd0cca29ec53f83931c4615a471b816d089618d453d8a7f0ad20a3c14482d505be12642fc46359b52245c6e48ddf0cf2) (q (ReplayFast.packedGroup 6 0x257c33f869305de0bc439a8a7d088a10fc465843700a60364036855106d603542c5858f13ba37246ef8add1c3638bc4f1898b0832111c2c28dbd1cee0aa47538da91b6237145c38e031c2e38ac4e28e7b1da20e9206cc04f05de0bc439a842d0832013c16f892d0a4e1eec1a88447006a10b453f8ed10aae39dc71b85851b7a169464a82c9058e33846778cf71a0634640058655194e32bc5208c2301e6159456a8ceb134a0d5c1c486651bf212ec707851112be19fc34982f114fa254c4a4839f0932112c75380d91c362b746ef8dc9122e36a455e83ba81b339dc4af8e2f13c6262c12184a70dba1e1c572815f07b6193404087c5102e180c3888769048902462c78da91729023653f86dd14f615443b3859b135217bc562405385de0bc439a842d0126263c5a68134809f111c1a88a4114fa0e7c24c8445087e00d42168a7f0dba1e1c496836914f610dc04880f701fe1c74320871701020ccc1eb826f079a29641e7847b027a04e42f98bf3131e01b410c80d502120f9406c8913011a00c41c28053009d024601a842d088e29fc1a88a4114fa0e7c3fe8499088a10fc22584370122111c1a88a7d119600d4216851112be16146de8a7f0b4a325416482c719c233bc67b8d031a32002c32a8ca7195e308c079856515aa33ac4d283570712199471b8e0f1cee10540c3806d0aa20dac2c5858f13ba37246ef86790cfe1a4c0b488cf1bf105a67538035085a11142238a7d087e10dc288895f1c6e16146de8e0f1cee2b7470d8e2f13c6262c04a80d5055236a46d88dc5170e380c70b8e2b138a39ec76883a481231bb40b4854f07fe0e1c53e809116fe144c53543878e6a10620b4c447148229f41cf87fd093200d453f86dd125a112c467816880a7014c1c3436994fe1b742a8876707ea1f120c3c447148229f41cf87fd093200d42168a7f0dba24b422588cf030d0d4624c8035085a29fc36e892d05da0d44222843f006a10b453f86dd0f0e112c5db83690e3a190438b808114fa025c06f83950212144c0d685310e7217cc1ae851886d300d45db82ed088e1ff424c8445087e10b453f86dd125a112c53e80df06d229f417687fd125a29fc20a835d06be0d8c28c8499006a10b4288844714fe1b74225818714b229743b583f486d3025c39883950dda23241b483ef042a05a4036855101b200c40b682d5043e16021a8ca7b0aa21d9c53e87c5072a0fd20b4c42d0a2229fc0c382430aae05c40b48a6304ae0d4403d8ad30c091466036855101a9061e28882430aae298c1a881870b4e17cc10c813d00550d461ff827500061424132885106a225c21aac49f14fe29ec3b385510dba1f14562893f150a171c0e08a7d027a11d41ee83cb08fe21a42ab86ff0bde1eec1aa87c90ea619240c7845c87ab29fc38f871d0f0e29ec3b38551127e26a409e83cb08fe21a412185ef0f7609d42c9873d0259039e2438acc805301fc04288510052144c0738bca872710b444f829b053a0b540b68a7f1576154453e8659043226a409e83cf07aa17e20e2c7870dba071219bc39307fe0cda27fc8090831071e58681c7107d13ce243853a87bb0bb41ee44db85aa2e6208fc11f187112ce2878a1488fb1cd420c447581ae1f7451343dd872a25a21c9c54f166d0cde402892d066d01ce0ae894109b500d601a8a8700e60e4c53e82ff07ba0a6c14e82d487bb059420c842c87272a1c039844914fe00d43fe892d072629044a4895314fa0bfc1ee841307e2246c52486dd14461f1c0ed81dd0e920eec45885a907fe29b4410827313d204f43e8855287e32d4c54243dd82ca106421643938fea29f21b9c3c117790bfe04a8bb8806b29ec53f8551144600d4543807308922a1437c87fd125a112c17f85b906e61d9c36e896311fa07044d484f504ea0e4c3d3437382ca0dcc0ed81dd0c661064216439392e62c121b9c0af14f90bfe1458ab285af051c1d0403594f62a1c0398449150a0594496844b14fe288c2a880350b3629042e287670b7a258c3be894912a6292412984f5085a1fc201ac073150e29ec2248a7f0b3a29f454286f9113e06a453d855114461ff42248165125a1f1c2258413006a0b5c10c84091752065c29a828905fd0d4e01385ba868b3a9c76880ad138a28940a381db03ba182c4f388e8862b15bc16c42ff8ab2164215cc49f05ca0dbc1ca873112d21e24183847484a327746e4423f9c5a0e8211ece2f122e2f5c70d407380e608fc54380ce81cb111c3fe844b07fe039411e415f89fe257c71789e313161a6c3d88e9f1d1e3a241ef8b8b12c21462072c3ff14fa0e7c3fe8969094602cc06b827501a3142442840cf943229f2065c5510ece070205bc3610f121552039ca8714fe032c0af825114fa2a1c22587c714fe288c0af87870dba111c15c849901960bb43fe8445087e08fc4968097072a02dc1b788cd11920a2c20a8413061a0c5445383490e0e25c40398a7f0dba288c2d48767171217da039c695128229b424e885113d227b44a489530a12083c3e882750fd601cc2f940b791fe24b453f879700da288c3e38a750ad2032c543844b02be1e1c36e844705720e5411f809709320bb43fe8445087e083c48985f5016e0a6c14e835d05aa033c1048a6d01ca217c17f40b7925a1e5c03680970ad2083c2fa811101a2288c31187c714ea0e5424c82ed0ffa) (ReplayFast.packedGroup 6 0x28e43eb402f8896111c27987fd129a0cdc3eb847f11821e8a014ca7f005e127c01481d5075d00a6014802f14fe1b7401b8a7b143229f2042ca7f14f6166c01b828d0f762f2201bc0cb14fd00a6017849f14fe00a40ea83ae805300bc496803514fe00dc01482ef05e20b7c39a8085005e286453e408594f62a0c2a88767051a2f7c4b185bd04861eec56d40698dae1ada014c42d089601a421680290a1a09b40b886c480532a1424f842d14fe112c53e87fd06aa0e541ee8475176e025c15c8ad307fe00a2034c0690a1a09b40b886c480d3127c53f8a7d148201fc1cf83390666035c3a280538ffa02cc569827500830ffc0684037805e00d42168a7f087e111453e803705da0bbc17882df14821cd41cf803f05d20104496843714f62a0c2a889630b7a090c27a856c8083010420c403794fa24b40298395094600dc1ee405394820e7c4b48037094501060128027020900fe0eb814e806f0f5c52c8ad301c900be01a842d19c229fc3c386dd005e2a143268037090e288450d8839079a04f409d8139007e03dc07f87a10e3a276c5f98a350ab617543b082ed0d9e1404520403f962a00fc24389b1150a193436e878705da2b3c2fb80e3094a1c3c2b9808102aa1bc43cd815e807f38dc4af8ed1090e26c45108ea71d0e169464a82c9058e33bc67b8d031a32383c6538caf001619542168e770b0a29041cf894912a6308c079856515aa33ac4d28357071200fc17782f105be0ba439a89e71bf21e6420c8da91b7a00940138023122e19946e484bb1bbe07bc0f9867f15ba065c08582cb0d26386c0208168807f03042438a850c9a1b743c3844b159e17dc07184a50e1e15cc04087d10f36275422b85ed08b2035c208833b0116103a01bc02f1d0e2a1401a842d14fe169464a82c919c233dc36e8787194e32bc2258e7700a600dc07b80fb0fe61e8425589bd016a28d40408ceb134a04d451a844b17620bb43c3842d007e1ce414d829d05a900fe13f8b75035a29f40428513011900de01b82df007d00de01b8035089610b40178a8500a63a9c64a8e77007e11fc1e683cb027a2a143268787089629040348dbd15de212439c86b480d329fc2d282c9058e33846778cf71a0634640058655194e32bc61180f30aca2b5467589a506ae0e2453e88cb0b0a38dc542864d0dba1e1c332818700da153c2a88c0d06d611cc2c584a50b1e1c3c2b989dd01021c8c6e48ddf0cf201a43a9810d068e023a0c3c58514fe169416482c719c233bc6818d19001619541ab83890cca29046118e37150a193436e85f30b8e1c7c390871b0ece1da42808c0d06d627542c5858f13ba37246ef867900d105a64a18b7882bf2a1422587e90182115c22c841102be2edc0f9831e82bf29ec21e84f5178209d209ace37192a0b241638cef1a063464005865506ae0e247688ea71c1e1614520839f184603cc2b284df0b16163c4ee8663026a0bbc17882df0e6a37e43cc84bb1b7a37241c18dc51b6236a455e89e6826b3b447538e0f0bf211cc1998df9058212ec6de8dc9070637146d88da901b3227c048c1dd1591023604b881080d33a647438a851c1e329c7688473070612946e285ed1b661f4c32d84cc807f00d42168a7f089600bc54280370f0e193449686dd102e00fc2a8806d1bf238dc0298ea71da229f4611889f14fe169464a82c9058e33846778cf71a0634640058655194e32bc6068a770aca2b5467589a506ae0e2429488cb06d6162c2c789dd0cc612ec7438a851c1e39dc5778dbd1b92377c56e8e1b0d221a4c1078ab51b5236c46e28b870706189454f84c30c1220dc266403f8c9a29fc36e8787125a090c29382750f7604b439c86711012260c28a891b0a1225244a98a490e861adc56286d50fa100de01a844b085a00bc542805305da00d42168bb714fa0e5404b803f06de11fc46483cd07960a6c14e80c1027604e412b807b00d20c8c16d8473064e00dc08780e301b608544fb403f806a29fc0178a8514fa193436e87870b4a33dc4968c950592329c6578ce1089639dc40b803f00da154453b856515aa33ac4d285291bf23a9c7438ed1113e325416482c719de340c68c800b0caa0d5c1c48c0d012e232c7078ca705162bbc1ae8da91b7a035448b8665184604346e484bb06d6285c6ef858b15ba163c70d8db10d2237145c38e030c4a385c1ba870b16bd00fe3268787085a090c29382750f7604b439e86750e7209e431981390a120f2c01f83ce80a729fc36e8a7b07aa013e2a88767158900fe35b86d7075900be01a842d14fe14440278487157620e427983cd1da22d3409e813905da28fc1fb83f302e229041cf803f1c4638944af8b0d11de03dc38e8641005e2fcc2ea86d1128900fe2168a7f0b4a325416482c719c233bc67b8d031a32002c32a8ca7195e308c079856515aa33ac4d2835707120b7c6fc82ed1c6e2d340b882f1094e383c73b808d14fa0bbc216851100a600fa046c6770b163a9c4f38090809f1ff4222843f006a10b453f86dd0f0e24b4225835114820e7c53e804f05be023421b805301b203dc07f871d0c821c5c04081090a2606b42988bf30e821d0c48d40d9806a39dc1a88e37088e16146de842d14fe169464a82c9058e33846778cf71a0634640058655194e32bc61180f30aca2b5467589a506ae0e24332804f05be37e425d8e0f0a22))) (q (q (ReplayFast.packedGroup 6 0x3a9c1078a7f0b4a325416482c719c233bc67b8d031a32002c32a8d21171e0e241768e3705de32bc73b8a7d1846025432c80f30606119c2b2802500660f3456a8da9147e33ac7688b6a805f00a40b68d21125a32541648ca7195e0b1c0058035085a338467786550896014c03a816d125a1ff44a6802f019e29ec1c98a83124100be4a687fd085a29fc279892d019610b453f839314aa29ec29188a10dc608bc3d6802e819724843bd80cb013a29ec2a885450b3202dc12f87bb10d214ea065ca7f09e6111c225833708fe14ea03acea7083214344048dbd0b0a253453e8c2301e6159456a8ceb1a0a16245c783890cca030454e80cb15f1014e014803500a60344029802902da00d42168a7f0896111c21f844509e6126403a847f14b21ac41e583d70dc604f438e85f30aa222ac53d82c314f901d60148035085a29fc2798445087e05b46fc807503aa21fc067821b08f6245453d85510aae29f41a6807f071e181203ac0351cee00a403a8e37088e16146de8d21192a0b241638ce119de329c65780530fe602d46758d050b122e3c53f89a516c627746e48ddf15ba002c32a83890cca12ec7078e1b0d221a4c67b87ed1d4e29f461180f30aca137c2c58aa31b6637145c3862513c6262c06a8ea71c6e111c6de8e0f02da39dc107865903ba076c4f38da90c12182c0a389c51cf63b441d240d59da2001a068c3ab0109032e3bd89208183202454287dd10ae29fc24e88590e6e29f42c28dbd0b3e34846708e7719ee2694519864d16c617b44ee8dc91bbe19e406080fb0fe62d440f084df079a162c243847f154637e46d98add1b8a1a2c5c38e031c3a38bc1ba80cb02da29fc52a829b053a027416a8a7b0cb215445cf40cb9c6e278c7688bb48183215c1b987d6816f29fc38e86df0c5a17ca04ec523114208bc3d64085992a0b24163842d19c233bc6538caf0fe602d46758d050b12002c32a8d21171e0e240b6850d1b7a161433284191d4e2a1474380fb01ee26f453f87ed1c1e39dc67b89a516c627746e48ddf0cf2021471b8a770aca137c2c58aa31b6637147688382810b03fc0b6892d14fe10b414d829d06c6136c16a8201040a29ec5a48bb1043208bc2a887e3153629a436f8aea80a700a40b68035085a112c042809d1d4e10642868053016e075429240b7806a10b42258029010a0274753816d08321434029847f079604e409d813d079a13142c28dbd1c6e383c6908c950592329c65782c700163384677865514fe39dc67b85a51a0629f46118d1901e62e3c2b2838915aa199467589a516c627746e48ddf0cf219fc34980c1150a19340b6842d0a1a16146de8ea71d0e083c04a8659114207744f38da91b62371432c86e3012a383c76884730706129474c84cb13e6102c38f872301020ec450b8347016d030653d8c0b0cee162c5518db31b8a2e1c5708e1b1c5e278c53f85510b4a11fc7538e0f19c23b442358a73068a02b40ee88a90f8227144f385f30ade1eac0a38da906f902de035808e80a720240b6892d14fe02dc073849f019e29ec5418a7d124201fc1cf833300a60ce205bcdf91b7a38dc64a82c9194e32bc53e8c2301e6159456a80b280a7035c02940b39cee16146908c9505920b1c2168ce119de33dc6818a7f0b4a34645c78ceb134a2d8c4ee8dc91bbe2b7400586550712199425d8e0f1c361a44349816d1da20c146d482ab051e0a2416a89b10cb2121c10c820f14f619dc2a8858b13522a8c09e894b1b660f3c0308dc505a50276014816d125a00d42168a7f087e1114279809d03aa21fc292821b01ca245456980b2813b111c2c28dbd192a0b24163803519c233bc67b8d0314fe169468c800b0caa00a46908b8f071219940428ea7016e233c2238585085a14444af8dbd093229fc2798445087e38dc707816d1cee37e425d867f0d2614ec046847b07be29f421b80950bfe202c1a689150aae027428c40b7919e00a46908c950592329c6578a770aca2b540428447184619dc5618b6314fa00d453f85a519ee16146de8e371c1e33846fc8ed1000d02ce53e838f12d102367538ed10bf22b940ee81db1316279c4f18da904790216014816d006a10b453f844b00ea2a1420c829b053a0d8c26d82d5040208145a48219045e0eac4968a7f14f6154454d864d176226a4387813d079611fc43482430a42203c3dd827504be06340964075913e0a6c14e82d512ed00a603a8029085a2f441b08a6f083101d601a8029011a039c05980750e8a021203ac035005201d4059827f011a10b45e880c10a1a02da060ca85129a2f4421684d914fa144c04b80c1083205c41ca86c5020a177c13483b081830a6c14e8ba6816700d42258a7f00520234073807501662a1205bca7d072e10b45db844d0882037c04b817115de074c0828493057e0d942ef82210e6a01e447c40b3925a1ff45e8894d0fba215c18083ec80eb0234073849b0166030401b8a7b011a126c0608bd10ffa10b404680b3088a10fc4a680e7006e02dc20c80750a261d4406b85df07f21cd203aca7d012e2edc216843714fe04141ad838b01aa0fbc03682150442070406984c10ed6060c03a887881831b8c2fc40b7816e2f42059c44717a21ff453f80e708960c0419b408d885a02345e8836114de1062046c42d14fe1b740e28787005e2a1449e8563038a235c216844b0ffa) (ReplayFast.packedGroup 6 0x38c4058e2515162a4c046838f07be0f6c02b85ff079e0d2c09e8aff04c9039654383bb1485038e7078d2110160d345498e230bfe0e3c1ef826b14c60dc449b8db1016a2d8c070cceb1349037e03a8a8681ab14245b94029950e00a454440d18bca09043cf8274819f1c942848400819b0a6c20c40cb99ee15c2060c09514f902a61b5858a80fb2c042ea40758516290a01ac2a3062100ce03b8108805f00d421680290dea20240b2807514f624fc017814b0066052c2168a7f14f6154449f86f5101205943b380a9029610b437a829b0f1218cc53d8a7f0ece154436e849f00fa2b1453e87230fd208c42df81af03cd02a628a8a83087a29f41cf85bd09ea01fc1a982e905ce039c36e8aca806713244d089a715fa00cc4908bf914fa0e7c037849f125500be2168a7f00ea29ec2a8802908921bd44048a8508a2112c01780a90fba030414d829d05aa02bc53e40c18d8e25343bd8a7d10aa1f3428585590dc62c5a054c02908a216146de8c9505920b1c01a842d19c233bc0e18075181629dc2bb80b519d634142c4800b0caa29fc4d28357071219940178d2116c627746e48ddf0cf2169467b8a7b0aa224fc22486f510123a9c542844f088605942258e771c1e02a471b8a7d184608a40668029005e02a403a8a7b006a10b422486f5101224fc2288a7d184638dc70785851b7a325416482c719c233bc0e18c0b14ee15dc05a8ceb1a0a1624005865514fe26941ab83890cca34845b189dd1b92377c33c8cf70aa23a9c74381651cee1dec05389211292254c06089d113ce00046d48db11b8a033c3bc8773019603dc07d89bd1da20e0a065ce0f170e377c5708e1b0c4a278c73b86910d2636a453f85a519c2325406880fd0ade0db42c58aa30c12182c0a389c5019503467078e87150a39dc3d3824b1da20e0a067ca7f14f6154449f8a9b0b9a13d459d8a7f1cee2b1438f89bd1da20e0a066c21d0f9a0ff428588af0dc607744f38211158a1f146d4871d0e3e15646d88dc5019e01c403780cd073e2812066ce0f170e377c5708e1b0c4a278c34886931d0e32540708a93023e2bec1b683991bf227dc03b8a170199033e53e82290b0a2a1416a8047019e0e7c39285090801033e74382cb142e3b441c140cd9da20e0a065ced10159030600a813903b617645d481a304321df40cc40a9805210b401786f505360a7416a80af14f900be0148451006a10b403a8a7f14f6154422486f51012112c3b386dd158a1f14060802f17a20c243198559150a1f7442a839f100a144c519871d11ae02a4117870f01961f7453d8551146624fc38787130f46266c2ac8b3915ea2142065c64b0a7e2cf428187aa805f00d403a80c1005211442168a7f0dba29ec2a88767158a156438d871f0e421c742c28dbd192a0b241638ce119de070c53b8577016a33ac6828589001619544d283570712199449f84490dea20247538e87150a39dc707802f1c6e14544ab859b087a25244a98a490b7a13d47688a950a3a09d45d9851713a61f043e983cb136217a409e89a9114a37e425d867f0d261a643d88e9f1d1e262c4f18e2f1c362b746ef8dc9122e36a4147828905a900be53d893f085a29fc2a887670dba2b1438e871f14fa059414d87e90c6616fc03d88bf0b3610f42de877d09ea04744e1802f0b1903062168a7f0dba29ec2a88767158a24fc13d8139079620e423f8869048626a43dd87c9090502de16a82fe810b29f404b83950109027614d84da810b2edc227844302ca10b453e80df117e01ec319813907960f3c1d681a7034a042a03ac029035200d4216844f0886059410781cb14fa02541da80cd15d2037a030c29b06c60b54504403f8d32380c3d88e1d131900ce4978a83151d00be09d83cf00c20662015c303157a10ca014cc950592329c65782c7001600d42168ce119de195453f844b125a00a4690816d005e00cc0428033005e05b4496842d0ffa00ac0678a7b150610641b08a8e805700cc223894d0ffa00bc014816d125a00d42168a7f089601d4019802f02da24b401a842d14fe153c470871f0ac6161c01f8035085a00cc13e8029005e05b4107802b027a04e41078a7f0e3e153c2b188e10b0e25343fe892d08320d8403884c71246029418785b5045e1b8c38985f30be228c451081f1149a1bac11c8a4e807f29ec2a2841906c2131c2d98599158a1b8c36f8abb007d01d63eb871d016e01d404e40b794f615442a28a7d08320d8403884c70ef6166405b8a7f0aa21b8c3d682d502d62b1205bcabb0cb202dc10c825f0a6e1eec09e8869079502165428ea70832143440483611b7a131c2c2894d0fba29f4611877b10ae1274079848910b2159467b873715aa340c6758d19171e0e2433280c080eb025453e403f84be1eec3d24033805e00a40b6892d006a29fc1778af705be01d401782ef005205b401981d5007e201c53e4033806a00bc0148085005200bc01a84470b0a36f42538ca70065021653f85a519ee111c2c28dbd05be37e41768e371c1e348464a82c9194e32bc6708a771d4e29f4611856515aa19dc5618b631da2001a03ac07503aa033c1d78a7b0aa20a341218a7d0f761964403821904f62a6c534825e80eb05b4216850d1b7a106475382df1bf20bb471b8c950592329c657808514fa308c079856515aa02ca029c55114f500ce0b6842d0832)) (q (ReplayFast.packedGroup 6 0x3cc2b28ad519d626941ab891715122a14246842d1cee09ec0b6800b0cae19743c3873d059e144c32686bd025a3b447078e8710661c242e98a35027a06f423f85f9079e145c6fc81fb03e607bc0ee810b121206543198561004638dc2a182d50b1e01bc2c585ff0c02137c0458936813f1d9c5e340579b522df402b4075950e2a2403a822f14fa057c014809f01c6001c0b68a85140e04cc08d827b13cd01d604f80b300ea38da059c09f146e05b4014809f1512221c0718007150a281c64a82c9194e32bc53e8c2301e603442b28a3515aa078c05940538432083c0298a9a82d32a14326812d011b1c340468714813f027c3cd41338c9a1cfc2878a7d14f61ad404a822f1141027e5438029000e2a240b6887b0ffa2d146d48d2114fe338464a82c9194e32bc5428a07184603cc2b28ad519d626945b18db10b4a33dc1638cef1a0634645c789171b7a37242c28ddf0016195c1bb86630cf229f4326809f02da3b44690822f0266032c09a8676813f027c48180d480af16146ef8dbd1b8a2e1c5708e1b0d2218941ba8da91d0e2a144f18b69015a3a5c74c89c513b2102c0a38b6d00ae041209ac0951141038e5438a89005223fc6908007192a0b246538caf19ee0b1c0058a7f19c2169467786571a0634645c783891da2038c3478c23197603cc05a856519d6137c4d280cb16c636cc4ee856b1b96197c33c8169086a1434014800715123b440718d210d1e32ec6538c95184603cc2b284df019629fc67082c9195e02d467589a516c636cc2d28cf7058e33bc6818d19171e27742b5800b0cae0e246e5865f0cf205a409a80751c6d04d66908a7f19c232541648ca7195e038c3478cbb016a33ac4d28b63184603cc2b284df019636cc6de8dc50052001c47f8a891da2169467b82c719de340c68c8b8f13ba15ac00586570712372c32f867902663a9c43d8e0f14fa221c7438a850b0a02cc52180f701f60a2414784c305aa00ac1c1835914f604d473b416991fe04ca0afc1dd014e081209ac487116904ce43d8e0f1b522bb45708e1b0d2218940998147020a1e6a099cea7045e0e841d180ad138a10b471b8419141a033414e8b7082132a6c08d41059b7a161459f40e3951200a400381051216240c5428a0701c61e6a082ca7d1c6e00a443d8b4511fe001c04f8a3700522a2444388ff000e041425280d0820b29fc64a88ff150a329c3f181050592329c6578ad50aca03cc6114105984603cc2b280b281c729fc47f8a850c9a0352067c64d0e1a1c543f181550ab2033a06ac42d019a106414e82d517621c3438a87e302aa1342068c5f903b607744f340b39b7a3a9c5a2887b14fe221c5218289051e0b54015846b0cb229ec6fc82190aa202cc54d82b10235027e7538a85140e1e6c71b87fd184629fc2d28cf7192a0b241638ce119de340c68c800b0cae34845c783890b0a36f43328da9122e37246ef86791c1e3b44542864d1d0e329c65780f30aca2b5467589a516c636c46e28b8715c2386c348862513c60e8c05689c5085a051c30586090196137c33b8cbb0fe620dc04a81cd0a2e22842b08e2b16d6385c73b8e030f8e37e42698a350e1a1c540aa8132811b055406840079512001c071802880fb0a2c5984007800e111c543400794fa2a1c0b68445087e00a45448887000e1e1c50584990bf217ec37181fb03ba076c0f784871106221439e807d1106221439e87fd14fe1e1c39f80370ece154408d85a90b8e191c09e80d5086101f653d8b891bf2027c31985851b7a36a4443849914fe169467b8c9505920b1c6708cef1a0634646538caf14ee159456a8ceb134a0d5c48b8dc91bbe2b7400586570cba199425d887b1c1e386c3488883110a1cf40f781f303f617ec0b687871c6e02343fe8b450dc601f2046ce77085a11ec3498511086e071c0468b4b059d027e5898277020a027a003c029000e2a2444386e3093217e2003c0291512038c0038a8912ee076c0ee8a870c66227a003c0071b522a24014887b09323b447078e37110e17ec2fc8c950592329c6578a770aca2b5467b82c719e2340c41a800b0caa34845c78389122e16143318a7f19c233ac4d28b631b6215ac33c87fd125a29ec5438ea7088e36f46e28b8715c2386c348862513c60e8c0848d2114f6032c53e88cb06d6308a084c6090c16051c4e284b9074a39ec03e8e76820b046c28984e080fb1f1c0b68a7f090e126410783bf076e0f1c3db827303360b545c18a6d04de26244c088590ab20b342f9854f00fa0ffa071c887150e290c144828f05aa2e4204cc22f141a081202bc4df0195001e0038a89150e227c14d829d05aa25da003ca87088e00a4544888710f612643fe85fb14fe154453e8dbd0b0a169467b8c9505920b1c6708cef1a06346400586571a422e3c1c486650bf2076c0ee816d088a10fc7538ed11c1e220c71b8ca7195e123c26989e7085a11ec6fc80071a4229fc2d28cf7192a0b241638ce119de340c68c8b8f1b52245c6fc8dbd0b0a002c32b83890cca1544243893f194e32bc3e383c70b72178453e80e3012a07b429788b3030a1a52003c057012a02642b28ad519d626945b180071845015e7078499150e134c6fc84bb088e16146de85f903ba076c0b689e71b52245c6e48ddf15ba386c3468e770d2610b428885fb08f6123c6708a7f090e111421f8ea71da2) (ReplayFast.packedGroup 6 0x1124544802f15ae13fc0678007151202ac015802f0196001c56b8419010a001c56b84191d4e38dc53e80b305120a3c00380b7151102ce00384510b0a36f453f85a519ee325416482c719c233bc6818d190016195c6d4865d0cca2a24017887b1c1e2d1473b8ad709fe3b44055802b0dba11247438a850386308c0798577016a33ac4d28357122e37246ef86790166121c44988991122226c41c89b11c4a37e409e867f15ba1a4c70d820f03f638bc03289e3018a262c6068e8f03621a7c562894f0f621c7c40f8e9f09ea130a059c00708a216146de8da914fe169467b8c9505920b1c6708cef1a0634640e18c2301e615dc05a8ceb134a002c32b865d0cca2a24017887b168a39dc56b84ff1da202ac01586dd110e1124542820f05fe07ec36d806501660b5403780c5181a166c0d885510b5226a43e280bb027a0e7c1e584650679034653d893f0211033e53f8a7b0aa21b743b38ac50ab224fc5428883110a10f454d80cf09ea046c3e287ab0c961f4c3e089d908ba17a411d88911351032e441888514fe11245428ad707e2123439e8bf70196097a067ca7f14461f1c36e8b1b0ece154412f85a913521a5427789891045032e01e84e6810b2a240038084818b11446de8da9192a0b241638cef1a0634641ab89171b92308c4658e0f08923a1c1b6858b0b1e015c4a1810d076902ee53f80370aa20ffc3928ad1109d02ce56b80310352072a058c4f50b9d02ae2258a868057001c0158449150d01d653d8c0d1521019600c80b080572a1c544889f101200bc0038a7f150a00ac0b08883168a02ac0598a7b0aa2019451186e90f8e16e408d856714e213bc4c4855914fa01d42f94065800e2a24543889f085a05840328e37019a0a741b182d50f9a29f2032ce7714fe001c0158a89150e3a9c0178ed1113e221c43d80ab016629ec2a88d210386325453b8577016a33dc16482c719e2340c41a8b8f19c233ac0058655071211446de8da90b0a202421685a51d0e2a140b0830500ca37e474b8e99113611fc4ed89d903521cfc539811b0a6a174c38f87ab13320102059c7f514f9027614e809c8163005c00d884281572a1c44f8161051e0a2416a8a7d036602ac3e6409f9bbe19e202bcda90b0a36c46ef867916d100ae0038a8708a211240b081b5036606a435286a300ae001c0da8a8702c2027c01586e3032205bc1038993043229ec53f8551134e037a015ca87000e11240da809f08a206a45448b45110a2a1c0b08a7f14461a9c35186a5150a10b437a80b10e0a25d44bf897d04ee048c24a828905aa00ac067820681632a1c21686f5101234840b08a7f19c2070c64a8a770aee02d467589a516c633dc67f8887179e383c5428ea7160a02c453f8a23150a2a1c068828f051228d416a802b0bca081c53d8987016502c605d80b1120638da05dcd2114fe169467b8c9505920b1c6708cef1a0634645c789dd0016195c1c48dbd1b92197c7688a23038636a42c28db114ce371433c8b8715c2386c348862513c60e8c05689c5028e041406584df14fa308c3fa8a7b181622d418a405794fe038c4418057024e1b8c0c880d480af2a1c2168a890dea058402b828f05120b5410280ab14f9015e0e18c95150e29dc2bb80b51da221ec707842d1cee2a2437a880902c229fc5428ea71a42015c53d8c0b018a02ea071ca87005e2a2206ac2071326086453d855101bd031671b890301a902ee53f85a519ee325416482c719c233bc6818d19171e33ac4d28b6313ba002c32b83891b7a372432f8cff1b52299c33c8e0f1cee3a1c54280651d2e3a644ed89d90ade038a02bcd2102c210b453f85a519ee325416482c719c233bc6818d19171e33ac4d28b6313ba002c32b83891b7a372432f8cff1b52299c33c88a10fea072c49c8c21018a02ec71b8c0d186e0b6402b40e39b7a29fc2d28cf7192a0b241638ce119de340c68c8b8f19d626945b189dd1b92015c16c8c2281bf2d145ce811a819f29ec059c2190aa2171a058ca7f1446033c4278a350ab217dc29a83c70aa21bbc0cd409f805e2a22032cdbd19ee36a45d7400780ca001c36e8a7e811710bc21a80298f8e2062003ca8702da01943718029168a001c1178205132629f453f80b114f601d436f84ef0235001e0148b45013e2a1c0328007150a281c167808b02361b7c53f408b822e04940458a7c813f01940148191150e220c5a2811b024e048c53e808b82da29fc03ac6e30cb2102410782b514f5015e53f8ce101c2015a032ca870116001c5428a0700ea00a45448a7f150a220c4428aa504f61e1c39e82cf0a1e29f432686bd025a221c0b6889f01ca037c068880903ba019451a89b100da15cc0b4848703ea1eac390823b0fa6171c2f687490e8e1da412685010171022e0148007150a281c03a879b02da2a246d48cf7192a0b24163800b14fe169432b8ce119de340c68c865d1d4e2a143268787110a220c39e86bd025a0b3c768887b1c1e221c7438ca7195e36f453e8aa50a1e16143fe8665184609ec24680f31cee15942168ad5083233ac4d28357122e37246ef86790116063c04f87fd14fe1e1c4808749019e253c4d68854813f02cc2cd809e816729ec60688cb039a247c2b0858b0b1e36c45b48e37120618cc14e80cf03ba28d417a408b94fe169467b8c9505920b1c6708cef1a0634646538caf1846))))) (q (q (q (ReplayFast.packedGroup 6 0x464ad816d151200440ea86ad150629ea091c443089e2a4a065ca7f0a9623f2008c01114661d543a68a7f0fc61e8c3ee80ca81ab17041a040cb885a05b420c879b083e202405583ff129a2152008c42d031637e45408ed11c1e33dc544816d0b5a16bc2cd8a7d184629ec606822901e6083c17f88cb0c5e29fc67081db03ba05cc16385a50ca633bc1668657048a33ac4d28cff06ae0e241b98dbd019600443508031024609346d48e37105a04342c2891701aa372425d8ddf15ba386c348817b0e0a3a9c1a98e771d0e06ec4a1869316cd05ee2cd8a7b0a7a0dc44c140cb82da2a242168a7d0b3629ec17f81db03ba0dcc6de8ce1184603cc31782c719de30344658173059a091467b865314fe169432b8ceb134a0d5c1c48cff031637e45408ed11c1e1d543a387590eba02dc00087fd13061ba473b86f507760a6c0318da90b0a245c06a8dc90976377c20f892d1c6e29fc0558449000e3a1c753817b0c620a944a785fd0ee21f9438f87210e3a0df44f585011482215406589991d310df620c880914890dce22885c108450d9614d829d05aa026a0c5ca890b3629f453d822905fe076c0ee818b00220934088811302da10b40d684d306e6107a0c5c89f151229f42cd8a7b12b6083c3da8a7f05be1d640b680b70002018c4c186e9085a2b3c23f81ad09a60f2c1b28497083e110c0038875031618821b9c44302650dc610787550eb228ac0bd813d085a1eda1b2c59b14f600041b286e913050dbe2ec8256837706ec09d819e86cb2a0416e82550646106c4b5432384aa14b2014c92d005109c606b827085cf380c70e86910d261a6417387b0846b19bc39440c384ca14ac19140bd817a030c18c41eb894a126424584d48357001c20f41a194f6166c49f81a1102a258c53f41a194f60d543fe859b127e06ac53f879112c615440278767044213ec406842d0342292420182350a2a289441788310dc60dbc2fe8463027a0d940f583ff0a6207bc0c941a194fe1d9c1aa87fd0b3603bc2e285d1132208ec20181a0846b29fc442823b0dba17f20d0c1a10bf908ae30c81f0835729ec0d58a490ba229fa0d5c53d14f60d540d58a7f0aa2013c373836e835729ec0d5855114fd06ae53d859b06aa118c3b1836507fe1ff449f8a9b087a0ef4406822b046a0dc437181ab03c217f20d5c6e3085a06ac31f85d50c5a29fa0d5c11b0a2a20bc4138831132e05940f381ab08b90dc651289b114fe046c24386e50c5a1c021b7ca7f0ece100c50743699636046a1b2ca7b0a9a184c1de435b894a12642f343558b36292c4a9892885332a1c14c88b686a72a1c224841e866f2a0453d859b125e1d9c2a883370b7904ce248813286a304ec0dd8aa6869b13e43b685d6869708643b3820085fb0bf465c82c70592325456c8cba82c3058454041ed916a2fb2030c29d00c1048e09181ec80a724b4029404181ee0102042c0ff01090d165f98a7e839725940e542b992ca0ae20c3c1b9030d0c3633984b2842f0e04186409b92ee2a22047ca89096a17e2035c06b011d019e17881dd0136019a0d6c21703590cfe2be8714836708bc0d940f18532284a076c0ed01e1005e00d8017126d0076010801d126d0cf63ef82568673118c2808400866f04c45654333894a156a141c9fb05050c9e12e8494864709641e64311862229fa18ac10d0c3d0c462a585a6861f1d9c2e783fb09ea152c37d424984de0922184ca8708561bd2182c5df04ad0c0654482ed17490bd63e886dd0df90b9e74f8e8f1316278c2628e2e85b710bc20c42d9890e2b32169c39f072a2472166c0b5097a2802161c8ff08310b062e084dc857f10fc222887485731ef43ed42b594fa044c1c7810685572a1450185e685470e7c4a6833882932a14132852b029109b671689c484d7110c43a426980da18f42e3424d94fa263c12b80470215092e098845e806729f40868032843b2a140dd81bf0d6609ac10e41ad870206b202cc7fd1489015602c8055067109166758d05106908f65428a0317d108e653f87751645088653d8551125e0fea047c34700ee0434047421d867a14120f1ce9f0af2078a066ca8702ca10b4066421b9d0e268c74440b39b7a2774059421590be27ba103c3ff14d908160a986fc83eb29f40868af083e32bcc74b41ed84ae18cc01641e994fa308c465892483cf2a1c224841e820b36a408241e38c5618a41b341d7936a12642fb41d39502221439341cb8fb21c0a0e3ca7f0a922c920d9c081020106c6202896a835f101435f8a96835b10e443541a7844e074410241a593e200a20d1ca7b127e13e42e5405f80be0f2a0cdc87b17a1065e1148bd2832312ec33f418f8a8e27020c3c1e90afa1e7a0c2c1650f31060e31b8bf282f7192c3364177927e13e424a417190060cfa0b5c87b0f4905a653d855108a505861f683c10bc5048e0bd812282bf3a9c2bc414982920fa2092c9f1024904ce24b8a92824f2a1424c83e2824b2d14442811b09d20cfa091c17704ad04266708ceb17de29fa071ce8717ba3a2206fcbf114fd03566de86650cc237446e9886d1b92219c48b872f019f34541ab40cb911e225c7128df90cfe2b7447340c58bd62cac22e4007800e2a1a05dc91717ad02ce6e48056810b03dc31c8bea80af383c02b404f94f6165c5ef4007800e10b2015c04f14fd001e00380ab0056) (q (ReplayFast.packedGroup 6 0x4c0e184df00ea1e1c5438165002a227c499800d002e06dc0da8a85001e280c3fe864d0dc60b7c3a28473000e12941be825d00c61e840aa8081042a0b54392802716f5024e6fc8add1c361a4434987b31316278c71785b1161a0d440984085950237ec16f84c515ba1d14239867f1c3612943498e2f0ae6278c391898b0f66250c4df806b0805007e18689331406166c4a68a8f0fba0f4c540885510ae26d444588590e8a0cfa00aca87002a10f200ecc2301e6280464a81090026070c26f807501c21e1c006801d150a123450187fd0c9a1b8c499830d079a007c59a82150e8a11cc4ba8084803f24cc07087670f0e1b8c065801f08210216252808c80e33384122401d936a0b7c2b44017950e059420f842c8027308c0798a0101c207ec61180f3140204240708ca7192a159433b88cb06d62a1c26f801714fe32ec65c81cf039200740068a8500262a1c211889e8027227c404801306aa24cc501859b0ece1b6436987870dc615440388671083a1d7c28981f31492042c508810d022a252442d8175096101c62a8830d06aa166c3b386e306ae26444a48a491421004e54082df063a134c1bc8132801f003c14c806f00260b52037ca8708a20e4a006c00d02da2a1a019ca770ac900360068a76804b1d9c2a88a230109007e45882d906661e82006c39d192a280408480e1001e10dc653856509be1fcc41b8a7f184619dc465836b00de00340498071101210540128a87002a18cc01982df04e225343dc843904fa007c49b403392660d542cd8767197232ec36c86d30dc62a042a8849901ba001442c8b61126e170c019839f05a60e1c5248a1081bb2a042a883550b361d9c65c8cbb0db21b4c41b86e3088226cc4da8a49148225245084071950e1064216406f85aa01bc14987ca80df280416a80e10212325421b8ca70aca137c41b8a7f184619dc465836b197232ec0e781c90fe60e74543837300e201bc03181d50862111420980071502085c06e843908fe14ea1b9ca87085a1062138c01d002e0dcc24c840516da29742ff8859073e09c2220c5f7090e27f2149c293150d037624c80dd0bfd10f65438435083110e63fe8767129a032c3dc401585120a3c16a400f801e005416a4437950e1124218ca87083e10b2207c71d0ab2103a211c29b053a0b5220dc3f915011056007800d0b822a1a208c3ff081f2d6444642e585ca12b21e6ca81023615a2187c21510be13d41e6425384a60c3a070cd2101c22d8a1c1ccaf01690d5e08d8a40831f03841ab410994fe338408481d50705030e53d892f0b2a063a010c7870efd007e00f8021003611fc061440b961e29ea204ca890932134a201cc0b06d90ff66818d1887f32a2424c82df0bf50e9e3208a2c82fb2a140be81f685c736f42c28b9683ef2a2416f88ce82fb2a1454382e302fa05fc0fb83a685c70b8c20c842d150d0e863bd887b0d8d0b8e5448a85150e0fe454083fd03b60e841718a891362121c3bd8a81125a03041fd8a7e87fb1dec0138a89074e075416a8a7f00c6001c3c8809514f90fee53d8a8111761e4401743f9950e107c21643f5997232ec36986d915290fce49783f18aa2175a1f7c3a115110da65408a7f14f60da419b408f9512126404743ed95120eac57b808e87b704f40c942478ece091a1e9c933098d0e663b380ca86c72a141cc864305560f4a0f5c1eb06c6227a1dec7bb0dcd07ae0fd81eb07d62a02123c54b077907f6055841e83d707f444f880903f6256c496891b151226c41f58a7d05c6221453f8487012a17e436e8a7b009e258c2de855101be26443b384f5156e08ec0f58247151507f60fd875713620fac53f848707da07f4543889f03f629fc1f58a8107b605a404a8a7c87b710b420f8883110a0bcc003806307b629f21f6c0c1066d0fae5c08a8887d311ac54043db812a29ec4e8827b07b50f8e3958784849f093c52b43df878a39da1eec9e5150d0f6e12f87ef06190f5623f8b5b07aa116c1ebc13b04c90f5612c8ba2863b2a0423f831c879b2cd440d439187222a121e5c667165d0f061148179012a084c1044133892e12440998427042d078e747869b03c50eb65368821085e064a1d2ca85088e0faa17dc11b05f50e8624c846882ab1c540aa870c873b2a1c0b685a2846b13c40d240e981d213a411a439993b62f9a141c8770daa0a0a1cbc56311c223721c9ca870b82133a1c7ca8514661f742f640c5818a2a12070c1d514fe3384070438b842612da19fc6470f0e1eac19f438791d624ea101c22f0f0e080a1c2c42f0156107a1bec4a509321394387432383b6176216ec7a307fd03c6544801106fa2a1453e859b14f62864326847f05be0b743aa895b0e9a1d640b6832308d611cc07880310a3e29fc0f984a510e21c3438a87e314062024040871f025a04041cf872486470b7c16a835885bb29f4000898306fa2a1416e848d14fd0b76008875906fa2a14501874d0002260c20e85090a26166c53d8a7f05ba1d544ad8a890d2e286423f84a508d615cc19181f30f5604ec27e810a870733dc2d28abe86fb2a2416f88ce86e7126416f88cc86e32a2416a846a80230044542842d02da079a0a4ca8508920f9c53e850702920ec41b2c0430215058e14e81628683121c2fb42cd9012135a152cc95099906ee1b28a8880130e74004418b966a207a0bdc42d03cd) (ReplayFast.packedGroup 6 0xd4c2168a8681971b240a6402d8b3600b2058ca8702ca0a52016ca89150e032c53e8165016224fc2a887670a260d2401680cd05da29f412380b7032e0b542de820b042222b4090812281971abc0dc86dd150e0594058893f025215445428767022a03ec13e80fd0e3e0d3437e8153085a0e6420f84fb000e0c642d480cb068a1acc243813d011104565438165085a07f40cc8a7d0162144c27c8115048d0666543842d01621abc0dc81650f321ff453e893f0252154454287670a2608a40f58247022a045c27d81990dba12ac47d808108c20d5a0ccc2750e4a00141cf83b1059616f43598198848f29f411481eb021506660cc811d07ad08c66e2800d1b6106e6058893f0ffa29f4118851303d60eac25181b881632a242cd80b0840b1b7438f8205048d0cd612e806c8163130454381650ffa24cc54082df085a07f42398acf094a125c3cc841f08862a1436e86af0fc629f454087670a2607ac114810b098602c419a8725073e1f5404086ab0e1d130e0d68b2889832a0416f83aa869b1eac13a86fd0a96054c1a64217842e380a016c29d02c600b427d89330b99052e0a5863307b512f651987e2896b0a1c3a244b38a1e1cca251c39f10750ea61d487bb02c111965c38440886f36c421b4039950204e415b80390809117e24c85f6886f10dc2324399927e0e62173cb7708bd0aa65408dfb05cd021e18482a9010d12862c18a8682030c94194810087e72ecc4d843db913a2a1a0dcc28712420bb45444115925e166c3b38115037104a6095812907310cd64d78246816304ac0584321904a20c448e431b951212642fb4319929617c215bca8104b611fc19040458776011423540879502096c23f83188107020c0438334856729fc51182b3056e0f6c2f94115822a0fca0f8c619137a186c0f841759c361a2c717869313c605d2036c32112d60c6c53d806d128e1d9c2e64351885a0d4223cc49108f217ea1f8c3fd19c609121ccc76707e10cee1cc8a7e866b0cd457b833a8837121c511841a8937172c0a9866a891f19a45ab448b885e079a244c1dd0e750a6614c84e2890736cc2bd447d8252207223ac8870bf111a61b68b77137e2b1a004c4a10011051e70781468193102c0648c948807329c201446780662e82232cbd5088e118e4dd8dc488bf2f1443043019512127c180445583aa2aa21b2c28707dd050e5438633113d043e53e810f06c905060a1814108a9102e20580b515aa287401943db84320f6a22ec1c301690c1e0e18b76828b02044b387050236051449082a3060e17da156c25d055a13c424a445b8e9e1d5c38644598236171222bc7c7125a2082092c7c702490b664a682d888a7114c54344558f0e1c32229c43508f908e653f8551144608e2228c4f91266206a226ccff019d01460288a3a889712341e640f381e602d456a8a1d17b1100e2018caf15aa032464a8bd88127194c049401f803e29ea207c71f081d05ce2018172888f378456e44419bc22b8221ecde10cf110e66ef8ae080272774009443793ba372a218c91700250bf617e8cee88470bf4678400b85fa002a163c2c719dd10761638cf0882b0b1c005436d86da162a209c36d19d9102e53b857686fb29dc31740f381e615da0a7c9ab029d09c659d8270866f0cdc53f42c185822a1a1b9c37315010d261a48a86843f087c5424247848e29ea18ac31514f50026116800881d7287c4c240e981d603a2186c49f06f9010607a8040804f02ac01341cb8ff6072a15ec7ff06190ae644482b88127195404982bc880703cc31743fd99ee16941fe43d194fa308c4658172875b2a1c45683ac879729ec53f87750aa21e3c27685c6811302241e842e194061ae4170827486870d0c54043b186a20ec21dac3ff031610421a1c34312f50eb6091887d083d08ce3f283ac8447088c119887c8727207440d825d12a10e1e30e86170fcd0de65018aa486df1cd41b74373944614e20d8ca8105be06c21b5ce0f11ed0d2621681650b6d0cfe217842b10410c765888a8885b31ff43eb42c594fe153c592429994f613e40ac429395120bb42fb405594fa01dc02a88be850f26d454441ff8ef6166c0ff427184be18c41e5421f8c9a0aaa10bcb8715c626ec30441fb927e08520f2c9b7137221520f1c25d103d07463e185e911de0d2454041cf87fe100450185090e49072653d854b08a5049e327864d024d06e653d859b12c5053e0e8814f04ad06d635c8b2713bd05d64c581e282672a04017825d0a4d042616a852281bb121c2ee40c9994e12f41c14093848a2e3a042ca7b0b36102a03ac1e503721aea013c513058a115200fc37b0c0d007610f89e0803710fc2228a9280330e7c5994017890e26c200acb070b15004e32f866313763722006ca7d14fe004c61180f31402042464a81c309be01d45438165002e3b44006801900360a1c1b68c0b0762019406483b4801b308c0798a010212038464a80130386137c03a8a8702ca227c211800f0ffa003454286e3003e383c61180f3140204240708c950026070c26f8075150e1d9c2cd8165002a007444f84231c6e0b24163800b19e21954038818f0712003c6de85850cca36a448b8dc91bbe19e42168e771266003400b81b7036a1ff47538e87150a1b8c0428551004e250c2b080770262142442f8b2d1665009e0498c2301e6280408480e1192a))) (q (q (ReplayFast.packedGroup 6 0x10943fc805901fa21bc1a284870c6226c414981ef03b6077424b8061063e21d4594873101020cbc12680470c060c1400082ad04bd00ae0098a87151205e41a88043150e338464a82c9058e0ff421680130ca6169467b865703d639dc0bc8353083e3a1c0038a89113e018c3cd8dbd1d4e3254164842d041e3b4453e8c2300560bfc05b80f31c6e00340cb86a10f6e161412883890772199474b805680872a0409283eb00ce076c0f98064805729f4107817906a20bb41ca8b8505fe08a4107816300c2093c16a4013802629ec3b386dd150e2a240f581790b361ff4015874f02d22a0420484d307d611fc16f8a85094a076c0f981dd0fc6279c49984f903920ffc14c87e5085e097402f80ad00d900ae53d859b00261d9c36e802080272a1c670837d058e0ff432985a519ee195c64a840b19d633fc0678389002210b453d86dd15123b4473b81791c1e1ff40098a811bf6131420483eb08fe0b7c5428e8703b6077400680d51d4e03940a18e37126604bc0654013950e33841be82c707fa194c2d28cf70cae32542058ceb19fe033c1c48011085a29ec3b386dd02f2383c1108551125e021409884fb005601dc1a98ea70f36227c20f8a851d0e110c227800702520974031801315120a7448782d51449004e71b80431da22a2473b83eb04b6003400980b2808737e46708c0b192a102c6758cff085a29ec5448ed11cee05e453e8c23008616c4044849115ee032c0068bc506b20db423d811e81133b445448e7709a6037c6fc8361110e38dc512800d019501de53d87670aa2021427d8a87002224bc11087fd085a05e40f58a7d008608a4169807715320992015c5510ece1b74002834513fa1eac09e8487011200aa03bca7d00ee046408340df8bf617e424381ef14b6037a05dcda91b7a161405d40e9925a016201cc7650472071c01c828101d2046c0a3410f81421b743b28a4501ea03f42a7871f068a2b14341832681d736c417140c79726183a05fc2f1050e02fa043ca4901d5003e016800e80cb2a0416f8a7d02ca10b41a8847f06860ec41268255036201940df810f018e021a0acca8905be11ca0a3c0e90396097a0a2c93505a504be53d87671d2e3a64094840d000613d410a8405066904a64de871f14f615844de81bf0a96056427d8318824b083c54082df08fe0d0c42941179c1e189407f8e1a8203383c346867f1c3613146fc843681ff10e423184408197004c02d84bb02e9031658d83cc817f29041cf8019008e244205ec3ff154209d2021ca7d0086047412340ad94fa1014021810081431d9407b80ff0305022e5428a8905da1264065820f08be2eb41df83c7076e07743db833c80b736f4128805a810f0c5c05e80bf0eed016e2c28bd4801f003c5444051801e2a22026ca8708920d22007c12f03aa04bc01c8a8702ca003a01cc03914f604bc53e8a870a26013404b80a100fa0e5417687fd00a22a04464829b05a9013601c8a7b025e29f40268a8105be2a1c0b28a7d0a2610b40d68473159e107c24b844310ea091a028c63b0eca1b8c49687c7129e1f92026c7fd0c761d94371892d0f8e01343e38a8702ca12844a787e4809b2a14140804d0fca04944188a40809b2a1c3508a8715660a2416a4045897a06cc157403980721ff402882b9011500e60978a7b14fa2a1c2898039012e02841ca82ed008a04bc0268a8714fa29ec01c807d072a025c04386f70f8e143c246820f00b5021e5118a7b0dc62a142d480c4808b2a04464829b05a900e66de812f181a29ec1be83d108ba10741fe818f001a094420a86550712004c2c2809f1c1e3a9c71b803914f62a1c0b2842d083e001c1e481a9154d00e65408dfb098a2f5433f8e1b1c5e278c1d180391b5236c46e28b87015900e654082df150e059421a837f07b60d440438039008904560a389c4818b24b454387c70ffa059437184a109ae04841ae8115170607b42af404d809a1ff402882b90117099c2594051950e05945428353085901360978a7b150e29f4289804d012e02841ca82ed011604bc10c8a8714fa29ec026807d072a025c0fa851301421ff43e380510dee1a9c374850f00b5022e54088c905360b5202dc983125a288c17687fd0dc6046c12f81d304f215242a088c90c66016c34a823280a324b45438a7b0f8e0bb40b28a8509ae1264090835d053608745c18051033a095a026ce0f1b7a04bc6068a7b06fa0f4422e841d07fa063c0068251082a19541c480130432161404f8a8702ca3a9c71b808b0a1e29ec09782190ec206bc353804d14961ff4374892d03721bdc3b4835704be21044a4884503a6180c25782df018a0514252821e81172a046fd84c517aa19fc70d8e2f13c60e8c0568b87033223b2026c7fd0dd224b437b89830f8e2a1c289812903e602e4190811701160064536881f0326013402d83bb156506e63e38a8702ca12841a9812101162084418835682531ff454381650dee02e417d8841129221144a98967025205ec06241af950e05945428353085903ae49880ea815b3b44540836b138a07dc056419995020b7c1bf803b08760adc03281ae832f1074038818e807f12ec21b868b0d2600fa0a9c9e31da22d720a6c3c5000d04be53d82ff14f904a638c80eb095d048621783528117045c496808a822b04bc23e40a1853a0282066c87b16c900b60168a8702ca) (ReplayFast.packedGroup 6 0x1ff44aa4125858e022a08cc615095100ce6538c9500660462079ce231c4a212c04488f301e60d9a08ccb7711ca0462091cb610add0486501864d08dd047e3e389f102ed04666058a7b16ee1fcc1b6846901fa15ba00dc4270036107a089c4a7139901a6284806881930df4064411185fa0ff2087c87b01a9016634589c70d2639ec34e8e8d1d42016206aca3301a904365b78b1c820f36f45468585013e2a142538e771d12004406540e58afe021407240979c061f3c349809681d70b144f884bf1119032e1288db1020237143498b870d32045c06540d58fba25341cb409793c6385c04b40b38e3a2d3a058c2770639012e04489c70095025e4e380268027004c3b78a7c80f301fc1b3405188a20c441ff404d8d320352025c9d700f1009e73b80b280272a24000804b004e004c0cd4027950e000402687dd129a29f4025887b0dba28cc1cb81650ffa066c04b80b114060d241ed8855004e0d7c02283fe809b2a14026404b95122a0416f8a7d0452000453e805100962a042398a7d07360cc4599405195022a2416f8a8900a22a0423f8acc80a32a2454082df00a101b60e1838280a32a245408473000211fc0288255065625aa028ca89150e01b454080eb08e629f40f58371008e0142079c07f147a2672028c7fd0dba00044a687dd14fa0cb42488331166622fc117811300a2088c0fe885481d705e4543403580fe00d202cc08900b1039603f836680db2a2403682df150101b65448a8108fe01b202bc1c300ad01b60368a84816739ec05940df8cfe1f3c349815281ab022403cce9f00b303541b34013950e29f404b816502962edc1a4801300f20bdc0ec8059089e124c43a40cb8112278c065836681af3a7c01a80d58af201fa065c99f00fd02ce73b80b310e615e403f836709021a7405a84a71d0d02fe73d80b2817b36f42c28664817338ac1c640b789721a6a05ac98b0d3502ce4c58e90815b387471840a59c361a32050ce1b1c61002e00586568117105432a40899da2189a042ced10c5501fe768862880f705940bd407785ca2a22037c2df08f101b622f8a8880cf028453f406582ce0c8a030c40b0825017e43787e6808b28cc022405994fa0e5445f405782e602d202acda901d5014651984bd05b9010e4998410807f166c0cd83d3096a2a0201cccf70b4a1132015c22b0c2a07c2008c5851b7a2a3404f8e89094e39dc7688db105c603fc154859f007e07dc6fc400f909a2d044284009885e107a000ca870002002454286dd001e2a0451181790f8e0b3449680110e920d4c2d488b107fe0cfa008ca87000200ac0078a8100122a1436e8a23002221bc0508a8702f20484540892d09420162008ca85151205e4166849908920f9c0f5808b0ca200444d980b9073e0152016c3c9154d00260048a870002003c5408a89005600b40c286f70502260c01c402d82f210b410783db083e001c1e283c900c626c43db82d4801f003c22a8a88801f003c2048a8480271094221841e801f2a1c0f58a8900560fac0ed81dd0ffa07cc0f784d3094a0b7c23f800102f2003c02886dd085a004406a8a7d03fa00b413e81f500260c54035810d073e1d6c3a788bd07c6015c39286e909d6046a016c02d15120fac0ed81dd01c900b654381eb00562a241f581db03ba0b7c216817914fa07cc2698497092211fc0108001005a288c20f826b00ad00b6543802b15120fac0ed81dd03de0b7c21680d50dba05e40fe87fd03e611fc000800f00a200b43b2863b04d227c40ad88b107fe02f427b8392805b0d44421806504b206aa007ca87151200ac1f581db03ba1ff426984a500020cec0bc800f05be102401686dd085a07f44998a7d008622d44bc8b0280870ffc05e8851061e035c12d83bb0d420c12016ca8702f22a241f581db03ba01ba015c0010dba00b4543842d00561bd2016ca811446013c1b4402b950e10b40bc802b03ce2a12015ca870ffa1b7453d842d000205e4544840909a60fac016833b094a076c0ee85c1077607f4499830f132a02f44bc88b4804310a424283810715004e53e81f5028a0c52000c00100132a240ea8a8703d611541d582f31502127c1d787fd002605e41128209041a26c423d847114fa01fc15a8123001221f420f401394f60cdc2cd875713fd00060098a87151207ac0bc8a7d0452017c543801303d629f41148a8902f200043508309082e0a24221844f05aa0f044d88477036e2ca2000c01300560084000874f150e028453e82290dba2a240f581790086126424580e904fa21bc38f8149090e0ebc37e831b03b6020405f4043802629f417f8a8702f22a14015818500261ff40108001008629245258a7d045207bc49687650dba043c58489eb0d0a2d843b885fd129e0d1439087d10fca0ce4280812b014a223c2ed405f9502134c1f5847f05be124424b81ef03b6077402b8111022621f420f844302461ebc25b40579502093412a896b064a0ca445f4043950e10b2000c00100861bd2010c02b150e00443b286dd0041010e0008a87151229f403e892d05da2b3c0c280a104521ff436e81eb02f206ec030829b053a2a140f7820d04260c741ac8497090e21bc1ff87e5083e0eb43dd8443056a2ca4040807b0a26180c31984010e5a09ec4838b4280032a1c5448a7d00fa24b41768acf072a028411487650ffa1b740f5842f0852)) (q (ReplayFast.packedGroup 6 0xe4670812506ee199453f81d5058e0ff45c781db03ba1b8c53d889f0286202471b8033005621ec06a8107150a038403d80c8806700e43718a7f151207540118a8101321294269402b927e0c3c06340238f3616146de8d211b520df401c8a8919c204941bb866514fe075416383fd171e2a3404f85a519ee076c0ee86e314f62a1c753802b0aa2008c07b80fb0b4232540068db100aa040408b8ae71cee050c4de83751c6e032c4f18e87004e01ec08a8ca7020a1fcc233402394f600ac49f8ea70f3616146de8d211b52302c1be80391512338409283770cca29fc0ea82c707fa2e3c546809f0b4a33dc0ed81dd113e050c4048e37008e03240708c231b620154080811713c60e8c0258da90f3636f46908a7f00722a240ea837d19c20b1c1fe8b8f151a011c06480e100aa36c408b8585024a0ddc332809f0202076c0ee81431c6e278c1d18a7b150e05b4216841f1846227c0158ea70b4a33dc08f800700660f140318aa305aa04140118115019a01340b383f91d0d012e0138115020a2a8c019801509f2048a023c0391512076c0ee81431c6e2a1c0b6842d083e227c404802b1d4e1e6c2c28dbd1a4236a41be8ce1024a0ddc3328a7f03aa0b1c1fe8b8f151a027c53d807b150a3a1c0238809085a154449f816d03aa1b8c511811f000e018c16a8023019a0acc10c8bc3081d011e73b804b101229fc53d8551127e00e454486e30eea1e440d1805114fa269c0578387045206240858839008e018c16a404b801a001c065825d00c63a5c0fd82d50772158401186a880573a9c707879b0b0a36f46908da906fa00e45448ce1024a0ddc3328a7f03aa0b1c1fe8b8f151a027c0ed81dd0dc629ec5408dfb098a02ec01580f701f6050c0ac81f7137a38dc2528e8701be39dc45a8979025d00ae3cd8d2114fe00e454481d518160df467082c707fa2e3c6fd80bb150213147538e0f0b0a36f46d4812506ee1994546809f03b607743718a7b113e050c0ac81f7101238dc2528a851d0e24cc0258055001a038427c87750192051c61183b507fe073c02b8e7708a2254c61c80df13ea00aa026c02713ae044c02640518eea1a2402840cd885a0f240ca40438ffa010a063c55114461c1c066404b950201840a28dfb1c06058c1d18e0f1c2e131452f80270812044c743804a815f269c2cd850a80c3383c26287ce807300e4544405380c233fa01cca7f00a600e453d89b107d6121c54086dd006d00e6029803914fe031a027ca7b12661d9c5408551009e16f443d81310f3a02bc0b0842d0302097456240c7964229ec3b389b1090e1e6c3fe80c706ca240436e8a850172073a063c3eb1502013c4d8848714f628941de8336818b031454040b994f603d407e8ab8811b094c53d405387d62a1c53e8a7f085a05b401c841f0cb20864540805314f62a042a880ab126626c424389a9017224341b2847501a2221411d8131150a1294325808c817326c42438a7b1502154449983fb026616540a5408d94f62a042a889a9126609042f286f303c21b7c59d827501a21eec0ae404194063a644de89990081000e54284d5011a18d4001834707a902662b1871f0cd500e653d8039013229fc2cd89b3057a29ec2cd8767178e19c422c8a8108d502be54086e507521b9a04cca7f00721e6c53d88f10bf22abc2528499155a0d642438a850c9a1b743c381550fc61ff454286dd039e240c19b403994f62a1c216816d09fe00e405c8a87007205b453d8a7f155a2a042a8893f14fa2c7c04c80af150e29fc0b68a7b073a10b427f80d6815f2a143268a33015e1c3a05cc94d123221ec14383e8815f26c446888c701b900e6543816d0f3610b427f8a7b14fe053473b8d210b0a36f46d4837d1c1e0fac4d88ce1150237e4243847b058e04942a883770cca12ec1ce80d71d0e031c53d8a7f0f362a1c0b6842d09fe0e7406b8e87150a0fac6fc8dbd0b0a34846d4837d19c204941bb866509762a042a882c71362121c707814d1cee0c040ad8cf707fa2f8c01c85a51b6201540808a8d022e0dd453e80af0cb208644d48c2302922a8c0828ea70171031e71b80ef02a629f46118cf707fa19642d28b8f0432082c0298a8d017626a40528693018e29ec2a88659043226a449f8229025207fc4418475047604c459d84a5072227f2063c0c9029233ac5518be3020a36c402a8e050c1a045408b8e17047e275c34e80c7045a125c23a834e818f3a1c08a8e7b10e63a340728e9b018e18420a4ca7b127e302c00a8033187230dc31b838681af0fac540893f0aa226c424383ef0136035c44380ef12da23d41a78a2504860d2c11787bb04be191c4d48b3b031a2f6c4fe40d787d62a041f7809b110e052205cce031c2e39dc16b860d004e2aac05c869d1c463894425808911e6035a0a6ca87085a05b420f83eb150215a408f888705e605341ac416784322a042b4855100a6220c08d8b3b0561058e70784c505a1056e6758a7d015e03220a9c49f0bf20bc417789ff13562a0a0a5c7750aa226c451284870f761fdc4d440599c1e016209fc13f14f505260948a7c828f29ec2a5871f093504fe27a813f0f1a062a06bca3d01ad0516262868a825f2a144e788e2825727a414140f38dee0de2025c9e30d160e8c34c804a80b3380c08b8e171d0e2a1473b89e315561a740798058818f101c06341298f9a) (ReplayFast.packedGroup 6 0x37ec73b8da91c6e131416f840907d6134c6708a73150a3a1c25282fd0c9a280c1fe865d0cca01ec70781910d2601343c3875b08b607cc167812d0f420554040851300321c92026ce0f0b0a36f45448dfb150236a46908b8f017601844f18aab0d3a01141b3807f009a20f44e38e1716de21840708c23080501ee5428a030c9a12943fe8959129a0cc41968099071e1f5c2898b33045e061a024c331065a29f4024895c80f304d453e4077812a29f2036c09514f9012e4e783a68003000454440359b7a0944036400f9c2e02b44f183a3138e02dc4eb803480071f3c02a400180060004543842b03ba076c1dd82c2800701dc03c807714f611b45408a7f0aa20ebc0078775135218c4025828d00060aec12f8237052101e657b8079090e0d6203cca7b0576000c5018af70c9a11ac53f8a7b0eea000c540804b0aa226a4318811b04be0a3411b87d913f101de03b8079150e00040ee81db0776290a03cc2df08d501de5408077150e000421a816d07b6107c153800680ef01ec24f8a7b14fe2a04497807705e20bbc443807880f70b7c24f81d50bf101e6543873514f615440008453082e0a3c09986c1075d01de24f81d50bf101c60208b6f00e1013e027842280e3385c056805480df1f3c0508e231c4a212c70b88f3158e0b9c5b7406d8b0a00fa02dc483042d00de01b8a510085012e53d8a81125e154444285dd048629ec3ba85510dc2012c31b871d0e01012e53d892f0b2a092c0614035808e012c01a405593c60e8c34c804500aa0d9a02cc047009601e202bc9c700fe20f402640559556011c03f4003800629f2028c2ef0491013e1be806d01910136750815e80973a7c04240479d3e057a022cea70111010e21e80a4808312ec052403f813e19fa01cc43d0cfd00de21e868a80671e6c019401b80362a1a013c0b314fd00961838014804701bc54440039512000c0008a87150a290c147828905aa023a007ca7b14fe1dd44978551110e220c442847506821b8c00740039502000c43d8a7b125e009c53f8a8515121264543800108562a0453d8a4302da0a3c1448417063a0b5417882e9075e0dbc09c88bb07b20f3a001c00300022a245428a87051600da001ce371c1e008c6fc80251a420df4064841d19c209145c78093150a00040138285017a12ec73b8ceb14fe2a24744817d050a129c6908a871d4e290c0b68003051e0a2420b880b17c60b5421f844500b626c406f8afb122900de17583dd0912026a013ca7b150229fc2a88a8515122a1c00082391446290c0b6828f0512105c49782d506ca04ca012ca8114fe1b7453d87670aa22a145448a870002290c1478289125e166c11082d502620d941f94023950e2a1400081650941004642386b4801f26a41e58631177d000e54380030512290a001c8d900060a3c053814e8007236414781a680032a1c53d803900220004001800f15122b7c371803f00ee10b43c48a81083200dc53780e6801f00e40088001150e2a2400180231502066c3c483db085a29bc21080e7001d008e01c800315122b7c16f84ac801f000453d8a7f00221d9c3cd80390dc6166c05c82d88007000453f8011038a2a1c0008a7b14fe000c008859b009d000e1ce879b14fe00e4371801100022a2416f847f118202640e282d8800300e454481d50f3616146d4837d14fe004400080c9083a022c5448039000601c432e8197086236f4546809f04fe383c3718a7b091e1e1c38e8641001a1e8438b8db100aa040404080ff022e008c73b8375004a2a046fc893f1c06385c0208a03001e00e4544802a801f38dc2cd87fd13c616f45438ea70342016401381e51372271c53e839f001e2c34289811d0205010654085510dc61e1c3d08767008238dc022404185da0ccc0e04025894a0562011c02515020b7c37187870f420ccc45a4003951200e40ea8a7b0022011c2cd89330f360d5471b802315120df453f8001019210740458e0f0ece16146de80391b520fc432e818f1d4e1994546809f008639dc0258a7b14fe00440008047150e2a24011879b06aa010c2168e770ffa166c3c38205039e0e7c2c28dbd1b520df4064841d01160fc432e86650072063c546809f1d4e193471b8a031c1e1b8c16f84c502b207dc2528e870006010406f80cb017600340b48dfa80972a046fc855102d202ec098800d014a145c02a809680871e6c53f80110ffa29ec2cd8787040a073c4a483ff0c9a24cc50182bd0ece112c043808d027e010c16f827513d21f4c17a835b03a20204151404780722a24015c1dd03b6050a011ca8906fa29fc008800101921074045879b14f600e46d48023150200ac71b8169001a0754022c2bd0b0a36f41f8865d031e3a9c33280c5020d00ae544803903b607740a14023950a07da008c03915120754015802314fe1eb43c187950c8229ec3cd8a7d150e1c740ed81dd0dc605b400887dd1466280c0a187fd129a256424e851310b6217421683db008a15441d08b4717550116540804503ee2a02022c47f06c6018c0ac89d1065a0112008c03915120754015802314fe29ec3cd8ea70b0a36f46908da906fa338409283770cca0b1c1fe8b8f03b607743718a85028638dc02380c901c2004420d88b4808f2a1c03d402b80461e6c0158033950e10b40b6841f01560b62015ca89150e3a9c011879b0b0a36f46908da906fa)))) (q (q (ReplayFast.packedGroup 6 0xb7c543816d041e0564204847f094a0aac53987d314fa025410184cb024214243d540298026329c03640219b52004c65385a519ee002c690837715120b7c543816d098a383c71b8e770f361ff4216840908d636f4670841f150a3a1c2c282fd0cca0ff45c78a8d007e1a4c03a804c802f00e402f4015951207541f6400980122a245438a1914f9002600a804500122a24540887b00422a1c0b68029005a10bc00b8a8702da143200bc38505b1002600b80470e3a005431c8045150224b4543816d0ffa00243e38b83041e2a1c0b68060805b2a043e3892d14461ff40394009885e19044c080090baa001c368802c80c32a1c21680cd0355011e5448017150e00540b68045150229f404a8061041e080c3fe892d00d2011c3a48009000e1f1c0b68989019a253c2c8407b891a03ca023ca87012a2a040b6820f150e011c0048303000e00c406640698ffa2a043e3892d144601cc09b8457050e22342ac88d50a9e0dcc0ab830d0bfe0a1c38b86fd0c8e2a1408d826f0161018637187570a4501160228a88808f002416d8063000d0116204804700520184320871d150a3a1c022874f0eae1c54252815880532a1c0e28029012a29f2030ca8702da1e62023c409008e00540098a851d0e1934034823d140603e402287490e9e1d5c3ad812d04ea1eac47e81510df901160098ca70192108c1f88dbd0b4a33dc6d48d21171e2a34022886114ca33843d440458b0a36f46d48013194e169467b800b0192108c1f8865d0cca1314707803f0ffa005428d8a8702da38dc232806113c610b41d18045083d011e0098015008e1d243ab8409150a2594326896706f225e4269897f094a05042e340479a42011c543816d0f31011e20485851b52004c65385a519ee002c1bb8dbd0cca1ff4543816d002a38dc5428e87047a146c70780c9098a108c1f88ce1171e1ea45468a65007e2184232806113c610b41d1841f008b1a64022836700fe011c4eb89c71c2e01e65b78dfb00eb24b40444069950e05b43cc40238806008a014c20f02da148c10187ac802f004c00b86c3002a191454289f10ffa05f42048a8103a624b40148457046a01263618645150a106c1d3864112de09c40768829105601d4237867b045e05bc4584017809201a454481d5002a2aa400b82f30c450126034801513e201240748a8080932a240ea83ec804703842914021944624b43e3816a803329f404a8a8900420fac20484d305be008c37181dd03b6125c03d80190b8205fc3c9804880e31c14138406d9a422e3c670811080d300544f8806d14fa0254543801500261934038892d0ffa01a40d2407195020fac20484d30dc61294107816d0f361ff4101815502420aac42081ce80db2a1420487fd150200a449680698d0e03aa032ce89150a383c5448a871b52016c70b80a113c60e8c34c804506ce01fc02389d7138e09b4523860d074a041200aca87002a2a2450c8a7c807329141c281b4806f24b440087bb00e5005600a8a86806722541178078803315741b8401582da083c0098ca70b4a33dc00580191cee36a471b8a890f3636f42c28015150a3a2425380330b3e01b40cd8d21040233841bb82fd0cca0ff45c78a8d019203844308465006e102402a8df9021900ce00a8a85094e3a243cd858502da10b420f80ab1b7a1ff40098ca70b4a33dc0058019125a39dc6d48e371c1e10246708df905fa0ff432e8665006616146de8da9194e169467b800b19c20bf41fe865d0cca2a142048df91c1e129c7448e771c6e00e467080cf0f52032201cc0bb00ae010402a87cf01921ea45328d2100ce1d6c0da85168067001c06487a9019e022c05d886100e10056544816d041e006400a806d021e066c101808d00650056009864d15121e6c2c2816d085a107c0558dbd07b61ff41078ca70b4a33dc0058019125a39dc6d48e371c1e338417e83fd0cba19940448df900ca006449687fd0f3605b4216841f011237e42c28dbd1b52004c65385a519ee002c67082fd07fa19743328e0f041e39dc71b8a7d1846025420182030f5204840678509151a02ec02086930072004c53e8095040604842848cf719c2308c20187a9119619342d2892d14ca2f146908a79002a2c840338a490eb6292c02c8c0d0fce0be451484f902320e6201cc86100722dbc70b80a113c6010c28b8067074e080410d86e300b10196003806301921ea40678a8d0176022c02088610d2600e45b78e871c2e0f84050806513c610cc02182031c4638944258b0b11de23cc130826305420a7c01887b70eee017409e83c300d212c44af89b10f561754371821b0e2902363d6820081170974544842d02da083c0068a651362348453c848707861d243a7875b04e616a445182068087383c01c8b6f1d0e385c253804281132a24216816d041e11fc0ac82df07d6129453981dd03b60164003825904aa0c2c1898257086600c406d805d052d0166009864d14fa025410181210fc6055428487e680af2a142538e89151210dc02080550f9e028470b8b6f10c236f41d283f7074e291a021c9c7016a02fc02c40399c1e111c0218e0f0072385c2c28b6e80731a4c70780a113c601545558e971d321a744ed840d008a257c02b8366800700e4232800280332a0400c84551511021636e857280331e6c3fe85851b7a2a24540847f0026329c2d28cf70016) (q (ReplayFast.packedGroup 5 0x2a1c00681d5093e17e417782f10e76264c1138a7c801b2a245438023050e00646d48d210026329c2d28cf700160ddc0b680290862083c00a8e0f00062a044968df91c6e1ff43cd842d07b636f405d841f0b0a01dc54680410a46080c371800d0a461b8c009820f02da080c21687e3004e129400385fb00c60f0c3db8108801b00b4003800d00c621840848b6f0062385c030805d015a39dc4af89e30d26010a016c01300b20484199850900bd008e0b6820f002a000c540892d0012004c3fe842d07b62314491841f0a46080c53e839f0dc6008c13f81df0102009c01780630106204c08440238f3616140018df91b5236f400985a5150224b400487fd118a33dc611802310c22dbc0b68029017600547078e17015a3484653800b06ee10c40208e3713c60e8c546820f040610b420f83db003200cc2c28df9150238dc01681211cee142428b8042806700bc03181090062018402e8e7712be010a013c0330cfa009a00ccda91a42004c65385a519ee002c1bb816d005210c400a8e0f000637e45408e37150a3a240be852303b607741608dbd017616140208019001a21845b78e17015a00d40eb842d094e107c01bc05507be001a01ac01302fa148c0ee816d150a076c1608585000637e46d48dbd003200344308b6f005202ec00a8e0f1c2e02b46908ca70b4a33dc00583770862010424c8e89041e2a0471b842d094e107c02a802f1cee0f243c587b705d100660018df9002a383c6d48d210026329c2d28cf700160ddc0b68029086205f429181dd150a076c16080bb008216146708a811c6e29f461188cb0046015c00c8e771546047c054402d950224b40e98a230f8e27c4025803702e201c200cca85094e3a247078a81125a37e46d48e3700b6019470b80ad00aa39dc0e987c713e21ff424a81710092115a00ac009000600b45404003802a000c00c8a86805b25343fe892d10f6248a001ca8905be000c0ea849f0bf1008602988e510c5000e01a800300422a2416f802d150e05b43cc402d805a11ca01aca85081100b650187fd010e193436e8787094a0d6c2b981550f421f4c390871b04ea073c28089c90255000e009864d0012008436e8787150e03c43c08c9505922a2416f8ca70b4a33dc00584c51c1e36a471b8e770f360564204846b1b7a29f42528ce11d0e00342c2857302aa1e8417e886101921c8c1fe819700d619742188a8d142e000a010c021150a1022010c02d0042146c6d48013194e169467b800b1a420ddc543816d151200a421882df098a383c0048e370f361ff4216840908d636f420f8e87001a16145468861006a119403c800e805b0084009864d1512) (ReplayFast.packedGroup 4 0xff432e8dbd0b0a19940068c2308061ea406780bb0082220c442873d050e2a2436e892d1c6e00440018df91502002443d8e0f1b52004c65385a519ee002c67082fd07fa19746de85850cca003461184030f52033c05d8041151a220c442873d050e2a243c3892d1c6e193403d874b06f20be473b85090d26003c64a816d085a2f640e6841f00de15842d889e300aa010c11880e280232a1474484a706ca12640eb81f90682004464a842d17b2107c03780368023019c4378016801f1d9403386310fce03f41a240098ffa004c0048003150224b400687870a2a246c3ac800f1512049c4248010801f36a40098ca70b4a33dc0058009001a255c606804f01920fc432e8003150224b40f48c2314fa232c01080cf0862246c3a385151bf236f405d8585129a249c4a98e0f008233840128bc510c22dbc0078585000637e46d48dbd0b4a004c6538009150224b40068957181a07a467b80c9184629f446580210a2a25346708025178a21845b7804f07e2033c05d8e0f1c2e02b4005865d0862010471b89e307462a3448d87590b5a1d1c3c3864d00f61d2c50186bd1cee142400a8042801f2a142538e891c1e385c0568ce10dba169467b892d1c6e01540078e770a66021c51188b107ea03ac1528064802b388c712851711de06f41a2400d9512))) (q (q (ReplayFast.packedGroup 3 0x29f44d8801d045a0014243847708f6003c542886f00360afc03386b906ca0dec1f2827501a624bc121400b94fa00240018a8100222a145448499001607ac0b68435113e107c147843f088a0b5418e89b1003a23c423b847b122a0afc00f40118012000c002c0130c9a2a240f5816d086a00ec10787870dba227c20f828f05120b544d88487001e19a43b2886f05f20b843658681000a067c4d4813b0765003e00383c304e500260048a86801b2a241f5809107b9002e144805080130304544800301b2148a001ca871512000c50c8a7c80071ff43cd80031bf22a04004887b1c1e36a40098ca70b4a33dc0058ce105fa) (ReplayFast.packedGroup 2 0x2a0417689b1176224b4016800f0ae6001c01e855903c5002653e8a87000601f4544400580062a1c0b68a8503760f6a001c0050012000c54482df150e11ac0fc800c800b2a245438005143229f2002ca87151200240f5816d000610d401d820f00261e1c36e8a8100161d6c44f841f051e0a2405582d517ea)) (q (ReplayFast.packedGroup 1 0x2a1c0b68005000e1c74544830107b600ac04e8bb10109001e0028a8702da000c051820f040610b453e800915120f6c015809d143220242db8ab10dba) (ReplayFast.packedGroup 0 0x53f80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080004000000004000024008000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080004000000004000024008000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080004000000004000024008000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 98, 101, 122, 158, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080004000000004000024008000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)

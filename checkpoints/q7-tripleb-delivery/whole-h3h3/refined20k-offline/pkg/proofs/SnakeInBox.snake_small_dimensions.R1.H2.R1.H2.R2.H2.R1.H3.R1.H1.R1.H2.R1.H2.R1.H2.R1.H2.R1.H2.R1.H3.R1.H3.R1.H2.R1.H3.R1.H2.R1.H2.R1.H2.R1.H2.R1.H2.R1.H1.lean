import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15787e)) (leaf 0x1e22c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629c51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141b3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x115195) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61d439853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846e8a1)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c43786d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x1422744a81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc578a7) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16228448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7506a)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18ff1862e)) (leaf 0x1e22c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x63e)) (leaf 0x1e62ec59893)) (.fork (leaf 0x104159) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1021c434831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(finish h)⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e821) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x1141a1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3446684d)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18bf102ae)) (leaf 0x1622b454831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1101d9)) (.fork (leaf 0x1021e434839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722d459835)) (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x104131) (leaf 0x1e639471863)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f4588ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x134838))) (.fork (.fork (leaf 0x101153) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bd)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2644a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842f851) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x340380600a113826048020) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x114197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d452835)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239471865)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10c145) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122814))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea1b434865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x72064)) (.fork (leaf 0x1131a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xc21742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1131ed)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f861) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1578fe)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043e841) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021e434859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c48821) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c45688d) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x12223c46889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19e334658c3)) (.fork (leaf 0x104169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bb)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0x1021842f859) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227448821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x110197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x79072)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b3)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x20220438841) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1151c7)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d2394718c5)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b44682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x105159) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x104151) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f871) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18c7112ae)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b849) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043c861) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8bd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x109147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16a2cc52895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45682d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xd219431845) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bf)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x10e1a1) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x117197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f87d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3646b857)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1181f7)) (.fork (leaf 0x1822844e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xda1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a224446889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x73066)) (.fork (leaf 0x1161a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10f1b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce39471863)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33847) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c54869)) (.fork (leaf 0x114195) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744a81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10a17b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4561234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15629c51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3746684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1104285439786c20d740e2439596da1204244808b097a07221adc36506b50e2629f85410fb50e160c184aa8707200c403836c87032dac16182b486ff1d9c3ed437d925230644964379927224cc0e543778dd22d921bac45506e716b42bd436d93560db21b8c9db13ae2dfa1b7c19d130e0db64d781ca86cf1bb45b2435b86c607121acc7e518121f7a1abc45516de11242328b6d16320d2a1aac11f024207221a9c5af012609721a8cbcd105d0d3e58d8582869b16bc2bd434b915a2a3c52443499296253c0e343478af60d161ef83dd03890d0e1338bbf04c506764c1819d130d0a764a4829c866b25244e7433187760f040e4432da012406213dc27b1c910c9e13d8e46864b09ec722432384f6390a18cc27b1c8108d611a8d62862f08d46b04315846a357a189c2351ab90c4611a8d5a84a7094c6aa430f84a6354a186c2531aa10c2e1298d4e860f094c6a6425584aa34da182c2551a690c0e12a8d328603095469842ff84aa34ba17ec00b1a4d09d613a8cd485eb09d466942e984ea3342171c275199d04ae0958cb484af095c65242d984ae328a12cc259192d08fe12c8c948473321c11c823f18f10b2e11c8c7485932d8c35742ab96ba0c920c3cb61030d0a9e19188b116d90a8e4e58c21139d0a861af850e853b27cc4e442998fca2ff43f142978a7a15245b782958eca1f8a149c71f0e422dfa144c1cf0d1a255c341427f9cb6231c72e427b9c7a000471f4277871601641c9425b995a1a6465742559a56074469642539a92352c0c2c769030a2dba122cd39176e34ea11dcd651ace06ce0d9878916d108d66ab81d51ab108b668b8d1519d62ebc676400b99b2002c12382751a2208b46628cd519ca002c13a812b1a2208b46898cf919f633ac6768ce119a609dc661422d9a0232ec5d28cbc801709ec13f827519ae091c664825b1972095c6558255046a08ec1228253045a002c80b90151875002e0058c48845b08b462b425384a63182122c24518dd08ee11d8c7e846b08d4647425584aa327213fccd919d109ee13a8247025633f467f8ceb19da33646728cd5198e09de65a8cad173e32ba11cc23918c6073463242398472319a13acccb03a63332123c12b04b632da095c27504ee091c11f82391912322c6418c7718f231cc633812b18c909de12c8c9884eb095c653425b84b6096412a8c9a84b7095c65442599922000c6494257993e073c6504255846a091c6464235847608d463e423b848a08ec636424584a6091462f425384a6095480a9013187109560058c4684a708b462a4247846a08fc63d4235847608d4635423b848a08ec62e4245848a091c8099011186d091e0058c44848b08b4629423f846a08e46344235847608d462d423b847608fc808900f186908fe0058c42847708b46284239846a316411c823b201a402c618423b801630fa11cc22d189908d611a8239201e403461942398016310211acc4f045b2d84625400b96ba30f2004c00917ea002a110c00917e6002a108c00917e2002a106c00917de002a0fbc00917ca002a003c00917a2002a002c005171e001a0eac005171a001a0e9c0051716001a001c0051712001a000c001170e000a0e8c001170a000a0e7c0011706000a0e6c0011702000a0e5cb6316be2dea0e4cb6116ba2de20e3cb5f16c62dda0e2cb5d16c22dd20dfcb410015068646f8006833f236c003419d91ae001a0cdc8d5000d06664688006832f233c0034195919a001a0c9c89700050646444800a831f1dcc003418d8e8e000a0c5c745000505e63a0800282eb1cfc00141738e7a000a0b4c6cb000d058e364800682c31b14003415d8d86001a0adc6c1000d056635f800682ab1aec00341538d72001a0a8c67f0005053e33e8002829b19ec001414b8cf2000a0a4c675000d04de3398006826b19c400341338cd6001a098c667000d04be3328006825b18b4001412b8c4e000a094c0070c4a001208dc0070c46001208cc0070c42001208bc0070c3e001208ac0070c3a0012089c0070c360012088c0030c320002082c0030c2e000207fc0030c2a000207ec0030c26000207dc0030c22000207cc0030c1e000207bc0090c1a002a073c0090c16002a072c0090c12002a071c0090c0a002a070c0090c06002a06fc0090c02002a06ec0090bfe002a06dc0090bf6002a06cc5c50011035e2df800881ab156400440d38aaa0022068c5510011033e1ad8004819b0d6400240cb86ae0012064c3550009031e1a98004818b0d4400240bf869e001205ec34d000902ae1a4800481530c4400040a7861e0002052c30b0001028e183800881430c04004409f85fe002204ec19f0009026e0ce80048133066c002408b83320012043c195000902160c880048107063c002407b831a001203cc153000101d6055800480e7029c0024071814a0012037c0a3000901ae050800480d3027c0024067813a0012032c09b0009018e04c800480c301d4000405f80e6000202ec06b0009016e034800480b30194002402f80c60012016c05f000900ae0178000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12c45b7455b841a156a0f0c1e116d1180e0ed8b6880db000c03641d783ae2da2300c1dd16d1077e0ef8b688a1b14345b845078a0e2dc2285c50b16e114262848b70861307443a44007800e0c22287c50f16e117fe5258b6c8bfb29345b645fb8f762da22fcc7bd16d117de3db8b688beb293c5b645f384422cf2004c009168917c64258b6a8bdf29145b6457d8afa2dca15ac2b516d50ade15b8b6a8bdb073c34145e9909a2daa2f3c84716d513264218b6a898700242fa4303898613245be42e996da2acc27784cc84b30c0c1748d1f1a42345c68a822d04b20ba468f8d151a2e1c5a12ccb65024e34046838cf119b20962174c2e90bce17a41748cd904b233cc66d82e30ace08ec16c823f0aee0b2c6388b9518e517a61748ced19e2336412c45e799d633c466c82588bcb0bb415d45e396d62114607884883b307645b4436b93ba0a8a1b4c36906d607122f0cb6f0b6e2dbc0c182448bbf272460f89ce8b432dc42d0850a8bb736643f88d9a8bb327ec472892c852b1fa414a45d586b2063c3f681ca8ba7016c0e445778aee321217ac2f51fb9173e17a8fda85d30ba4686423b847632c22b3c567197d173601f805d071909de137826d03920c8413b83928b93025417b825c84a309345dc82508b8f3ab41e18eae8b8b3bf44d88efe8b87197c56187da8b830e2c062838c8b7f1ffc10d81cb0b7b00140e445b99c460bc471045b39bea37446ec45b19d5a24ec75745a7936e2dfa2d2cb6501d62ea407445a390f6210a2d0c8f113911506565854116dd16660c184b28b2f0e4c5c9838e8b2b14fc282c50d17b614121b8c371139d164e4d689a916fd16464a8837386e62dca2c5cb6501e62e4c0774587812a16dc12e457f96d606c416082b685e321fc1788b6a8af32dac1638468895f2dac16382b285fb15ec5b94255836211a2129cb6902de0b3c0ec4247895e2dba122c54d09ed05c60e6863082df05bc0b88b68846b255c4a981c68257273461189c8801709142bc823504a6095c6a38255001633640958ce105fa08b467a400b85fa08b41238cf91a1e002c6944579836e35c2122cd851b0615e46b982451ae915e612b8d43061e0c5c182c1b71add095e182857905d2343c12b824719f515e669282e91a1634046918d1717623452174c25719ee336412cc23919b9095e11c812b19c508e617485790afe095c12c8577047115fe11d8cb28af3159c66045779902198464145759c5e001c71845739cd2001473545719cee23c473c456d9e6e281c79c45318a6215b45b68fad156e3eba298cb691f5a14c47d7456d9f5a128c7d742f59fb213bc7eb42759ff208847fd425ba002002480142478256339c13a8567048e3312095c2f504b608ec095425b8ace330a11dccad04b62d940408cae836f35940db8d6504762dac3c78d66836f2da46b381b716e109fe72e827f16de0d0472d456980fe27745b245679976025c65e45639a2a345c399872d0395157e7538ebb1d7a3ab47578ea117be3a622acc6370dc9155e0e581d30391155647783e68aa718fc3df45518eca1f822a5c6f306ed15260c2809704b905263ef818f0292072a29ccb6d1496305c526452b843a2df20c7c7db031e1f7a294c3d7079a072228fc4c70a3302340e4451382f6132a280cefd137e3bfa27fc21b03ad0a865b8853d054113f62c08b7289f721ec38040bd87f202f41ff44f7867e12aa27acb69036214940ed44f18f722da20d9c1b30f1e2daa277c59316e51376382815509131c440e5427784d609b413881c9079213745be40cd872609dc5b684890902033404581c889db218c1698b6889d714542908b7c89d32df4173826b04c513965b88525035a141a271c6eb16c91386136816704a103d61aa81c9007a03d226fc18104b9137628a83cb072512f625e84bf0391136e05a80b70389136623184610389135e28b852316f913564c38c171311055638281550e01134e198838c899b291c5b644cb84da0992263c25d04c60214262c26f039113067c68a931f1d12ee4dd89c1039512e61258b9d049d128e28f8b70893f2dc42868bdd0a0d12665b582f3034a0ae2141cde50506379a21ac5d7086a217c5b5449791d2071a24acfdf0b763f82249c767038d12365b5885f091911c629e847089231f8c5fd87e0891b2dac3c2887b108d12161f0844488ff367c6d944779bca09cc6f344758f060dfa238c33f077111be5b58785109911b65b884550a7a11921d6c44907590ec64628ac9076111ae5b884550a7e1192234c2b316d5119e5408c1915090a5e2a3829688cb14145b8444d82a6056c383444b9f8208347e1444591ca274221ecf8d1f1e2a7454f81ca88773b4477244399e8a07dc7a344339fc610ca21bc4550af510d62eb8b6b0f0a0eaa108c2111fd910ce1088fea88632a345458b7e885b110c206442595062dba20dc70717f61c2220cc7550395105e4068748881b2dcc2d683ac87e71e1443a87eb0fc50fc63f587ef16fd0fbe7c684c11f1d08467f382111fd10fa632f887b0e010f9e4fd89cc87cb1f6c60587dc87c7231c5b743c796d21edc60587b4878b22f449243ad875a2dca13ccde504f2379a1d8c927183a24921cecb6510be0e721d6c58f0b050ac61588b6a875721ec42343a9842217220b8c1710eb62db21d2c2b916d50e8e2bf8b72873b2d944f186e48737) (ReplayFast.packedGroup 6 0x1c8617582ba82932494494819702911c7e3c6878b038d1c6e31e81708e330bc404b87008e07057c0bf843e8dff057c0d1843e8dfb0e345e983908de709bc04682608d6b22bc35a46ef96ca1a4438783768ddb2d944ee86910e1e217c1bb46eb8eae072a374ca1b143a071a000ca1b00011b960ab81c48dc32a3c54881ca8d331a645b246dd85e20bac30746d596d2081c368c03f03b51b361328ba704cd000645280008d97141c5e2850e85f30b9417c8b7c8d930cf418d46c796e616bc2bd46c596ca0b3c03e80ea85bb0b1c16e860e8d87117c22e81c48d832da4296816d03ae2f040ec46bf8406081c0e44627812601f431346bd96d20b3c0af81d88d7700dc0de86048d73277c4ec89dd16ca1494020838c8d6f3c347788ed51db91ad64ec89828be32dac3c288570be11ace28d835f0a151abe7b48f828d5b3da47be43239eb23cb419146699e063c5a18cc3191de5193e76c8ef28c9b3b64776464b9d663b22324c27f1d39191e7448e9c8aeb3a2475145718aea15c2322cdeb1c0118ee6f58e068a9f153c6ea46359b823752319cdc11bb50c461888db2836f06dc6c846319af236422eec1b71b1516e66bc8d8a8ae715cc3278f048ae70c643268eee86330c643258eda86330c2c3248eca86170b642dc8eb485b309fc2b98e9e84ff09fc16c830b0632394a13fc27f1d150b662df82d90c8e38622dfc5570c8a380a2abc5570c7637b22abc54f0c6a375a2a7c54f0c66370a2a7c3110c6236d2274c58d0b1213a2188c30706223682183c1b7060e36320dbc2ff036e35ea018c00f001a07340298397006114c61eb893f128e0f342ab444b8fee084c2df44178f2228740e887670ea2105a1edcb370e6d0cae2a7832a865b17741ed42258bba08920c4c5dd031108e611c8668847f08e4683823f0a62347217fc23905fe0cb468442f588960bd2332c44b0cc9194632886648d573e2c7ce46a59f123e72350cf8b1f351a7e7c48f9a8d3b3d847bb46959ec23dd2347cf23064d1a2677d8f108d0f3be478846839df63c3a340cef91e1d19fe7688ee68cfb3b4c772467b9d523afa33cceab1d7d19de7558ec08ceb0c5474a427b9c1a09ea339ce0f04f519c66f08df68cdf378c6fc466d9b763732005c00b1b5919ae0058daa8cd3341c17f42398cd208e466f466999b633ca12dcff104b50c5e7f7825a861f3fc47fa43059fde3fd212bc2571b290b2e12b8d928017095c0058d9684b30b2c6be42578cd20c1418b830f04b2095c6a2466985963602333c2cb1afd096e7f9825a84233f9410842f59faa0bd2332cfd305e9173e7e885ce8cc73f3c2e7444b9f56112a328cfa9089515de7d385768adb3e942bb45679f42159a193cf35064d0c96799832488733cc421c856d1e7d10e621c8f4c8c9f3bac326ced70c973b1c324ceb10b733a6c2b9c27f1d0d0c5672c83148627395c189430d9caa0c322b8ce51061509fe18c85710ae6393c13f8e5e8ae715cc73645718ae239ea13dce1f04f50c0670e830085c7386c17145759c2e0b6218cc647063215d470a85b91c4915d62ba8e328c8f37fc322cde90c77374c31acdbf0c6736c4318cd9d06233624183c1b71aed0bfe68d823e836f14c40db8311060e34f468c82fe836f06dc6b445319a0a0cb666d8cee847731cc11d427598e208ea12dc32d04b609d47ff425b84b6401a196c32d0a6209d47fe453184b64012225c44b1f7e14c47da444b88963f222bbc5771f7a14c47d9457788963f1a2b3c5671f7614c47d8456788963f12193c3270ada3d0a193c4391ea10c96192856d1e810c9621c8f4e86470c8c2b68f3c864710e47a54315862a0c8c13f8e66864715cc73a43158ae23a0a189c313062a09fc73243158ae639ca189c5711d010c36186831304fe398a189c5731ce10c362b88e7e86170c2c186827f1cc10c362b98e6e861715c473e427b84f60c2c2dc8e2c861715d471d4301864e0c042dc8e2a860315d471c42e3864a0b8c2dc8e2885c715d471b42d986460b642dc8e2685b315d471a42cb85960c5412c8d4106190b2e0db8d6c847f08fc189830b060234fa11fc1b71ad508ee171856704760b6411f82cb0aed116e322804316c9113e22d8b6f089e287c5b6462f9f6e15047dc45a79e52277c793434796e616ac1a3408f96e616bc1a34077839e023c03b415783a206e40be81568a033bf477f85010b4d000600088ed117e226a316cb6b036215e22a8c7e90aa118ae0e7807d00ed18a65b5887b1085154e5b487ed0aa513fe5b4803f09fd189e0e78076899705dc2654625839e1a0a311c4a1094e09721f0cb7307c20d3215ccb6b05860ae21bac37516e514162828b708c43203c144436788062e8c1fe41dd96ca1b9c600836683b72da40ed8bb303b902b60e980ac8b07160c5b9457b8af62dca255c4ab16dd187e5248b6c8c3b29fc5b7461b950e2dba30cca8116dd185e00288e08c2b29f45b745eb950a2dba110c2210bd503be0778b648c271b945b246118dce2d92307c84916d518364228b6a8c17074c3664187830a061a18dc00106350b2604b82c8890312045b6443f83a2055a0fbc1f7087d18260ea87808c0f073c03b40e981d22d92079c0f316c903ae0758b6481db03b45b240f181e22d92302c1cd0061120e2418b6c890f121c5b644ad895a2dba25ac4b516dd12ce2598b6e8963))) (q (ReplayFast.packedGroup 6 0x16602c805b01d1085610a821916f923260488606918f02bc05881c4918710745be48c18b8217340e448bd9e163e5c78f8f85064a22de4288f70916b02541fe48b396d206b444c48b18d22072a455cb6f0a7e12aa454cb6f0a7e12ca267c4cf15262dba1fec3ff17aa0ff2450c8ed0ed903f607e80f911422daa44fc89f16d918665b7861b1812186234cc8590d2e184a040c0810d3122665b485251131229e3e488a38006072213bc6fd007a09da450c8570e3e183244fc61f180e17d244ec9c10dc2226e001840f0391226602081d8912f00f4269c35f09a5225601e80f09127059412440cb818e032c2cb489184ca2e84130488f859e0922446c1650901222e0d9850a910b0bc4442486390c6217c074803d16c922263c283aa910f00f40e44885812a09721cecb650c860e72441ce991d6e3ae42d88e850c8d0d36075806b01d9086e1a68b72842736646cd82130436072243fc42910eb02541fc44898e1e1222438c1d9010e180a437c8e513c62732436c65f0e09048e091812516f921a655b835f0a111fe601c81af03b1049e11682ff024e34023dec78d0cb61c6a3b6c9fb13911d8e0ea81ca84eb1ef44c2423f8ec609d411f476396da09d47c386ab103e1d8a2d3c2750b4e1fe475e8ecf1d6e1db23bfc2750efd219e13a87628d1f169c34743238ff2169c191456784ea159a21cc5a70871199e31786668ae31dd42b8427f8c5e1dd411d827f1d450c363ba830c8aaf18bc11d85571c0d0c4e3ba83128ceb1dd433a42cb8c5e0b2a12cc62f04b106de11d862f036d095e317825685b318bc3ba823b05b1192611d862f0eea19222a7c62f0476153a185c23b0c5e1dd41858ec88bbb08ec31785dc8b7f18bc11d85be90bb08ec31785571c010c46317823b06210c1e317823b060d0bfe317823b05fd08b6317823b045919b6005866c863318bc3ba823b0631194613a865085eb09d417a466584ea19922bbc2750aed15b613a856c8d3b1fe434e46958ff21a52192c5a706490c9e2d38f25064d216e3fc8f5c90a31fe47af484d830210fa15ccb6b05da0ae219ec33d07f100be0ec802f03bd168e2d18b6a9097060c132484983662da40d88b70908f07040e181c4908b142c5e3850e906b11dc6f94553822e194c26e44f196d2154c31f87ed09e120ce41a88330395210e19f83f8907f2dbc0e586e1117210921f1c3bd03ee2df21a0c34107c520f620480c7039113c660384f08d832da402082cf0d8120e675685311d5d20de5b88547037a11923dfc9dd0f7d20ae01b86fc9053197c564892488230bc41a14409881210445be4391878200f41c8458196e616bc2c047179a2e1c5c68a4827812e16ec13147e590f61f92411cb6b0376208617582b6903f3e5c7cc84c11ef63e0240ecf8d0f923e3a40dcb6b05da02cc15a4819847618bc18385db08fd205e29281b1102b141c5f585089027277c4e843bd877a0efc5be48118102260a078cb6501da2e74078480996e214940d4850a900f05b4020852d03c52016108866308661f623ebcb6f08ce23142188ac50c2919ae54984d116dd002e317866b100a361c40187d700152016165800a90071e5c6b947f996e23d4c2278f548c5f34e40b78d3a84eb18bc5b8423b8ff208ec22d82748ff32da413a804504751f667fb825a8faf096412b47d5836214f428847d38bb635d23e8cb6f067e14f425547cd96d200d428e87cb82da0762122c24516dd1f265548aa7039512665b580b30931049e68b81271a291f1e02987c5806a181238ac7130e2a2dfa3e1c2a70f7f1a5c4c147bd9802262a3ddc1cb0caa1372024c033009218123dcc53f0a211ede5b581bb05e60ac21e3cb6915661d641e344a389462db23dac0390c091ece3f487650fb9026e04d81c88edb3b347718ef50ed91dce5b582eb0ee51ebe3f481ca8f47025c12e423f9f0e1aac3b182399f2e3e641f78f791f0108b611c822d047d1e7e7468ea08f3736644028d9a8f333e345548f8e8f2f36641058d9a882b3bf420a8efe8f1f3db47c0478b82da092225dcefd09763bfa0b4c15902a6261a0aec16902ba261a09fc13f03911e260b6848682c3262c0b089828f07022405647819b321fdc6cd477f96de3dec1f7869f1f0a3e5c3b1413182621f8a3b6c6890d6e1a3c78f8695064a1db234dc69b0d2e03aa3becd171a2a04f609e814303911dee0d98b688ef33bd478547779e163c7a3bace4b054e39323b9c1bb05611dc629e850e8edf0bb4158476d8d3e3d7c3b1876b9ee21da67c28f968ec719442b682110cc60c14219831689332dac16384988ec31e0c3c381c68ebf37146ec46cb8d962dc23a6cb710a7e1d321d8c65f07611c1e38786a70e0d1d764578b1913051d2e3a58b708eb71aa42f6475396ca1a5c43586128e9b2dc40dd84648e9706ec2a384648e9316dc0c185c88e8f1cac1fc474590ae11ba3a1c5af0af51d06292804107151cfe1308bbb04c51cf62a0853d1249189645685ee828f2dcc2d782fc828b051c0a28b7c8a972d94345854b0c491cee27784fc8e731324606860e8e6f2da4292816d0e6e06d40ec473796d214940b6831f0e5a076231cc63902e11cce13681770d991cc63c98791038d1cbe3ca85068e5b06b40e2472b812e0254380472996da2dfc2188aad0bfd1c9e56187ef0fbd1c960aa8705026e1b82233c46716dd) (q (ReplayFast.packedGroup 6 0x3ab42948eae942f0b8c6f78e04942b3ab44adc95b1d5d284e4ef82a292ef10e47b640f396ca03c407989df10210c063fb87dc85c72144171427b90a219bc6ef827b1be619d4704867b060210ec43986811d4a247475d869f1d9e25dc433457190a215c2508c851060119ce4288672941f214413d42d990a20b62324c8510c910c2e428830a8ec71d8c0e44a0d8a362dc2197c32f0635282e041807b03bd05264fd814894132dac1618960940b2dac2eb877293ff0d141d149f996d61e4431449f196e2115428549ed96e2110428e850a896f060c25b467d85821c82103ce8d1d4e157c33b8ecf0cfa3b843408ef5123a3c2c34f8941040e219a427c859109d27ae1ef80910c5512fe5b6816b097e121a3eccedd1dee1a2448e869f0ca208443ec84330cc615b47cb8f85116e250478586b7125f171477444cf899e19ac0e4444f889e2dc231cc6590c71195e32b892e93d32dc429281b10a0d1dce5b5882317561dca49cc8ef1271202e6cc880b1b35063e32f887b031d251e75689471d5d279623b8dee93c33d8c7b6472f96e21e144d9872e93ab149c28d85ee914f19ac45342218b1a08824e3c8ef0cba249230ecb6f0c2a30ac30e49c593b223944e944ad96e212b45e1846c9387276422247ed8cae1fb43ef49bf93be27643a049bd800a072a453c4cf114d02161768263010a09724d5c6a90e0122c617882b686df22c41b7478380fe1e0a4b2c9ab12c926e65b885250362127a4dac2ed04b926ce2928b689237022448d48ab96de060c455444593e611124d0c27104d62df24cfc18504c92676136817b112126563f4860893232d94161811f96ca047c2b548c3883e230a126c26f00fe09324c7c6cd04da147a271cb6509c62fdc37748519c260b4c708425790a2095c4c68d8e84af095c6d3498d9b32366c5e58d8692ff3b144ac8ec292fb2db43ac88af12f717bc3e3cc2b09991dc6424872f16d51c7638e872303950b5e16b84648bdb1164426454d8a360c7c1c5438596de16b41c244ad88aa1dc21d6c1b50f8d08261d68b7280e308241028b7c80d71a2c2f6406380d601c403180ac848b2dbc122854d067e2f9c25649779dc23e5c4b9cef51f0a3c2c4a088b692e335d43188b691b4636943cb8d870b7125ae178865f0fbd0ace1598b6a8edf1dbc5b5496988723c1c78485c51dd219324b3cb6b0586136c23445f996d21fa43aa85f892cb22b413a44e396ca1a4438784e292c32dac2348bad056d257e5b9858f11e519be3378dd11bb918462eb84d90af5056e308815b0c251d1e16182ba88eb2b2423a469d9a02336411646958b5e1d1a347c68f0d390c9e193869c861b0c9c34a42e385c60c32165c2cb1b4d214612b8da88d3b214434e431590a23dca189c3130eea0c5474b495d86263a4a439c3131d210c96790832485af15045b842d385a62da416b887316c924d608a89348eb72524346875a8aa704542a94807859e201a3e3c0b10f8d205e40b8b708e8b1d145b547438e862dca381c80f0d1a17b20d1c1a30e051ace3598b708d770d9435d459996de16b42cc434b86962db20d3c051034d256e49f8529128e1d8a469c8d316d521164228b708e731ce45b54685901e1a8c34285ec8003254c00042ab854e0aaa318c6670c6125564ee89ce8c0f02e430349518a6a150c162494d88aa2dba4a5c51b0a0d250678f83249277197c3ed4935926a2db2297c52f04410b1616282bd16f924e632e8148926f0bc415849358dc21d5c30f49338ea20c22497c7ed0fc124b61768342849b0b0c126492b88a2114c0e2433593ba0cd2494c0b90176071248ec68f0d291f167428e8c834f02c40d387c490b713045b7456987a20f545be424b860e0c4423f87971b0d01962b0824b00ca2da45d9806b12b20a8c4ef856913ba2362032c0650bae2dc22c5c9dd139d018e0318067049915ae5b2807f0b1513b6783843990b63c6c21c40658ac215ac48e8959054615a4276806500420064262808d015924763c28b6a80e70fd4774407180e201d4126406b80d601cc126491b8042006417684c6921b2d941bb8bf709c51ebe3f687ae89db2dac03a806909d901965b5807300ca13b612684ed11d51e0e010801f003213143c1490b8042007c3be8b650e2d2416244870c903f21ec3f487650fcd1aae5b68f631eda3e1c355865104221f642198663103e15b2480c95913ba272a47fc95913b20a8a125c561004200644ac84c5049615a415145f3962a17ca47ecef50eef1ddc19243d59d5a0f5475743d19d5e0f4475648f79d5a2f7c75746698cd20c8a47acb710a4a23d2475c5e705e2098a24bc8eb092d23d63ca850a91e72dcc2be8be10b0523a64fd88e38cbe24a2470c9fb0e0107865b481e1172e077a093c12719b208b46808717016633ac17f412796ca33b466c812691bf06ac0d781c491bb25641b5406f849201bc12748db9bb237ba3b5cb6519da049a141c56d040f21443b5403b8076081c0f14279850609e45be478386aa1e0a262c26d098923665b28041059e03a2259c4ab017e12ca46bc76515921f7460787e091ab2db43aa84cc801b070c0068365006e2342469c2b717560ac2468c1c509b618123c3c65d0f0e18dc0b844df8b6e137a467c15f03c5233616b82c307570eac5b548339bca20cc6f348cb96d20b1c30142778a36134a10cc51b04ed) (ReplayFast.packedGroup 6 0x184a2cec59d0745126634e82ff093233aa2bccb6b09b615e2441ca7f11ee220a585cea115f92c2677e8eff160f102c2098b7c94df2da40208a6e847f3c2c76e89411de20c9c276823e960b382450846d196d2256c3688a9a899f3e342678f8e949b05b45264513933a144a19ec5ab038a0d1419e4b039b4629e2355cf631dd23bd4344891d16da3b7435b8ef112823d8c19188b71f1a3e3c3cc86ab09a2226c276409187be0242580c15f10992bfe4a08f07116e10e43554a398896366a296c3df1471122e296848a95fb3adc53f4afb8082232a0eac1d50e392be64ec82a285272a34545887b0cbe1c140aa82930dc1016602c81c887930f244d04af78b7211fa172c2e5000d019e033807507f90ae65b580b30571256e77e8eff1536104c2058214812302441fc45c982fa17222d3cea50cee10ec7428ee91d1a081c7508efd1dfe169c4e08ead1d4a19dc21d8e851dd23a341038ea1082a256c2d34af5845e13f228ccee91072226c75d868114ee2474770869f1dea1462579c47f1b8d2bc604b873e95df1cfc05e84c495db14041034aeb90f624ea3b1c47f0c69173e77e8eff082a1d8a219c5cf0865192e3238a150c952ba67478ea08ec727043b14a7394e60982573cef1117b3adc53f8edc82d31c3c0b4870a90cf1b8421247f99b32366c10981d3150d146645e886688071fe45b443ff9dba3db477884ec8667100c1ff83330a312b9670282e295c711fc6e38dd895c302540424adf92822b7634f8719916e3e147cb856d0e310c6e19c831a85a316742c484fc84430b4411045bf8b7e15c256dc69f116e1da63b488668d770d041fc425f812a2684173825e8d6b3e3435a8f8e827f0b34301405180a202c435d4139827204fa56cc03700610b5616a841f04412b5e05982c30bc922365b6858f11192b560e387038d521c0a2d1c87b0b4630442f3430b86162db2569c59f15a316242c14acf8c8e192a066c58f01990a066f282811bcd027e158809f08d121f643e800895971ccc28f4ac381120722560c65f08e9194e0b2843e83bb18fc38881dc8bab0a540e586530ba90b8645c893f124d066e0cd8980857b0b8415e82b6957b2c845bf4abb89be24a255ccdfb14a52a666c38a98956b27ec4e8413382660dda557c0bd098d2aae5b985ab0af52aa64ee86129533177454c4aa586da1a4426a4aa18cba05c254ec2df05752a6e20a81c9081f3bf42078efe953311fc3e9824a9407280c00447bb822e1eea44dcefd1dfe105444d84ba8beb2db445685f4952f1fdc46b4a9592ca0dba543c7f70ffe072a542c15f0bd90a366f2828d1bcd2a0e24485530ca62786602870a930f057c21f497f89120dda09ac8a5146d04be09781350fbd011e0e981ca806700cc02346498c92192a242c9fb0909214677e840b1dfd1f6632e87da8eff26644c34775927e072a331c94913e6274211dced5047518be33184328ae727744a489f713a112564a489f712a9081e4bf8495040d0c8e24a87d8847f125418a823f0efe2782125cdaf19b2092a11dc97f19b236bc42883230eea08ec31785731e2d09ee4bf849504f51aae24a86aa9503125411f45a792fe12542d348199b5e336440c4867892a219a325c97f0c9509fe6d78cd910a209fa2abccd91b5e155a33fc97f0cfd10ee4bf843a836f33640db464999b236bc324454f99b236bc2a745dd99b217722dfccd91b5e16fa42eccd91b5e2172188ccd91b5e0c42183ccd9060d08b666c822c88ff36bc23f466d9b5e19b2005cdaf001636ec6e7431992fe36bc66c88510631084624a8210886712542194a7f92fe3b3253ecdaf1b7129e66d78db694ef25fc767448b82da163c245465b8cb62492023c0470c0920165b78765152217aa185c16d0b1e120216ccdaf12fe336416c864b0b660c2a38cc4950cca201235ac4cf03a61f22289c17b04da144c38c8260829b2db44578a77038e08d40a686b494ef05cc0c684cc8e8b28dc3a24a758302221222bca7508ae2dc253ac2af055202cc05b89fb068e197c27d809709bd18ee31d82e294e706143ed4a7193f62712537c52d03b129b64fd886c94cf060c366445788b2115c26d414982aa0522517c8af145d16ce47b8e988523377c2d9428d85220a340e44987929227744c34a6196e2149436548359ba2377441a403f807e0e3252fcb6b0bce21ea4bbcf0712ed297601f84d285073c2c1414a5b916e3e1252cc8ed11de071a2facb6d151e17d252bcb6b05da24a415a4a5588422682396c1b50e59294e322857088b7072401e8276808b116c0228b688f0f23bc3c34a5196da2a3c44f427d9bca09f46f34a4f9b7a11dc6e288da949b163c1274a4b85da06c416380b30bae0aea524c4490b1e1e22523c16f0c3d29162938508948716bc2e44a4182ca055a3b5ccd91a021c5c1834267898a099a17fccd905fe1daa51fcdc71bb227924dac095136928f64398ea485072504141478996da14743c44a3981260fe251bc80d101e071a51ac44912bd0a1e1988287077928ce4c08c23130928c65b885d714510bfe17f8716945f27644c54a2d90be179a515c5d716d528a60d88a278a4a14220a2c123028a1c12512c1bb0e41288e04089848bd7109460d85ea94431b843aa853884ab2dac160825516d51d8e20789bb0ec521d62db8874943f0cfc2db887e94332dac42c85e28a53)))) (q (q (ReplayFast.packedGroup 6 0x2382052c54700a210a40e280a5077107960f285608e3b16b40c1825c8dcb16b425b42778b5a212a0f2c9fb0bbe3a1423b8dd112aa33b417f866704ae002c33885d71bf60c3c2e585d10b8e273c4ef812b03ca3c4c7e685470bc216bc3998ed5018a2c7c3be8019078200f413b88a111de1ae42698b6d1ec63e7c3068d730a2a13046de855b1b9220d45278b0515ca21cc74686790abe10ec53e86e51ef20c8c57e857514a618d440c8d01148604840f4806c8dcb0cfc5338a55077103162f08dd105fe199c12b800b0ce237ec18785c71e26151c00280c9064202ac0628b7b1f1a3d8c35c8429114223bc48b89191ae634047cf855b1b9620d458288730cf210ec25b8f790c1a36f45278ae51d1a157c53e832315fa15d452986351032345c68a881f0e39183642b8a370c1919866e288db15c907960f2856085ab148416a4561828e029c1ef8b7883cb16bc4fd81e48ab718c42ed8b0289d71d3c26641e580aa013c399851f018e032418e80ab018a13ac2c4856103ca0714372817d16c61b32275c05513fe05f402b866104ba025c27d41e58b9617442a383530126079439f840504d610844d084eb0ab52dde0118b769703163c52089ff8b5e27fa56ec1bb15b90bce2eb80b305e505fe0dc817f0ca52dee05580c507711d46136875096f3151c41b893308c92dde063833296eb2d9442f86ed03ba1b82499c1b903891d460b584b885e706ec179874684cb2c643a889330d2e21640c2835104c92d9e6f78a1096c708bc1d1459d8b1216725b0c06f03912d7617f8b5c95bb136c3a345418a822dc2339cebb0cfd0f5e7b18681123a2db4746855f1d4219cc53e8afd1dea3ab475789471e160f5c4a086b515b9110e5b984430b560e8a5afc5b11d092d763188b0295f72bec5b44b5b8bae2dca481c8af12052d665b482cf11312d5e3c982349657044c25d41938326071a1c7cb2b1e150d861b0838e8ce73d8c53e8ef50d0e24743394b5596e20d6c4f447fd86da1ff42c94b5391e2205a5a8cedd0ad22bf23e5c2cf0f952d3e5b582c112c1096e32f88e08423084412d4aab868a2aaa5a6c5af068a1612331c9dd0cc52d2e4ee8ab48afb3f342be858f16352d26178857e876328041d84b47918a280441442e39ba20b8a5a2c65f02a92d0e43d89ab0e612d0639685068aaf04542ab43259e0e0c920a4c87b13f605224cbc87b132d2c0658089d905452cfe4ae8ea4967b10744d048c988c613641a288c8824716340914b3b8a4a141a59cc1ad130d2a160d68a84966f2dac0d88255175a2c7259ac4ef11e52cce4fd89d096032c043b643178b5e1722182c305062d2cc611881d88d8f0d143634b2f845a0bfc6808ceb165b02bc02884d8879b3a1457e8a7f1d5a3abc1e686468a5b16bc29644938cbe21ec47788ed11c226942494b2b95a23bd258bc9290bc92c065b88b6911e22c041b58b649603284c3a0412f825e072a3facd170e3a34523f9c7f30fea2dfa57fc22d0b712b4675d8a7c847f20e411f490585e20972225cd991b361e04109844b000a197c50086a710f62412356cf6f1f023e642b682f5060a1ab418b4821962e3b720d2cb6b034a208211fcea51d7619fc340823e82471624091459b8b362b4211fcea114fa2bf477a823e8d5b10cc2b38f931f2a0fbc7b186ac92b72bfc4ad49698c9e25a257fcb7109f22da44df82a292b70dac5b242cd859a21c44ad860295b300cc0e2481193e62712124c81104911aae026806c879f2da4167824311310f267bd86aa842f3bdc785420f9b32085c6cd4007841e001a143c9a1079e0f22142c287050a0ef253bc0210112131a1b7c11902260dba51cca391b3106ae0d58b00914f3e344538f8e8eaf36645438d9a8ce73b7457f400f8eae1822006c011001e0032189c6730625283e50783128ceb19cc33a430f941e19d2108c211061d0c1610883048cff29dc33f4ad394ee3b8a53eca771dc10b2e1658a7c84af095c53e4a119c16284253ccda514f1168e2d18b6a890b278c24246118c222dca168c2d116e507760ee8b649493168c5b54a2995a62dca4f5ca2916e118e63c98638926b046449a496b85d625aa473c0b115b117ae2f58b6e8f7b29245b640af815e27aa322c8e70f7915c63228570961b01f412449e79a2e3454586877c8f170b3c3c545f393ce17ca593cb6f0bd6186c59585488cfb069433e485d90ba15c257fcf0b1de22bfa56fc91d1e162b7a592c22b04c921f6594887c964737bc31d47779dee1dda541cdd1147d0f261e484c491770db437088bb0395155e08b8a8285c7155c17146998d322d9258fc5af15952c765b582c1056d278624489e109b91e2e2c7878a96373de45b78b6d1ec6130456d47698d3e1da223fc47f0c6528ee31a87f908fd268e4f989c68c8b153c23b86448e333de45b784c114761a7c7b18718932f19643ed449396de268c35484930c29264e4c989970c3922ee45d88ad0c2d25c64b88a7894ff3ae453f4b179d1a2c2a588c3cf03910de61bc88e883ab345c68a81d50ef92c3e1988596812310a404847758eea15c2586c0050e392a3e5b78a8f1172186a375c6eb0a71250e0f5825c84f315c413c8644871f00e41c742058252045c08d883e827f081409f493f862a3e1247bcead12863aba1e6c93f079a15c43fc87758ec61912309cead1d5e251c3ba41338266) (q (ReplayFast.packedGroup 6 0x2da416787cc8e6b2dac161881a8e3314943ea46b3908e2b5a288c72d0a4a1442004c35f0011166e2cd8b6c801300245b9461582da223a004c0090892151c3598009037a1852366c95906a518562248b808c0b059425c45f3929220422d4c0b10c0911365b688ad14a107de244890c80132dcc0048b65086a002467582ff0cce095c2a388971ae6156c6e588351f3e11dc0058dd10ce21bb47898b6d0b5211545b784c11ef2113c5b2844d10be077477481f71ec63f3476a88dd0d9a10645598aad10d23a140dd81b30cea37ec2f3871915ca2c1443b888112ba2bb228cc43b0d0111360048b6512920daa0fbcab10be501564a4836a8013002416a85af00aa17444fd812b1232239439a887b0e561cfc138828513420514210841d072207dc20384c480ab16bc23b8dd10b8e151c2d4844f08aa11842318b2d165e11343338dfb04ae002c33889fb112e04ac6b988e50ab63a146e58835061e2c14439867910f627ec09588e51d0a245c48c88ef122a2db45b78f9f000237ec78984c11ef237447b1873911c21cac51b814f0e7e293c7e683b504da2b9476a81791d1a10ec21286151d4e0154548899b0a310b2626282c88e6b14541df859685ab172c16a44cd96da1d3c50e84cc8e53167c13882628d8f004c00b86c6850b0eec1e082848e33156c6e88a49149d1b965948a028d8f118c5bc420183521afc10043ad875a0712358cb6d0eaa2a4429c444d8376136c175874680af2db402b8b130899191651088ba8bff1a4c417428585160a122d4cb730a8e20dc23281b90d8d10be2d4842f098517f63d787e68bc325b44b7889e8b372c642cd441996da1b842fe85f50831166e5b68ab312f900260048b7280c7131403181c88ac32dbc0c188a889d710e45738f0689273a342af8ea714fa19dc77a867f0d122b7a033c067039111365b6889f151a015a1edc7c713a90ed64fd8a5902550e6652c829c869327dc2ef42e986922b52147c1bd12650a2e147828b03910b260bb826883cb11542cd412585ee1c72062c12503ed02967cf856c801300245b280a50892079448080c517a623c42a3850a83cb163c2248352818b06f40dc8344814b0024052895913f625545b240a996da1d5454885fe814b27ec5b6800916ca0a9c05280a916ea2fb41a984ef113e28744aa812b12ae2962054cbed0bc102965b68009054e02945b78b75028e16bc227873b113d029622a85ab05f9018e03f806280af2db43948ab116da1ca458a84cc8013015c00482f105ee0bac5dd85af0de627ec4a4895712b202944a485af18462564153844f08aa11245f68b6f16da1cec44f80a916da151c0e681bd046a21a427540a989b2024c39f83fd04da031c44e81c91302000c22686e0814b16bc1a985e109de163c095873916da0a9c52c89190e9e063439581550c3e1cfc1fe86e104da031c45140098012015c17882f705d627ec7e68ed5165e16bc224845517da113c6fd8dd10cce095c00584770ce2177c742830f0e722db47b1835f0b8e151c7cf88971ae6156c6e58835160a21cc33c843b00ab177c742812b1ba22dbc2608f791e2622844778915122e246451b872b11c2293c39f814f15ca09b452c8e8d02f23a9c30a8425134a2a4428c400980120d7c2b0404f96de16ac3e8400980ae02942eb89fb139e276c4eb812b0bc20bdc178873916da22844778915122e2464470814f14b21c7c37481790bce214c02789a500120792027c05705e2175c450873905ee3f3476a89fb02562464470814f0e3e179c4298a5903a216bc395873f02aa1c144aa8ced139e275c2ef8e8508ee0d7c16486b107b602a42d7804f00aa0ed4262834516ed02a606284c5000602a20f2c431151102a60a18734814b2f4c1af85470b1e29044ff81bd0a15015e1af81e500ae2fb4054846315ba25241538959089e11245f6845516de2cbc3338257001637ec5b684c11ec63de47748f131f9a151c6e884770b5e160433887330e763b5444f8a9111363e7c44b8d730ab6372c41a8b0506260e645b682e90c8a02921ccce8510e6081c5728a4f0eb208dc266873f10d2024c0de84d8814b1d3c11a405786be0a9c0f284930b8e3d8c5b6895712a61c7c4a48ee912b23c4c7e685471ba211dc2f085af028e0d4c3998ed50bae13bc6fd89fb025623bc4728a591f3e202430686e91d0a07443a78d731b7a227c26682590cda2a4454982570ce2226c6e4830f1bba37cc58288730cf210ec340891d0dca1c644a08f0b1dea29f42af8e8d15ca293c2ad822d1a02015c05780a5073221fa372c33f0dc9124e0f289590b1e0d4e2d783a283cb0d7c4fd89cf13b6275c09581e508aa113c153881f122a245c48c835300a2124a1a9c5af08922db422a8b6f08c62fb422784d9068a02bc1a9873b030a212c44f481f9f3e27ec2ef8e8503ca02a45f6846315ba37ec23b895519da0bfc333825700163744338830f1daa1ccc4e789df025611245b6845516de13047b18f79089e3c4c7e682a71dd22284477881f0a4e1e14292860d1ae636f42ad8dc9106a293c5828ae510e6081c77f889b12ea235240fc5af08c62fb42a38509037a13641a2809307fa1cfc0638075103d225e0d48a26909718745458a8d134a2ca45bf887711c1207e44b84c48d9b16bc39d41e586be1e140f2415791e6023c0be8157045e1b321dcc60f029e) (ReplayFast.packedGroup 6 0x23745b245578aae3a1415783e10bbd155e15682af07122dc4282853d13722da46e88d870bb635cc12c8d8f1606150c24f85210a2a3e7c2ab82af13722da45b882ad093e2e2c282853d16de0aa45b684170eb22dcc47985af09de08dc1ed8263114a025c04a86210cb1155e6de8a4f16d2176c6c38d7304b2363c58182cb1b9620d4508887308ee002c33786751ba22e2c5b68b6f09823de40ab8ee91ec60abc1548b731f9a051c2d78ed51e26049c4a986350c76081c77e885107d620ca0e8cb7303a20d142d7857a87130abc156850507120aa45b985af0f450e2605d82af16e62dec047415796e60abc2ab815705522e1c05b85af071215ea08bc1170caa1b4e09b892687131b4c047415796e2155c15782ad05522dcc0ab8b65016621ec28288ab0b5a096c32f86a90a920e22455c5050a8221ec5b98b7116de198c5c1821b0b5e0fd4425893a8cc727dc43d8b4704b6197c47788ed0d522d0c1bf81c682af055c2ab8b8b055e2db44a489dd0cc6280c59a8a948cc727a447886628da705f41fa825c888b278c22246598cb2071a367c6d30d9e13520abcb73156e2d940598557055e0ab45b88157068223145b783730b5a25644558b8f1719055e1578557156e2d9405980b7055a0aa45c885bb0af62564282854102ae2e325c8cb73156e2d942ab8b8b16da0abc15682a90a0a150422b85af04360fd430e818504b92e3e2a0850482af055c5b847a38cbe07e43d184fa971b27dc0c7865f11422d0a55bc9f306691bfe0be86fe8e0f2adc5b44403880613622abc55716de2dcc22a8b708aaf2dc45c7844f17162db41548b7308c2118c26d892916ca21ec2ab89f70e0e1b845c64b8f88aa2dca5c6cb6f1592096c4628b2694df151c434454f8a9e11dc31d48339342098a2decb6902da29ba13ec27d0b7a20ca5c5cb8b16e211245b94b8b971623c452041498cbe05223d8c0450f6207625c5c2ad055e252a5c4c8e507cd01be037809a9297252c5b84b87892a2d92449c58f11252e161a084b097070d7c3974b8182ca21322f7cab30bdd04be0c7812e96ff025c04a877b90f6096a382cad50ef6119209bc1550e0a04dc0e54b7b82fa290a52ac28114a91db6478876c96f323d45b4420396d2149410181da8737146c1cd4b7793be0a8a1e2c5d70e710e2629e854107121cc447683c496eb05942c7806e925724ac0e2834506370c7c18d4adf95be2da259bcb6b0bae2cda5b1c23515f110de2d5843696af06d41b287b4965f27ec0aa43db89460f6a52ac833000609f40e4471b81f2125c38d460b8d26182a24cc257059609643338d87093235ca023c79b008e084a2e9c34d0ba61bf2505cb6903522d624c7c07103bd1ee6292835b0f71251e29b854516f924c647888e50f1b149402085c081d7261413a808101d51cd604b826087872bb441c4171924a24c40b883c314a91c6e3c6871a8d13147c505898e85071a2448e869f1daa0c8c3288afd0422251c31784bb05050ae65b58735178e0ae2596cb730892175c4af4b2996e6163c366836a8c1f0b0415d418b8c1e062c2f34b1596e214fc22a850c96272dc444b8a9180122da222ccb7108b211921bfc65f15920dfa3dcc1a90f71206617f8a90849720641258b68823f2d94463811e95f7046c08c87f485970b2c6cc825704b235d46b98bc91b35088e5b487f10445099640682648afb15f45b9482f97022dca127c24f16d50c46188882e93ff27fc5b94a6790be299a44fc89f16e11b1e3638b7086a70d4c5b9459d8b3a2dca0f2c1e516e505fe22f817e944f1e445ab4897912e2dc243ecac710f90dbe08d836e929f289c5b548a991522dc2381c94f0e0526c64d88efc8ab7156c4b84af7803a00641094aed8046007c1094ae78b6e0fea56fc0410d792b76178825c8137121c04d81de95ab2dc42328bc30a1d211628d8844956f217c4cd4715958e1c5254cc70f121911ae147846a95272c4c58a8b7e95232a644a94a8d8cbe0f92545c7af05312a2642384648e1323c44ba41538e1e054c3844a0d91e228343654a8391e22982306cb6b0e3e183218ec31d065d12d6169885f056912c65b784b5177e12c2533c2d3104526c64d88efe8cb3196427d4a5d83522da204dc02f01352956022838c849f0bb415840759342093a034c07500d209a2520c9fb0255289e2f38c11099128865b4852515f5280e5b4885f0f0a13c24cdcb690f0a17e24c0cb710a361124365419f8332067c493497d91e22ad21fcc01700220d142d783f889472adc251497596e2149c283496f9606176c4b8496d83621e545b547718ee2141a1bcc8e506f1254e6c38b691ae6176c57b4933898a072425c807b11210e565b681c906420e521e2c9f307892406784843887a7277c15143cb80660722143c26d04de0a1c1e583d30391238629280190036297246dcb6b114618a246ac0af06d10eb60c182f704d10da61b483ac9153151c1af880891471e54285489f8a7e2022447c2cf098a018c0b384b88d9b1b345b948778b5e21fa42ecb710bae27a2425c18504b90dde5b2869713ba0dda41bc0410c0520be17f86671b1e2c0c541413f827e2da23e0c7a70fcd190e3218ab30f81207e04b809509f5206e5b881a90a6e145e28b85089023374442e47d594021a9c4d3461580fa18523e6c45516e1084e10985db16d11f2e3e58b688f8f))) (q (ReplayFast.packedGroup 6 0x36640cb8b69041e2dc417f8ceb045a340451c8757021e172c2e884090f05043e5b88b690a4a0bfc67580410cbe1b641168d0105a607bc43d870d015e1cb428385bd0a121af4227845509b22db42a088c716ae0814547810f0b761522384c2ff19d61b8c1f346e78e5a1422212c42511e21b9a212cb7108c20f746cd8d99032e083c17f8ceb045a340421285cb0ba20c7410984090f0510965b8846107ba051a0f7c2ff19d608b46808b6b0166175c31641a796e2069c23082ff19d62da40d482d30dce23c4541842503de139c41b46e785fe33ac37183e6834f0bfc675822d1a0202bc5b886e307ce2da40d4852516d20bfc675822d1a0223c40d38adf03891b3e42f8a2b0ab60bfc675822d1a02096442f8b6b01661edc344cd870bb60fa233cc835160919de5b6887103b22274523465989460a8231dc9b311b518e64d787d4874713f45f683a28c3f2dc42a38bed115117f6299853b16f9174e40c86348ac329145b8445d802e00445b9845d068d12c64fd802e88bf231456489c68347117c0d144998cee19e42d98ea4892f197c56487910e620fe64fd88bf14b2249219cc429012a0ce41fc448f85fe16e2233ca010e1910de5b885250a1510965b885250a15082e10587e68807279457243e99b1e2c0a1cec23513890e264448b6a81d7262c4ef80ea81db03b42e085d2855f1cfc53942ad9276042442542a98a8214fc3c287de853f2aa45b2429796ca1224373424785be0bbc5be423f92f62db2103c54113d506663c2879513da2da20cac5610962091c0c28194832f08743f88b68832b150449d415b9bba37ca093ce990b622c2a014cb7316de2dc422a8b6b0bae00a40e081c3068d00a60ca8e851bfa2dcc24c800b16e22dbc22a8b6b0bae00a4283852516d2176c0ad853f1b0e35cc12c8d8f1606372c337830f12963d8c5b685ab0a7a3a6476a8f9f1ef63f34789812712a6371c1488b0510e63a9433b843b03322b9474681971d42157c2e2894914fa1a0c48e8dd1043623cc59a83dd07ea081c680865f047e2dbc0c0884d045e098211fc4db16ca33ac4b287170ae2191c53f8edd1dee3c2c4a088b70ed23e343cc848f120a2782103cbad157506666e88a3e832f3ba475286771d0a3b547bd8e8d0b4e3e347c787990cd6226c11f419593b22dc45b788e516e62dac2eb843712b227444fd41939292270a014cb7316d62dbc5b8815b0a7e23c429e854108aa175c2d5802911e6064c4ee8b6511a602cc178825b13f6197c47480970e7a065c09b8195030a10fc1178260832b0f943ee87f7144100a60148b7308aa175c1a3419396e62dac5b885d716de10dc4ac89d113f5056e5b98b6b16e2175c5b784550a0900be5b88b7302b6118c230892910f62d145b9815b08aa2dbc230846309b62d94494887b0aa600bc0e5876503262da42d78b8b16da1b841c482af05520a7c564819516e606645b4852508aa2dbc3b2844f117e119c1f48731104e073c1178402833320cc27e419592761e8c4f588f1025500be5b9815b08c6118449484db16ca064c1c4845516de06540028b690b5e21ec2a98b8b16da1b8422782af055a0aa414f85250332187c0b7802f0d1106665b985af16ca13bc41984fc83272dcc2d7815b08c6118426d8b6508aa2dbc5c5844f055e064c22688330e75064e1578b8b02ae056c2278b7308aa2dbc230846309b62d94494887b0aa62db437083891a0233ac7cf8dd1045a1c5c33381b712de095c6e5883505520ab40c98e85073a14e47b18fcd1ef213047898785001619bc33a8ed5092e36f45278477142221cc0cc87ad0b5e072c3b2860904e62dfc13141999d0a3ba46b9824b0c6a18ec1038eff03320a5c212449796ca27743c2845516de105c3a983570c6e1ea40e582350eca274c48889130fcd0e765b78b6d0eaa22e40e5419396ca2db41ce8ab30d1614e43a789e3092e18e40c989d282b721a45b78389055e22fc56488b902b6247c48a85fd016613ec43d81d102aa29b4097835f0e9517f648a865916c9056e157815b0bfa2d9432cc3e113ba274a2fec38910d22dbc45c8ac9117e0ab4059887b0cbe238c0aa825b026e1d940b181d116d2197c43d81490fce082c51041d18e6205444e441638f0a17f20adc38910d22dbc45c8ac9055e2dcc15682a911e21c2447789130e5e27a45b4865916d20e2445c88bf17162db41578a030e0e072c0ad80b7016607440b1465996ca02cc27d887b012e05543d787e70b5e212a0b1c659038d056e42f89dd0d2224340ad816307c21b3a434c2af16e6115c21b8b6512b227744e746598396122432c429796d2072c3d78707052e21a2023c80b008d16fe6de84770b7d1eee08987ba884b3a642d34389884a2dbc1c48b7308aa2dc2212c42516e202dc1c480b509b22dca30cc8f106be20a224ec9db13ae0fc2212c8ab07122e2c5b682a9084a2d9224dc95516e1109643d8553089e0fa404b84250936127412e44258cbe05543708ac90c3210923ddc1150f75151e2a38b7092ab0d7c51845478a8e0d7c44b48ab96e20e2405d80b909b22dca452c5af136920ce4ac8954903f12242a4841a884f109c5be461982aa1c0437085490b76186232cc6a30835155e21b8b7287130abc5b88b730cb20abc5b9855707120aa4564821b17c220a4478872f10f6197c49d881f109519665b78457086e) (q (ReplayFast.packedGroup 6 0x108c2fe82e70b0d182637487310cba22143ed440588461012187c9f312c6272215bca6914c61ba44e389a3140e21d20a6c2730c1101ae4fd8b7114d218645b8853f14d6113c035872f14c62baa035cb710a7e298c534853d089e29ac2508837138e1ba40e78e991b0e129c29d85331f3e3f345b98a1b16d6205c5b48d7304b21a2415b83dd1e26211c4ba894b0b0607940a6806b16ca234c1788a8c856f113c25082fc829b113c59a8f631daa002c12c86cf0cde176c6fe8b6b029a3a1418782b704520b14161823d1bca0f444288ceb1b7a19ec2478dc5106a10ec23f8b05142e2cfc7468ad11d421a0c57e891d1dba3bdc7858941116e2a047b684391e0e3bc40398260856f258415b82f104b520de250844f12b20bf2413cb710a4a2d02243c7551329080629f82008907121c5e984829033374423b87ff9bb22d9a122c24516dd1fde5b9858f0d9908b61168b0314f2263457f47e78e1a363c53c86891aea2bfa3eacb691ae6176c5ae47b18c622bcc2ed8d748cf319b433c469d8c661b3c33788350d3906de38681b68f5b3af453e47a99d7a2b4a33fcebd0cfd1e8e75d8ad28933257424c476992ba3a9a3a7c87309311d164398ea685970b2c6e4473d8596372a005c2cb0015095e12b8dc88d9f095c6e5463384ae002a125c24b0c6518d612586348c63092c6e342ff85fe18c2333c2ff0ccd08b611686308a9f149c2a0850e86230c442a743db87b62db2361c0150d85157e3678b7087f320342af411182220fe208bc115022d1c6e1cb892a8e171d145b542e386220b8a27bc4f716dd119e2338b7087930254496435d835a0f2218dc16f0f61097e1ae831a81cf28d45b940e181f61c6a06ec0e701ee038406e825e806702ec1b281c300650e8e5b985af07be0e8a086c2f1012e0434385472187462dca384c155025d1b964fd802e8dbf19d474289d9171109f66c7827d160519e6337867882b30b1c0ac469d960a283a33cc679141d19d634e8d7504b2095c36f830f0cea20d46fd8b711aea096412b8dcb12e208b46808b6903622b5c5ad469d8d3a095c33382ff19da123434e82570cce08b468082cb1b0e2dcc1798b708d3b1b9436f830f0cea37f41408dcb16e62dc4384869c8e1b08b4333470983760b0c2eb86e78e4227ec017469d8d121b9c34e86668dcf0bcc52586891ae60962372cdfb0dbe0c3a140cdd108ee056a122c183048909f61408af7101609f2371c3210b2d1b7e6e8800b08ee19c236cc00914b91b263c886d88d871b0c36446d990f60dfa367c5250dcd120656487ed052a072a229c4531119027604e84b88137026c064848084a3008400c82c3098a01fc12846bd91e227422fbc043008217da27bc5ab09ed1a8e6cc8d9b15ee1ffc35a464791062bf22dccb710bae2a222d3c5d70d6514be57e8a7f0b66191a20fc41f05b614ba2becb71038611b22afc791109d156e5b482c109e9124e5b9858f08850f5e5b881a916290f262318986874f0b3c270404f929a013a191cefd136e3bfa156cf9f16e22dcc7e68375163611242be428396e20d7c256411d9e26047467582ff0cce095c005810f1b9619bc41a8dd107ae21645278a1106262dcc23b885f1aea36f47e68b711f3e3b544ee82ad17da175c24a8dfb1dd22b944ae8499087627ec437836b07ce23742aa8b291d0a08d45b68f631d1a157c53e828311e216bc48b8a1f10fe187c5b783af0ece23d457542839d323a8414187491b0e21ec51385b906fe0f341e442839daa3a342af8a7d1dea126421d8b6f1ef2130424983230506105457e811914290ab61eb8b7316e216bc1d381ad036a023c1a284fd08aa2dbc0d4896d10f616bc04a855b15920ab22adc5af012a06d4464887b0cbe2b244b68233055d145e56288810dc9087610e84088987163c1a944678a6a145a1d3cb730b5e27ec5b984670b1625644a48877074e0ebc292850888cf3a64520811d19d60bfc33382570016043c6e5866f106a37441eb8859149e284418982d308ce37ec572895d1daa27ec2618b6f04122db42608f631f3e3de47898fcd11ca12542d344c396e60dd422a895913ba274c4788b3a88cf0bb40d882bb13f600ba1ebcb7305a62dac5b881b10bae258208ecb710a4a04746fd8dd1021e2dac42c8a4f15ca217c6ba825904ae372c41a8b0512ba11dc6de866d0ce20c4c24c8f131f3e2dc4432885516e61b8c7e682d307ae1b8c23343d79dd216bc76a843b07ae2dcc0578b7b14862dc40d4804100a20d6c30184d903ce142a1ebc87b07ae1b8c5c443d79d0a155415188dd046a0e8c3c889f906fe163c0bc8b6f1ef62bac2e18a1f159a140474c83d688cf27ec4a489ce834f069c580442585f6130a102c167097104765b98a4b16e10136090804d0239043e5b9810f1aea35cc3d38d9b1606217c38b8425021e35d442f8d730db22dc421a8b37040a15fa212cceb05fe199c0db8d01166e2dc2102c2f114d907be32f8466834f0a9c4c1410f821e2dca0acc1b10565043e2ad825916e21b3c0d38d871b1e2c0c5b88b69034e109408782ff19d61b8c47883e6821f27ec32f8d9b1b32065c57682ff19d61b6437186df045a340416980410a4a1c2447288ed021e074c460841d0b5e02545258b6b10f61c3405786a302b21cb452c87310b7a0dfc5b68b6f09aa27c429d8beb09d21b32087c9fb1b36) (ReplayFast.packedGroup 6 0x55c15d484395e620620dfc1bf1579208657e87a88e5f2cfc39744a99d1a12a2382caf30e092026579847e8fff37143ff44a98ed212a22cacb7108aa16523fec0950b5e1cfa3f9c53f13e11f9e0208045053d1f6650b88208fa30e8c26c47c7889e29822ffc909121e27322b3c35b14c110ce2198f9f0acd10065f6850882bb05742ff40ab8156031c200406980d21e0a3d6c22f04d11d1600c8a768987130c5b945f196d2071439687c6878718d45298e85159e0f0c16c4169833a05a40e5405996ca0104292878d00b20e32015ca1910f633b42f88d7505fd009e224845510ce2db2012c1c316d621ec5b98b6d0892163c3a281c3036a2da401380250056188c5b687f716da146c5b58a2d129e179c5b2875105a603b44ef82a28eeb374423b87748e8b2db45b984490fee2764151472f8b8e2b42384c4770cc11c166ec86f788ee285a371ca0713891b662e28ee91de11b5e1788262843b36646cd820f043a084a36ac90b04251b1e7468744807706a401d45ef8bde2db2200c3fb17c210022bace8f0ae90c2e28e830a8cb725642bd4601810601ec300463b8c6a1d8c4858a38874b2dac1d28bc7056912de29f84b684cf2b0c1334623836625b45b4461b8cbe1c24436460396d206a429286d48bab19cc252867e8b770bfc3448d748b0f176c57f876289e7361c3f344a995a21eb4252c5b31d4112861dd86e2842b107410a446b83620b0415d444190f61e142ea424585a6215c2344199833211ac5b7419986be2dbc29e8b6b0b6e09140cc84410fa206145758921122e04aa235c4410a7a0d7c4224439848e098a202c9590aad0866143821885ff0bfc5818a79131a123a1dcc76316450cfe2dd85ad0c350b1623f8477142d0ade21c89b11e0d073668087170bb905fe5818803045905463b188030c69021e5108087113104b6478880880d70ee43a482c514d6298c19f82c5025a0ee4035809716e629ac50e8a6302fe05444ac8235056e12a4279417f889e2dcc2d58b71039a17442e582c50b0e0ee4035809714d6298c15186b9050e05fa19fcb690f0a2baa0bfc8910822129c202817e839b0b142c383b914d6298c50d844f09421ba40e68b7116e60d1c009801708d60cfa250c587089e180c162858714d6298c227872f15d50b161dc8b7116e62cdc5b486230b0e2dac2278b7316e2175c0e7863b00d605440a581cf16e22dcc5b585d703ca0ee404b85330a76128425286a908ba211c504896116ca0b144ee842309aa102c1fd463b88ba16e2311c6e90f0e0ae45b24603839e180a2c3c8f1148113ce2d58125110a289c3ec433f81f21cc42c340918b560cfc04844c996e222a454844658b56210a1e2c9ad0fe61ff2096cb710a7a0ee40358b7314d6298c50d844f0df6188c5b584f308ca04b4374814f078a2de4264446589e6188c5b5806b07721be437d8b710a7a2dcc5358a63089e119438287db0d8e21a414781cf10de1ba2279c35f16e10ee65b883b906be13cc37483b916e214f40358623029e113c5b5887b16e21ce431d460396e616ac5b8846b07ba0bf21dcca6b0c462dac27986e914d201ac0a88b7114c6113c4fd83b913f601ac27986e902a223c44e443b98772053c04b818316e214fc5b985ab113e2da456e83c501b90ee6575882910f6197c53687950f0a23944938b690a4a2ddc4e783b905a61b5c5b28041071a180c4388a970a6113ce5348a1d14c613cc2278a1b00d6188c5318a6916e221544328a6b025913ce4fd865a825b2dcc5b586f716e20d7c42684f3025604b436c484d96e20d7c07c8b6b086e2da438f8009132d1bde5b886f706be1b64279843716d20024426486593f6298c5348b7110aa188c5b58b7314d62874227865b10ca0d7c00b801316e211ac382899690df07341a3465b81f2296432d4865889e2192434cb7106c62c4a432c1cd068d188e5b88b7314d2298c22785d710ca2dcc5b885d700d6025c5348a6b14c6113c0e7821b07ba211c282853f0a7a188c178865f13f60f944148b5316d1219637488550b560bf45b98b710bae0f7c1ee88470a09215629e89fb138d156642f8558909f12c415d484d90f6197c1f246d996e227c436c887b11461f6a41ec6cf10690d9e5b58793149101ae5b98b7100d60d9c2eb877b16d501ae0358b7116e629ac531844f0b5620f453489fb0c322dc241ec70508ca0bf441bc3dd07be211c1478aeb16d50d9e0358b7116e6113c1b38b6b0bae20dc37481cf08ba211c282483786ce01ac22781cd16e62dc45b585d7068e07042824609891e1d8a212c42b0849161e5b985ab039a19741a38a750fb50d9e3a483670809139e11a836a880b29ac531879515d50d9e5318a6b0e9201ac227887b02fe0d9c5b484050cba1e4c3ed440596e21ba40e78a8506b50d9e5358a630f0a24ea0bfc43716d21e1449d40dd96e22dcc22e85570a0a0f7c14740d796e605fc062c345092501ae5b8853f16e601ac2eb8b6b0ef6129c2508a6914d629945318a1b018a28745b88b7300d6175c5b5853d0ef6129447f82b701f22d8a062c60916e6175c5b5877b09ce172c27c84a7094214ec29980d712b20a8c46e89df16ca224406e899d13420a1c2118393071a031401e883c81af2dcc2eb8b6b0ef6172c25284a7094214ec299872101ae27cc4b189a7012a03742748b070809035e1b380d710ea))))) (q (q (q (ReplayFast.packedGroup 6 0xbf446e8b6482d32d9446e8b6513ba2dcc2d78b6f15921cec0b48b7316e2051c23184610b022dfc7898ed516ca1ab47b185af0daa2dbc2608f791dd233ac43d86811bf60bb4131822904662c5c30388468d033e7c3338dbd04ae16ec41a85b51b8a20641898671087637446ec84771d32361c50b888d0c661a0448e87d31df905a60a4865f10f6063c36489fb11de296411a87bb02d1206e68087170ba5205677f84bb13821d9401347d39dfe0ab44e089bb128212045b48d75091e17b2387ce99160a28f44378883142d1b565b68b6516e21ab65b985af0b1e2374390466992ca072a324cee91dba3bc42768901082a103c32682130c9118ee3c284468c132da46b985db0c1117b66de87790c623bf477f84151de2270451c85ed1db917f64448edc8bdb1dd4444423b9dd23a6433486d50475158e56487b288b3070422c450d9eda1ab435784c11f2505a6345816889af0f7c42343018eca0c02134ce851d32361c134418196d60bb40c041ef90f61a9c38781ee879b11dc6e88dbd19d62d943ba8a530f0218d431d811b0ac50f0e26b85fd0a1909a616c87810785049e74c8ea1024e0f32113cb6b16e206c45a7418192c20ac449485ed0302089c134447f8dee11fc3e9824a8d5b1ab45b746499d32192416c480d8cda1a942608f7a8d5b3dec35641538cbe27ec0a9480b87de216a401c7b309b9054e5b281531531192e2768901082a192c32645bb8cce16ea3f9c73d10691f1603881e28f4712ec3bc44af88c2118c2578b6a8d331a0c276891d1eda1a947c08f990d3112be26d84ae8d5b1a94356475b81fa28145b8468788fa1a1a397c14300d9011e02383e88ad703c42b588868dab105450a46a18e5e0bfa13ecd01060d056e6e8883d04fa056a2bbc5770d4105463b186d502a11a862ac86dc827f296c260813e8d0f11e42cb45b1837616521ffc88907fd12963d185b10949175633985d50b6316c43e2413f8d3e1a8207ecb73027e2db4360802b13ee2dc44a486871392175c47688ef146e03f2343c13f16da2dc4224898106ca20ba11ccf6516da199411c856d09461a1c108472f90060fa2373c4a304211a662b386988dbb128c18246c39de221fc45e41b7845a200c0db46818d021de448e88688d43159c7cb8699860a15b4251468785ea1a9433683ef1ef119de7b686648ce33a6433d8b5f0e9d0c5618a86a08cdf0c547c3466d916e1a82332c8b71f0d194677b8f0c8c673bd434346319dea3c32317c6330ce1183633686708b6b18cc337400b801619ba2b3cfcd0ca115667e6866489473f343174027889e009a241c623106d0f164d483c487b7146c1ed44538fe62dc2185c30b16d9111e5168b6a87f30f74361411190f60fe2082c105022110962ac8b64873316d4212430f88a62db2184c48316d90b6e40a8b7084970994125427b888e2e0213cc72f1119099617f8630836f06dc581424188761a0a11fc9f7135504fe09f8b708407128c285413f96e6080c5b78455027e08fc520413f96d2080c5b781830b5a09042eb813e848316541018b6f0b5a060c5b481bb027d08fe478889e840700ac4a48b1904062da420b83990546203c346830f051223c44df82a7133228ca07ec0fd0eb61832101c203101e203452c8a40840700ac000875b040603ec1cc42038e3e00ac3ac82e90dd21d9c184420196ca277434c402b96e20804015845516e5066e493819f033500ce01988c880572dcc101802b04022dc4230846309b62fb417581bb0e8d080e1008b7116e611245b682030eb22d9442c85af00560bac5b7844f163200044ee86970ab228dc432871f04ca071a118c9fb005d080e5b48b7300560bac1008b7117da06ec4fd802f0c1d08065b88201005606ec479823d0dcd08060158b710bae2dca025c04b040107ae04b877a83cf0a3c2ca413f90ae290447688ef146e1b743068621012e0972015c02b10ae0e22015cb7316e22da40158455113e23c4520405987a20f5413c402b90162dc45b481a900b200ac1538b0112b222aa015cd7504b2236c5b68b6f11c600044fd812b11de28dc01586cf16e22da40d4880b0082149402c88f1112e15147e68b730cbe079c7428f9f1e26206c3e38e99027e2c642608f631ef218cc6fd8ee9126a07ac23b856704063b54680883913ce21b413d41eb96d23bf477f841516120b6c33b41e796da27ec5b48041163222bc472837d11f2094c11f405996e22da4292880b008206a45b98bed117e29044fd88f1086e16bc5ac83cf059e221410181db04620904366883303ce07ac13482a3011a277c02c48e396d2187c5b948db8d82202a45fc8e51481159e5b480af15be159a455c3cf0b0122161e7835290db08b43188a1919d91bae5b68b190bea1b84375480b96ca2864406880f07691e6e3cd880b10d91ade77486b71dea12963d184a50f5112fe4428570872b2db42c784bf0729223674c8b3f10dd21566ec863110aa2bca444ce8f1d42191a25fcb6d0b1e12fa324cb5f0c91221643a888103a9220e6f382731bc9220601180210a5121fe08981150c2521d608d81290c2521ce00c801b0a5121be5688b5f095121b64de82128acf2dc402884d90acd21a64a08fcd15b51ee622a87b890cf079c4a148658d1a18841a88af090ab2bb44f3447f88fe1bda426c52f1db905fe6c7817e8e0b3744382484585d6) (q (ReplayFast.packedGroup 6 0xa7c5b24591915a2a8c30b455794b6159c251437b9b7a0dea1b7c455080a155c22e86bd06dd0b8e453866f0f1d09fe17188111d1e09fa2bbc6670d4216ea0bfc4f30e1a05fa052cf99014915667cb855885eb3e5c17a45679f2e0292297ce8f0ed113c67cf8566896b19cc31944af8cfe18ca21dc43b0c6511fe3398682852319fc341426584ca0a42237c52f0f51116e2978ede88b32bf476f43c387862dc21bdc37b08fd10de34c8b68884b2fb425743938726116a048c5d70121104642f857687ff11645b843f980220fe21bdc1b70f610d3e1898670856b2c1433c867085631cb421b422788e22d9209acb6910be13c44cd8a94812311541bd403196e62dbc2d6813516d60bb4113809507921d2426f8b7108aa00c40938b6b0bae025417683a5046e02ec5a6403196e2175c04883390061089e5b9813516d6089c2eb8b70844f0ad41dc8b73026a2dac1768b6f0b5a2d945b8822708aa2da42c880290b0612d415883ff09de13c409389dd152a19642fc42b596e604d45b582ed16de16b45b884550bae00a42c1823d056904d65b78b65084a1ab45b98b71012a2dbc2d68b6510b204d42eb88dd06d61c84513823711d504d65b98b7116ca21645b78455012a16b41a789dd07c20b1447987c316da08dc09a892d082211bc58046ad8e92049c46e8a1e826b2d943e18135160110965b2894906d504d65b286971306109409a452b9b32366c107852a8d471b5c157463796e2149439682da8477006411d44718c6e1d4a0dbc1b70b750dee1af871880630d7c29e8429108e11642848929038a014c018837b08e10e96131822b07490a5e5b28f8d1f1e1e6440e8aa7052d18fe5b2881713ba25f214bc63f052d1a6628e847d03b119be20a84ec8cd733ac5b28d010e2e18d2332c7cf1685012e00e804a8c9b226c3bc46498a860e621d6c0950b6e0eb2323c87310fe1ad2145c88105150a7e34b829e8c872b44254888110ea1fe4382460984ca3762303c80b1ec5047608e85e68bdb361c24745d5805e28922c9c0091ae915de3f487550f0a190a2b6c44f0831135e00c84d68a1b2dac494876e89af00843798bbb159512965b2885f03b90af615e8b6a89270bac399444596d624a43db404b8032012a1c1c3830b250a2e439828b0ad105466de8dd108ee0544529442d872e2b62125cdbd1ae6092c23b8a16881b3bc443988bc87ef0fdc1fa84fc87ff2dac2eb87b687732dc45b686ad16c908e67b28f9f04723c4c4bb43b19ba211dc1348b228727146c1af832107760e4a0a9c27902a62b42062c0c516e50ac63c28623056101be5b6844916d20c2c3de80c90a3a05b42c781b1058201ba1b7c4d712950b665b582ed0afd0b162168b7284d3361c304426799d6206c5b2423b85da007c010891b177e099a0e6cceb039a2d920b4c8811475054e6de888110e621d414687f9077104fe2c089591695049e5b9816916d6049c2eb8b70824f33ac3338dbd04ae16ec0b48dfd0cf220d4582867116e62dac74c8dc51b0e2d941ff81270b8a054c68087171ba211dc6ec85d3142e294c59f85d51d1e3a8432384a513ba25245b8813f08aa16b420685831daa3d8c2778edd12ca0dbc10b875704763a643338dbd04ae16ec41a8b051b8a376450b8b3f0cf219c42ea85d314a63a3c7508647094a1a0c76e8217061a13041d88b471f3e2d4c6b982690c9e0c943368567060a128c2b68f970cca3db478984ec84773dec7898573088a25047cf8b531d0a296c6b982d9047504fe2e286831f3e3c4c2498f631daa247476e813e8477193c34c413f8eee04fa0c0caa50395054e74c8ceb0cce36f412b85bb106a05a46fe8b051b8a361c5b98b71166e35cc2478b690bb60b1459f86790ce217541ff81270b8a1dd444484a50d063e7c2e28b7316d6124c2d78f631daa3b7410b830d0302155c22e83df02a5060609f8f131281054e4238180824f2d940b483ff09263d8c7748ceb0cce36f412b85bb1bfa19e441a8b050ce22dac5b98e991b8a361c6e884770b5e376450b8b3f0baa3b5444686331e26277448e812716d235cc2ed848f0eea222474786b712822dc47cf82ad027e0f741ef8455108e17b44728e85030234040a9871705b219243268f6d047619bc28686af101a3e642bb4181812a06022f6c3e11569049e7748e9919d6199c6de82570b7620d40b48dfd160a37146e88dd908ee285c59f86790ce217545b58b731daa22343198b6507fe124c7b18f13123a27746c38b711f3e2cdc68087170bba174c5298e8f024e1adc4a082ad027e25645a98ab4827f2dbc7bc813e89272dac5968b7087ff2db40738b7082d305a45b2894906d505a65b281690f261e44273416999d6199c6de82570b762d945b8816916b637ec33c8835160a19c446e860710f63b5421d84931ec6361c2238d75091e2da47898ee90daa3a646e28dd108ee376450b888d0bda18cc4a0830d1f3e0ffc5b2836b12ae1a021ffcf7b14b620342b38211094615b47cb8f991f1a3e3c3cc86a31f0219ac44d877507fd1a0636483b48c0f33ac3338dbd04ae16ec5b28b7102d22d6c6fd8679106a2c143388f131dd21b5474c8dc51b0e2dbc7bc84c11ba211dc3568dd9142e3d8c76a8b3f0baa2234319891d0d3e21ec2238b691aea123c2f6894114b63e5c2ac821109463e7c2b6416982d22dcc5b884550b56) (ReplayFast.packedGroup 6 0x2da427182eb0f0a2dfc017887b055e212c512822902c623cc227844c826711dc7748dfd14a611bc77886511e26155a054c67f16e10246175857f046219f202bc09119d6199c5b287171a0206dc3678835095e11dc6e8800f1b7a1d7c5b3831304ce2c8c24c8b71024e0d7c2d7803116da13047b18ee91daa2774271813f089e118422a8f79026613bc39d8c170746211c78981a50876155c3bc8efd1dfe2144191841312f226ec48681f70f5e1c4c3aa80a900ae1584563895102e904ce09f844f01222d944ee84e30b5e00c422687af039a06cc09941cd80622b24018813f089e02442268b7108aa3de4007812716ca27742718ed50bb633ac33387171a0206dc3678835095e11dc6e88dbd0ebe2d9c1898267164612642e38d8716da13047b18ee9088237f4529852f15a210ec0e6809116ca277427187af0b5e0b040ba41cd9ae609fc45e8ef10ca23c4c2ab41a589521214742417596ca00c44fd865f0266200c3c288b0827f003c09380911daa176c675866716ca1c5c68081b70d9e20d425784771ba236f43af8b670626099c591849916e20d7c2e38d870b5e00c45b684c11ec63ba44dc8d730b7e14bc568843b028e23cc514863307be0f742c687790b723bf442885430a6a0fac4d0843882672d9401889fb0cbe2b244b58551103e1f82048c00f024e2dc45b480911ef200c41af82071aea33ac3338b650e2e34040db86cf106a12bc23b8dd11b7a1d7c5b3831304ce2c8c24c85c71b0e07342d78b6d09823d8c7748ed51372118c099800f16e22da40d8812713720d7c4f58463096221ec04941339bfa15fc09983cd05e23c4c39d852f068a2b4401c843b13f6197c2ad85570aa60c043d1413396ca277476a8d7516d21c5c68081270b8e00c47b18b711bfa15fc1788f1304ca25642b281a7027e27ec3458691122a29642a9802702ea0dfa049c9fb0cbe0ebc1d983b70d2a1ed41a2400f99d6199c5b287171a0206dc36788350b5e37445b88133001e00ac26b849305d637f441185290afe2c9434e8b05045635cc0be81830e7e182404986f706b612647bc8b6d16ca21ac01884c11ec63ba476a89dd0b362c640ee84e31d0a15b42548e9908761e7c45e8ef10ca23c4c2ab400f82662db43ac8b6510d62dc401889dd163207741bb829f09c61b840d2844f06ae106424487af15622ab43ce8765001e0adc4188714834b2d944ee84e300622db443581dd0dc22c6434b8b7107c20c444be87e90eca21740078825034a06cc15b854f0bf10696018876516ca27744be822710d60ddc5b6850512ea150435886e90512152c37883e482672da4160813300560692099cb650b5e2db44ee8697163218042278b6d16322d9434b89dd16d20b045b881b10a4a00c432f8ac9026600c4564865f13f62dc42278b6d16322da42928b65105a21641a5857f05e2137418081db03be00e412187d082670ddc14f86ef02660114375855b06360d2c2448a8711ae2d24180467f86be15b60188b6d16e206ec537856d0e9519ce3bc855688e32d944ee8471046919be4a0865994b6159a319c5af0af60f7c1ee8f13108e155c2368f788c03196c0d3410b96e200c44fd810b0d7618620c3c601030d0a5e4a082968c0f181c7b2400b8596002a2bbc73d001510ce2bb873c86f705fc39e42f59dd204343ba877908de25047788a5b09da0bd214bca5b0cda0a5a17ac78f0ace3e4c17a84330609043620785cf1596131432a8711021a1cfa132cceb0cce16ec36782650b6a2c141898d87091e0dec24c8dbd1dd237441e684770a5e2b4421d891d055a25043bc8631082a103c77882130c650b265a784b10c1d008e011801b05ee16bc04a82c88c9718fc3cf44eb907213aa31fc8090ded0a36440887305190dbe76a836e8c5f0f441ea888110e60be458f45fd93ea21f2264c2e10df912be6e884770c5d117e36482e888b727cc22f44519d322ba422d43e78aea213212fc45107ba097a0fbc1f716c90a46148892f095d021604a85af01090dbe1f3811906dd11be74c85fc87cf3b542768b2b06df3a64325419b9172066a188cb65033a25fa105c20b0fb50ade2a88bfb0529044652d86a509e2084425180a5056e1e3a04fc8f10ae500c65b2803116d62dbc5b98b7108aa027c4ee81110a7a0d7c264804f030a21ec21a8b6911ea0f9c48b893a8223044404f43078ace1564373411196ca2dc45b989dd07ce23c40188b6b0aaa139c5b78455086a04445b4889f024d0a5e2b385590db9027e5b78b7316e2115404f89590e85027e1b58b6480632dbc5b98b710b5a175c31f8b6513ba2dcc5b78b7108aa175c1b9895912fa00c429e857d07fe0d1a018cb6500622dcc5b78b7108aa175c1b9895913ba25f43a685ad0b0613bc0938697013e175c5b7845d07be1dfc423877b04b600a449b409f80622d945b98b6f16e211542eb837312b216b42c184ef13ba25f43a681270d2e06742378b6910d60ddc24484e3052e27ec76a8ceb0cce1c5c68081b70d9e20d46b983070bb6210c6e88d87062222342da831309323c4c7bd8ee908ba0f7c1b7843b108e16e47b1897505b614cc29d85570e0e14843bc8029013e2c2231fc20916d911be5b98b710bae18fc5b7445b90422d7c237445988b22d7c22d403f898a0a1c01f455792820c9c34f84f10aae0842319c27f1179185e3c780a4853f))) (q (ReplayFast.packedGroup 6 0xf944fd8ee90f66058c3098ad1096a04fc283852101a20f6c58488ad0ef2072c0a88a7b022d058601482c3056504fe32f89fb11e2186447488b9026d010e4728b730bae27640d28b73165a2db44578b1913b2175c2cd875916de17bc2d687cd0cb628bc0b0875d03421ebc014813f008623ec32087c9033a0a841c382c30d3506965b48159016a02dc26c83e116650676474865f0a822e142ec419b95562dca0c4c7f10fc5061e76a84a90f3e3b543bc86310d8612ea0bacaff0c7d026e5b6851d02da026c3c4416993e623944ec894913a502ee20180bb0f022b8a0b1c9fb1689057668084f282a32dbc7bc84c10aad04fe55987590c5a0f1c2fd8623048902b609d80ac826713cc3af40a98e9e02a2098caff1a0202cc127412d89e6361c5b48d730bb62bfc57141278eb62dca086c64d1281042e15c8d00818f085c36c865081870e6c5b840c191e2272205dcd01045a2152023cd7304b22da44468ad1142e220443a80470ebd02e619d836881570b040d8884f0afd02a628c84a90ce5024e21e85668007000c5b940599ef2196202bca550fb1012645e805908dd011623788bd02d2294a01cca5307cd00ce76a846f1de20dba007cef10ca22504019400396ca003c0018b710bae2dac1b5895700620ee4000871f10be297a007c00f16e22da40d486030b5e2d9400185d716d62fb41b588dd16fe1b3439f8aef045208bc50381e10256219c0964033864e13b418a893f060d00ae7748a3d15a210ec48e869f09e20844251856714b625043bc8631082a103c77882130c9622f2007cb710006175c0188b6516d60dac4ab86808007000c5b880e680072d9446e800f00061ff45b885af09fa08cc2bd809500560d94464810a8057003c0018a4303f207c45b885af0b921ff4015857b089e2db439d803100662d9444b856114061064376403396e216bc2e4809516d2180c29281a900660f7c1ee834506b6157c01c886703b500ce5b4809505ee1ca43fe85af09fa2bbc57a858d045210ac211898e805716bc411844504520f742308584800b25cc2b34003801e000c5b6802b000a2dc419c804510f62d943c28446800b2dc419c80450f0a2d9442f842913ba02542d7803105da12c4131803307be211c15d822911e6118c21684c710f61bbc0028480806702542d782ed04c62dc410d84fd155e08cc0194045812a16bc5b582ed04c601141ef884712c21434114846311e501162d7821b09fa118c1148a5680572dc45b289dd012a16bc018812700021e1c34b8b1910d61d640228785082e28dc2388351033a05740154045812a16bc5b582ed04c60e9411b80bb01721364479402b8dae1202001c00f012a16bc5b68b7116d21494022835f08520ce402b800307be2564413872d09b2118c580805300721ed405582ab065206240c3825d0211000e5b6800f16d201142d784fd0af62dc47898ceb0b76199c0158dfb0d3a361c2198835160a35d42478429012a02f4324858d116a0874382849910ee0d041af85c71daa0b642928f631dd200c40008ac9075e14243118003009236f43ba852f15a210ec48e82ad128220543bc404980622b245b88b690a4a2d9442c86970fce0122022cb7116d20b645b2852513ba02542d78031024e0004564885904021a5c58c8045009216044ac81a6809301245b48243046e08f40ec88910dae075c3118185041617a432e8a3680932da417681b105822cc41314003812a02f40018aaf098a0bc444882af030a04c2015cb7105da06c4164400f99d62d9438b8d01036e199c0078dfb0d3a1b3c41a8b0508ee37445b58049005636f43af8a17093216bc26b803116da13047b18ee916e2277405484e300121e6c50a8ed5111a10ec0498e99094a33ac5b287171a0206dc3af8a170ef218c425d8ef1117a1e7c2088e8481270c340498f63061a00c45b684c116e214941eb8f791e260a5a049cd730ed61dd42378ef11e26250433682ad09e212141828e8509460dbc04940a980922da42a38b7116da003c0248ed519d6199c5b287171a0206dc36788351bf62c1423b8dd116d600ac6de875f142e35d43b58b690f2e1dd429781a90c061a7424c85af006213047b18ee908a211bc086843b0ef23bc418683250cda16547bc8f1305e901265b2800f091a0122049c6770acd015e5b8835f0a7a0dd422a845d07be1442024cb7116d214940078b6b10f616bc5b6803113f6197c5648b7f0092015c0d68623036a1f7c30d82af068a001457a84c509fa08a427f405796e20d7c5b58b7f0cbe27ec292887b16ca16bc284849f075e0ecc1d0846108c61a5429683fb068a024c24283610182031c155832b018501260188ac90cbe27ec5b289dd16e22da4292887b024e080434b8b19008a066c26e861b152e1e540ed400f9daa003c02b85af16e202446b98b6519d6199c38b8d01036e1b3c41a84af08ee37446de875f16ce0c4c3358b2309321dac0dd803116da13047b18ee913f616547bc80a909de1cec59a83a3034a1214231835b09b23c4c21d8e850aae1de4318840f021a3bc402483e7005e37f40a840a980ae2dc40dd85af01222da45b28a6703ba003c6b989dd09c616547bc8ceb0cce1c5c68081b70d9e20d425784771ba236f43af8b67062619ac591849900622db42608f631dd202a4446843b026600c4564865f13f62d944ee8b710122) (q (ReplayFast.packedGroup 6 0x1d7c15a870f037d073627681cc83e3010c5b58b690f0a29220dfc2410ef206fa0d7c69f064a06ba0c3c4f10c0e061a0f0cf7b16de1de44a08a5b0d4a13c410884a30ace02947c787990f1e134427541df96e2118c27241d996d20b3458441d58742056c1c641cd864e24fc18a81a6837f24744a081b38d3e06be52d81a789e2061a0d2c2e10c35066e0cd8b70804b0094473419b96e616bc0218b6b14921e543c283cf0e41061e2b384a3042102ee0218b6b01fa361c6ba8d0115fe13cc6fd80ba82e3010c5b5870300021cc40218b6b0e0627dc07e841712922b24462800114b2197c22f881302e1058e020804316d608d40e38a3702b6073c2f182d3089215340b1882682f71e4c49c416f8eb22dac42b8b19038e28dc385868d06a21b5a029ce851d321e7c7748f7b16de3b5441a8b05056a223421d804d123a250452d86a509e20c142518567014a3e347c787990f1e134402941638e5a0ac421b895a809b1e7c774804c82b7277c15140bb9ba202ea0accb7306be12b47bc869f09e20c14251856714b63c4c4a0414b9de2003c260823882932dac24b8a48827f06142484137857e2a72097cd011ba222f425f884c824f2dc428a85330a1d045e1a688c0809b061c08a804c821727ec32f882911720df42b1813680a7226c275400d80a60032075cb691ae6161a021cb7316e2175c0758b690086115440b83e10ed9010e5b78ac916de049c0218b7116e603ac5b48a4b0a4a01040d882c703b205bc27a810b022e0d5c43d8b19000229b43bd81630cbe025c0978a870b5e210441d87310fba052c0c2835104c1045e43d8b710bae26e442e813f0cbe2a5a075c0eb16e20d7c08b8b6f15922dc4075835f022e2dbc0938b7300862dc42eb810b01d62dfc2d787590f0a2c640a482f1054a0bb40b187ed09021b841ab88ad13aa127a0a4c84b15d5045e5b98b710bae11541ba853d08ba0f7c2dc40eb96e605242d68b710bae11541f0837502161d640218857024e1e1458c845708ba0f7c42385050a8205643bd811710f6197c4fd8aeb0a4e186c2a485f7115a067c14d80ea82b322940c28aea8293042c5b78001024e2b2402184170eb2215c3c28b1916e616bc5bf8149024e010c5bf8b730b5e2dbc564878505da212c57541498ef6052432f88ef14b21a8c51b814b06a104c628c838f02a1045e0a4877b15d623c42a482a505b5042e5b88b7316da175c073410588761de40a8404380862dc2068c17b04c102a61ef8626808b22f443a8044810b101c10e4067868e11740d7857880af048408b404d9dd23b543bc8631081a173a021c0431d0a19d46fe81271b0e2dcc2eb80d108c2118c26d81591ae609645b485db07d21cf441a8b050e9e042c22a8b6f089e11245b68b19089a374476a8f631e2601342e281a5095209040a8821707ce2b244f988050fea015c5b78ac9100a16bc45282ed0ede02540c282631092264c32b893b04e620fc37d86f50c15015e680857119da1a5c244877f083501365b980570bae3ba40218e850cea37f40938d8701a2118423184db02b235cc12c8b690bb60fa439e8835160a1d3c22a8b6f089e11245b68b19089a374476a84c11ef23d8c7898ac913f6197c04285af0bae2294176876f012a10a4570818504c6120c0268066810b340457f8705095202a421d840f02a207543188ef107ce15c4676838105e2200a033c0bd00cd015e0938b730bae0344230846309b605645b4810b08aa2dbc227844916da2c642268f6300863a146fe812716de2b246c38d7304b22da42ed83e90e7a20d476a870f1d3219d4582874f16e63c4c02b85c5129220144628241034a05443cf8217117a3ab4757887f11ee20e4309894506da021434984d5020a276c31c8879037d015e774843b02a21de43188efd1dfe10542078ef11382285402b4117807a0f0435540d196e6175c08b80d113722da2068cb73024e045c1af80d11daa010c74285d71e2604c45b985d7022e0d7c4a581c30382023a098cb6d0eb22c640d38f6316e6175c5b6835f026214f42be83ff02b504c62e289f30cea37f46c38b730bae26e46b982590d121cf441a8b050e9e37442ed821b07ba0f7c423849f11a604c41ed82f105da197c38288ad0ac6340426e84a90fea33b41208571033605420d3cb6f0a7a15f41ff808e834b220c50b419b87ce085a085cdd10215058610b8150825b128c2b380a509823dec3c7410b821604b208bcb730bae049c10d83dd07be211c46982f105da045c0938b730bae086c1ee83df108e234c32f82f101a20fd447985af0a0a15041f28185046e098208bcb691442058431641058cbe27cc22d8475020a071c354870081a3045c5b985d701a226e45b440d196e603442eb81c303820d1410d415b96e6175c0cd40d1824e361c5b9811706be21746b982590d121cf42ed8ed51dd2010c74286750bae37f4789846d093e14144a58b6f1ef21484068854316da3d8c260815b02622c14469870505be2c2405441a186b623020cecf6302a1045e5b985d7024e045c5b480410a4a06c446581591496234c17881618cbe06c45b985d70a0a21740148541060204fa08bc1271b0e2dcc2eb821b07be0f7442388d305da34041bd870d05de0b7c1788b2d16da1d6458c8f631daa3a640218e850cea37f4789815b160a19c451e81610cbe2dcc2eb85050a82) (ReplayFast.packedGroup 6 0x2dc40148a4b16d100be16185d50ee500a65b885d7005206ec033802f089e115423084630892042c5b28003023615cc46282eb012208dc5b482d303ba1b8410b81a7004e0cfc114818507ee0972017cb71005200bc0438ed51bfa175c0dd82bd1d0a1dcc077410b8bae0b0c26d8a2481df340438680fd1b7a095c0dd85d71d323c4c5b28ceb00061c5c4ee89490b8a15cc2d8850512fa28345418835056a15143658f6304962c14290888d0f3e09040a888f3018e16245a840878326175c3b98002805f27ec043802916e2175c4fd802f05862892043cb65066a000a033c02916e2175c2d88b6e80532dc42eb808708aa042c0338b710bae06bc04385ad08aa160c0f280ef0bae072c43d802881df04c43c280ef0382070c1a340ef8ef6025c4fd802f035e163427785d708aa0f842d682c30cbe1d1c09b850505de1504299861b0d46051446188ad033e08cc0774131835e0b0c09881c103860d1a098c02908d1042e5b48a8516a903be13a80ee80cf2dc42eb81af010e16b422a858309de0b1432f89fb00d600040338b69089a0414085845d108e234c17881548217175c0d7845500ce2da408287af02160bc40e588d3016e07041a3410b9592197c4fd87dd0ac629ec36941059592197c43d8b2f0881019e56481af0cbe27ec5428b53124a29ec0338aeb03a21dea043c1af008611dc68084f31b0e0dec6de8835058615dc32f8ed513f62dc42eb8e991e262dbc564810b0d9200bc43d8b2f0cc637440bd8ee90ebe0e745968b671d0a3d8c1a782d5147a021c5b78ac90ac61e143f68613097604c2043cb691aea06c4307852515fe021c17786d102a60412085cb710bae042c0e081c309b2023a085cd011b0e0dec0d780431b7a20d46fe8b05056a2dbc0008ac908ee0b0c32f8ed513f62dc42eb8e991e26234c23482f1016e13640aa8701011e08e42b1810b07ca37441bc861311e206140bf81331d0a2cfc3cf81611daa1d843b886a90a363ba421d804d033905863f68653117a0a4425d8f6302c108e60fb81ae846f06ec42288228463361c57f81750bb61dd41f3419b96de16b4259819a8457025c2d6825c844f17d41a5852704a5072e178887b0701053637087af03961d940a641e19012078210fcb6d011605ac184421d8b5a267210bc8f10a82241c2b086448237044c08d420b81d62c8a0bfc4771b7a37f415c8b051a0205fc13c41ef88ee37446de870d04ae0a040f741339bfa1dcc0998a16840320d415a41f796d2149456f40fd81fa06ba0f8c099097105fe0bf866082eb08b46c385db02e907be11687fe83c311dc5b341cd85fe1d7c5718dbd039a123a0eccb690a4a01040eb41d596d214743e541a196d20b3c020852515be21c40d081da839b03f46c341b385862da45108087113201040af8525034102762c786148117022c04e41818f7a032418540fd808603f45b5411b800625245b289dd0772046608c811b030106be0018b65129227744f989ce834f17ac19f899e8337131439a418796da3d8c3cc81b2825b3d8c5b68e99111a1de44a0879f117a3bc42768677101a13c4096821082c72da416780410e6d02860218b6b0142058c3c88793046a276447289ca82e314ec1cc41638086058c4a7416f818e3bc44a08a5b0d4a13c410884a30ace0b8c052416380862dac43d4159861a06ba0a4c5d10a8610ba075cd8701d504463528187022102860508b72825f2dc441380a70e8102865b8819b00862dac09780410a4a0f7c1ee872d014229243c287ca81770e8435c82a2814304bc5b8819b07be0f7405089590a4a01041af80bb17da075415840bb83362db458c8f63025e2dc41ef83dd0e5a3b5478980a112b21494020835f00862dac36f8e8501fa361c6fd828303be127c2af846716de0da42b285430982340420f84f30fe62c143a780bb16d61e1452440bb9602076415387bf19da02ec2548241123a05643bc81711dd1045e2548116825f2da40218b6b10ae0e2208bc79f0ef222f44a08ef1039903de5b487851ae6361c2478ced031e280c0f7866881a71de44a08f7b03c2296c7c6880d034d02860cd8b7100862dac0f880410a4a02845b683df07ba1cb42d187850f9502860218b6b01fa02845648b7103e21494020819b12b2105c000887b0cbe27ec5bf83df07ba2f84396816f022e2fb45bb876d02920d9c2d0878d071a1d04407868502c60aac06982e105ba076c1948a8710e2173454b8225065a14c410f80f707b1045e76a8e8500862dac36f8dfb01fa361c58c819b12b22dc40f885250142105c00081f707be0f74396887b0cbe2dfc5f0816f16020a9c3df8ced0b761fcc582874f1dd235d42478e99147a190c21d8f1313f6130456480410eda05240ad81df05b60e3440786851ef20b840ed82dd0eae173443881170e0a2a6c463879f025e003a0b7cb6b0002105c3c2816f06b223bc3d58aa083ef116c17440a196e207c429280410336010c5b583df07ba1cb40fb81f116e2066c1ef83dd0e5a2dbc2d684550a4a01044ac804316d603f458c887b0cbe27ec2d085410a6608044e7812b09f229241b388a102b626fc35c87910f0a1cc451b8931054e058c31086850d1a076c16e82ab130a01744388329033e089454387dd043e02842a4420196e22dbc1ef83dd0c6e2a141ad41f796da29243c287ca837f0b2c6e88e850fe6)))) (q (q (ReplayFast.packedGroup 6 0x4ec6ba85c51ef22dbc01d86c109823d8c015402d8cc602bc01984c1005a00ae0508dbd08ee37443068153160a0d3c78985af1daa2234120891d0d3e06742b38a5b1282031c45e8ead050e2dfc022873f0bd900160508dbd08ee374430685d71bf62fb478980031daa00145b48d75059e096412b8281160a0d3c45f8e85035a024c0f3809b013a01f47b184e10055026e0508ed500063de45b78033098205a4016c02d1ec5024e6ba8b6916d608b417f8d0119da21ec1b58a27023900ce5b482cf16da026c016c4c307ba17c2015cee9111a10ec7bc8b6f1d323a140b4804d1f1a3e3c4a08a9f113620e408b40059daa16bc0018ee91ef22dbc2eb8dfb16d6172c5f68f131d3200ac4ac86cd0fee255c2ce84ef16da3d8c26080e11d0a19d41da89fb0d922874317867b02ee067c28c8b05123a28f434f8ad1000900ae0508dbd08ee374430685d716d60dac67681531bf62c141a786671daa16bc7748f7916de172c2e88f131d3200b457c80a117da130c1ee858f0746000c3a88dbd08ee374430685d706d633b40a98dfb160a0d3c76a8ee91ef22dbc7898e991d0a28f4015828f0e5a361c13480470372294c21d804d006611bc4a0893f02961a3c3528efd1dfe226c0ce89c1022a024a015c76d0bae37ec050836b19da054c5828dbd08ee3744306834f1ef200aa016cb6d1ec6130457c8e85147a00b426b8b7f0e7e09b4139826b05162b4421d891d0d3e06742b38a5b12821de477e8eff113622743b28486833f054c2468cec82ef135c5b68efd1dfe27042f0889d0dc205dc136865510f61cac13040e196da308c47288af1566133411a863d01c217fc48141699dd23a64446804d0876067a016ce851dd202846de8e991b0e1a240df81e71dfa3bfc20a888d0f3e01344e0843b061a28540b4402b9d0a146c0508bed0986163c00187511daa175c6fd85cb0ba23c4c6de8e9907a6019410c8529097218140b689ff1ae600dc41582ff0716170423e84730efa07247b28f8d005a00ac2d4827c83d722f41e883d510e62204274888e832b2dbc2db8194822324fc08841178f3e22f477884ed0d1e24fc08b86a50c0e185c0ce41e79ba21c220f1cdd1002a1d8c23b8b2283c31d7c0e541dd8c8e22f20e8c0a90051072e50b8b231bf600543b141b996d235cc12c86890bb6361c2478809076106ce020852509a608540e441ad96d20b3c0af88b281d304f436d80e8834f04ec001405996da3d8c09684c107a20f5444088730cda0be4262819d04ee01620bec87b029105a645e816e81c72dbc2d5845505f900c65b7816916e211540188525059e010431b872d06b6038c06f416983ce2dc20a0c5af11e6051c1a281b902fa1eb421f413b96ca25244f9858a81fb03f420e805516c903f64f980fd00aa2d94167807d00fe05a44a4813b1262272209dc52503521afc46781e306b6059c588838c800b00140ce40fd81fa01545b288d9027605041d381c912620a720d2c26b05c9067e48e819e83471a7c0d1419f8d3e067a0d1c6590339067e337819c82ab05542ac419d82aa13c2060c0c10a15037e0d680de82971a3c0a54133808204ca0cbc56b16c9064e1588b708313068c3dc4181889220ba0bfc21f07710466089811881b7036c5b241498c762daa012c025077103262e580c882170bec0a440fb821603e407d8a5882f72b240d241759b7a07820b0cd7302e905562518210826b118c37f40f79b0e35cc07b848f0a9e33b44ee813482a7199c41e82810b76095c07e8dbc82a3002450541458b7633b408783aa826f1cb44034133872e237c4684121854e11f4124409b96da163c2248b7516d206b404d40b590f629b2031c3c10776018a01dcb6d01fa163c22483b9059e14740c0816d0076223a04dc3b916d20b3c04d40438a36010a054c0b50151028605081ae823726ac0e3407780fa01dc0f5862a81672cf410c40438b1e010c05982510ea22c3a072c45516da146c1ca40e38a82141206fc35d119e06140c440cd8a36033206dc1211129018e26282cf040a018a064c5230441007e00c801f0042018a059c2c308f611f418f8b0d038902b607280e301be036c02087c4810b0d7c1c84015810a00545b8408596ca000c24a406f8b1a16240434015808602cc2ed808516e601bc01485d716d206c40098015039e29042eb8b5314b22dbc364408d8bb62da4020820f1b3636640cb8aed0a56230c460807f04de023420480ac810b2dcc2eb85db16d206c41af846d16de02145b985db16d20b040d8835f019201042de811b044e1fe41dd86b9054503265b985d70bb62da416081b11b36366440087fb010a010c037813306be13bc20f81f70a4a02ac107819715da2bdc17785810746093403185af068a06cc19880cb06c2107446180c913420ea2099c5df13de27f4549413189b22cd2042cb5b129225645b985af0bb62dcc1688b6901561c842c68d9b1b32065c2ed8b69041e021c5768af705de0ccc04282468237113c42e410b93f604aa07ac1cf14b103be05a802881671e5c2ed8b68810f108421340798c3a1d9c52c4015802a259a033c9fb139100a60d7802916e2175c05982c300ce2dbc22a8405114a08ec10e83c90bca169c03c81c307ba2d34119815b06c603ba033cb7100520bcc5648067010e1e14452818515d503be18e80f4810f2dc415c802880cf) (q (ReplayFast.packedGroup 6 0xf841628b6d016606bc030836b1ae6361c676848f0bb611dc6de86811ba206e40e7876300b600a455c400b9ef60a8c4eb89db014236f46c3800b059635cc12c8689106a176c1b58ced091e05d41a78b6d035e290445080e103a200d2070ce99147a3c4c2ed8b6d035e02846de804b03a20fb46fd80490f0601ae3ba809a80b702841628f63019e3c4c6de8d8700160b2c5b680b3035e01846b982590d1220d42ed83e106d633b42478175069e3b544468e851d3228f43cf8291123a16b42c184ef00d6113408284c108de016c063829d128223c43368127004625a404a8171159e0f4427440cf91fe0dca030c37307c20dac03040b386e60f840d78b6906d601865388a4107a623c4020812f00c21b12056c5d7005e27ea044cb6d00d616b422a826f03a617442e585d7002201145b5803f011222442fe8ac90f0a1b5c0c287ed052a12043f183f3117622b4528893d0fde2a4a052ce990bae00442f98e85014200d43cf80451b0e0dac6768d73091e176c6fd8dbd0cce095c41a8b05147a08045f685d10b96001401f85c51ec62db42d68f13133a1dd4294845100e2026c23f8acf12823dec48e8459098219b4039802281373a643cf8f6316da114403882911282247452d86a5033a159c05284cf0f1e21cc567809a80d314fc0d48110808b175c5f685d10b9600140088749007f2dac2f989f306d633b45b28b6d114229043b688ef07a60a8c4ed89d700d22dac6808e850b8a27cc0508dbd0cce095c7b18b6d0b5a11dc6fd8e99059e24c42928041113e00fc6c385bb0cc61dec05a887b0cbe080441a8f7b1daa37440f38513012e1a9c39a8b43160a1e7c446877d01d206144758299147a0a442ee807f0f4e011410988a7142a35d4063831902b101a65b480490a7e060c034806b0a2e19943bd887b0cbe0a4c314822b023607cc0b982030a7101a629f806881371164039ced512d101c60638ed5109901a60c185ad0ef602d439a822b03360a1c0fd81ed007a1cba024c8ef16d627cc3bd887b0cbe1e14353873902361c9c0bc8aeb0fca2a2c5668911120e0fc41c18590802302846de85d716d60dac676866704ae2d9400285ad08ee37ec2e585d117da3c4c76a80690bae00140088049014211dc01a8dfb1b7a0dac676866704ae20d4582820100b6294c6e8874904d101a668088bf14823a1447883d3054601a44988525113e1ae401f85bb10f62dfc1008835160a01c432f89fb02f6098425388a280e33dec0f3804a80d33b5477480a11b7a0dac676866704ae2d947b18dfb1e2635cc01a8dd103de0804446805b0876294c48e86351a2e34544858afb02861c8c50a85cf0259012e74c879f1ec62db40b481dd0095016e7898ed5111a3a6402689411ec63ba421d891d16da11bc778804b1ef61304336836f0045012e4468e99009a25047b18ee9087624745b68169030e05bc7c68f8f0226074c26884bb0a5204b2024ce8513b20a8a01ac36b19da35cc17f8dfb014236f40f340239ec619dc2b3815480230dac5b282cf000a2a1404a80af0b5a172c2e88bed133a00447b18f13014236f42eb836b19da199c12b8dfb17da17442e5800516ca008c2dd82011dd23b5441a8b0503ce223421d891d081e01244e289fa80230d5401a86e30a4a01041ad801113fe071427783f9054e03cc5098107007e0d0a01acb6506aa0254057833d006a02c41e980f080232d941678011036a02c408f83ca809322047748f131d0a04b2011c0950b5a060c1d6802305ee012c034826b03920cdc25b8303019e108c573402b99da1232002ced50bae2dac00285f31d0a3a646fd80a100aa33b40a98b05147a36f423b8dd10c1a0d3c09d8f7916de172c2e88bed1e26012401585d7000a17cc7428e991bf6028402a8ced02a62c1451e8dbd08ee3744306834f02762dbc4a485c51ef22fb402080e1007606a407e84c10222172c2e880a10a6e268427c85250352016c167858f02da02b403a405b9ec601041678f1305460f4c35c85c100b60b3c2e585d10aba16245be807105f20694265813880b7007c44786bf10e6016c568847f034a24744a3869f0b3e0674390873f0ace01cc4b940499ae60bfc0f3879f111a0a4402480a11b7a11dc6e8860d0bae001402a8ced02a637ec582834f05fe079c44685f31d0a3a6451e879f05222fb4789809b07aa14dc28a88bd018e2504347811d03020d940de850a8137175c5b585cb0ba2026c0508dbd08ee374430685d716d6001402a8ced02a637ec582834f05fe079c44685f31d0a3a6451e879f052204ec7bc8b6f0b96174478983d1117a031c4a0868f022a045c0c083650165026e4d085af16fe1cfa024c66304d2294c02480c712821a3c08e858f0ea2130c1f687830a52026a08ecf7916de045e5b68f630982068a08ac5af16fe1cfa088c52513e6252406040e1814236f423b8dd10c1a175c5b5800500aa33b40a98dfb160a0d3c74c85f31d0a199c34481e70f3e28f4446829116de198c09d8f790ba23c4c2d78b7f015e03842eb8b6b0f0a04ec5b78bed09860f7409b87f1005903865b68f630982247434f819d0ace296c4a081eb018d026e567864f12d20442016c65f10f60d62015c5d716d600142f98e851d3237ec050805519da36f409d85c51ef22dbc2e585d117da2da46ba8093035a079c3cf802d1d3217cc742879f16d2) (ReplayFast.packedGroup 6 0x1004451402b922e248409540178b5e0ff4390835f000609ac26280cb017a145403740119232248c095400b800600ec742867516e2028416a8ed50b5e37440078f63004a36f47898e9903a22dfc6fd800b17da00ac00880050d9a095c4ab858905022c143a7803516e2002c0028025000607440158bed0ba22dfc16a85af01261a2402e80710e9214fc38e80170e7e35cc05a81fb03da0a1c262826d008204f403640358ebe079c38780cd009a24744a0804b1ef601c401a8b710c061a0201ac03504da034201aced51dd23c4c54d80590d01002e012800303a237ec5b880a11b7a002c0388b6f01c610141ef88dd19da199c02981e7006a06243444053800600ec7428675004a07446fd800b16e201c407188dd19da054c582874f16de3dec76a800f1e26012a005c025000607446fd803b1d0a19d45b880a1001e3d8c6de8f1316d235d4292825904ae0a04582874f00ba079c0298b711daa009478984c102d23de422a83d70015017617f8ced10f601cc4ee85550316139a01dc9d9171100de2798593045900ce001833911a9003e5b88b2d006600dc01d800e803f0d7c28d84490142163c01287510fee007c1c9833113be10743438597139e01d409089fd13de0834549403b96e200240408198801f2dc45968dfb014236f40198d010e1a095c01b810719da00ec3ea8835160a35cc43d838910c2214c39c8785004a202c2c78ee91e2603fc0308201148222fc06184431ef623c452c8e851daa25640f38179016612a4118893b0b8603340078acd0a0100ee019887b014200dc5b88b2d071211242c78003013a1e9c01d8003014200dc06d8785119a29345b8809d01ce172c2e888bf04be0d7c09b80f3013209c40d9403b81fe290432f8443055223c41ee8192806f2dc4224858f006e0f741a9403781422da4001809d035a17c2019c0a100062dc42c780e70ba2172c01984b90076256445f876d006d00ee5b884490b1e0d4a01bc15b043100ce5b8887b00662cb40018785119a0524057802502d6059423c803b12b20f741a288c7117e0d6c01b83d301d900ee5b884490b1e0d4a019c003015e00cc4ec8b8880672dc45b4851d014205b400182cf0892163c0b185bd03b206b4245872d036a0d6c1a2832f0b2e0174045402581422db41dc802516d202745b88449006500965b880251d322db45968b6b021e1e1408881451bf6112408280a10b1e0ee46de8f13020e22fc6768e8502fe374400281e7003e1b341f780e50f3e14a40ad801d00ca1df4680803a804b2db4596810f004a0664040cb6b01861a02012cb6d0222174428d80a107720b5422481050b1e02bc01284290e362dd40b28893061e05fc18484b901020a9c19080d906aa072402b80d50146230c5be839307c6102c4ec87f7131104460738b6c821f2db45968b6b001211242c789fb025623c40388b6f0d9a02ca083cb71086a039a082c3b905860b3c5b482d3071103fe0308b6e80570964333802b1ae903f60948755029903e60b08b68817f35d412c8b691b0e16ec1f4844b19d9005e1c280bf0b31004e00b8013059e1494020872d119e2ce43f8813e81e7146c25040e9815e069a070c0e112922c02070c0e101d2002450240e981c211844548b6881c30c7c07089490089038623080a70b5e0bf206ecb69059e059c0f881d681b701fc3c540d79dd22a6c3bc40cf89520902041c5af09ad01ee03d808303ad022e0458b60819b10ec4978240815b277c4ee85a480e70bfc0878cec80e32dc40d38061015e01c4056800500e61b22056c07100c21d24364407180e20ed2044c00504120472032c0a116da163c22482d506a6257c03283dd0ba2001407280db118e181413d8503043101ce02884d9019d00ee0508dbd0cce095c2da81b7106a11dc3af8b67069e3a6451e882105223d9448e807314a6174c31a803b1ae501ce74c8acf08b2031c4a0866d033a159c039867680e32dcc52088f116e203e407f84e716c62d944ab83d3039e018405680cd011201c402884d9019d01c64ab806101f203fc2738b6516e2073c5b183d3148223c405680cd01123d8c7428e99014236f4676866704ae0a046fd8b05147a16d41a784771ba23c4c34487850756079c016879f0f4e09a4529845100e20a444a0830d023a115400540cf862e023a044cb71000a011404480a50f0a0eac3d3802c819b2dc416a84490a36039c2e88005043216b44488185094e060c4458ac915d502b65b285d700521b944c886b316da118418f80cc80c32904472806112ae03fc5b988ef09ce2d941e988f1015a016c061c7850ef6053c31440ad96e227ec0508b6d0892163c073851b06a6001403280b3072a041401e8ac90cbe1322030cb7316e2290447280a10186000c16a8ee90d0223b41da871f1d0a36f4680870d04ae16d447788f113f63c4c74c80ad0b5e37ec76a8281160a0d3c51e80cf03ce1e7c446804d05222504347806108aa02cc36687f70b122db402c86e902ed033e680822d1ae62b241d5887b0cbe1d9c3e040c38d02290447683b50e3e23c45b889fb0276252428b8b73054602b44ed89d710f6179c39c8853031a05e4059800513022db421887d70bd62c8455f837081672dc422a853f01ba011406b81bd018501865b880051302047202dc1d1034d002e1f081af058a0dcc76a80b300c2033c742800b0142))) (q (ReplayFast.packedGroup 6 0x3b54002400b80662da45b7887b0006009401480331ae62dc42eb80171d0a19d400d802506be003456b8ed50382010c00584a90e9e003a014c029168e2b0407a400b814236f46c382cb106a2dc46e8800a8067292c5b8402f9bf6292c5b8402b80fe02b44e74005802e2dc46ba801b1d0a12a459b86750e9e003c00280e6804f010405082cf16e2027439b401b800627dc5b880a10036009c01585d7006600dc680802e806f009c015801b00662dc41798003014236f40dc849519d900be6b9822d1b7a374423b802f0ebe082a019cb710bae11ac020800313ee25240198037020203c44ef89ce806f2dc42eb846b05de0b7c01981b100820b5401b8455035607941e18b55083a1b1201bc03316e2175c00189f7005e09540208b6f0cc60d7c4dc849b03be118401b89df0d721b141cf8132806f000c4fb8949139d00ce24a8002805700ac02a80028057009c00d8ced16d637ec0508dbd005600cc5b88525000627dc30f81a9006e2dc4001845500d100de5b78005168e231430c8a830a1207f40fc81ff16ae136403b805f0ade0972019c5bb03cd00ae0508dbd1bf633b43ea81e6804f04ec001401b8006009c5b880a11b7a079c01980a11b7a000c01381e713ee2dc401b802b000621ec0508dbd004e079c32f89f716e22b244628619003633b424a800280372dc400180250b761f5400d81a9026a14944938453000a141c3e3889708c207f446384fb0e4a2c9a01bcb6f08aa252401b85ad0006055c0818109024a1d142dd80bf02fa33b201bcd01045a13cc6b981a90a7e1494060403396d6175c01982b9140a0572019cceb0b7602443ea402b8006055c43d80a11b7a009c0f38b6519d60bfc0a48d74804f37f40ab8dfa803716ec30f87d4802f17cc001401589de1c82007c0cd1e263d8c48e811d001e2502003c10b06be02844ef89d913ba1ae406488e116ca0eec1df8063050a01041678589024602b41de807f05ce001c0e4400f96de2dc400180a1002a09646c38b7100060064007801b1d09003e00b8003014236f474c800f1bf6079c2dd849519d9005e51e8ad10b8e00ac0118dfa802b031c00a80171d3206bc2f98ac9118a0b540028e850b5e02543cf88bd07a20f54440887310fe1314263889105ce0bec0c2856909d228a449981d3004d005e00a80c71b0e000c4a48b71014236f42e3835f117a00cc6fd8017000625241b5401796ca33b405782d5091e374423b810b002e1dd452985db04d206b42928369069211841ee859d0119005e00b85748067000c09d8b710bae02bc00684d904360f742d3401584b2361c0508dbd006600541f4803704b2361c019801507d2008c5b885d716de000c4a48025014236f44ee8dd108ee16bc04a82ed0ebe072c08c80ab04c6123c5b48a0301fa33ac54a80af001a04c201bcced091e20240f14033800602846de8dfb03ce16ec6768494805702846de888110ea16cc2e3828d147a37440f380470ff20fa2011c025035e02bc014400f8bae069c057800d15ae16bc0e0800e803717cc00140198952005e2f98e84802716bc5b588d3015207040e1800e8017028423b8dbd160a2d9c6fd875f0d1213cc12c8d01149635ca001c00b16d62dc42eb80030026118c23089670152211a009cb7100162dac2eb80130382070c04740138026002c5b58b71004a175c02d835f0e9637f40508dbd1ae6096412b8835160a19e46c385c71daa000c16a8a0911a6127c2828d010a2a03e457f84990a862cb47b180151dd202846de8f130eea0b7c2978b0915a2146448e80388027002c5b58b710bae000c0d884250436002c5b88b6b0bae06c458e800304aa02dc1a2835d03ea109401280ef06be0b5c00b85250ee2004a00bc00b16d62dc42eb81b10006095405b834502be0b0c44c4011802200ac3ed400f868a1842005cb710016003c004861f16d1003e005800f002e2dc400180a11b7a006405783390b4e37ec0a281e6803302846de8d870016003c00b8b7106be11dc6e880031a0221ec46680370ebe079c59181cb1bf603ac57f85d7015214940208d75040e037c001804103620d7c42e849b08c20edc468401796e2028423b8dd1000636f43c28b691aea06b430f80331b0e340401b8aff03c1003e00585af16fe004401580350d462dc4005802b0b5e000c007895912ae1c8411781510d022dc4027818515d5003e01d8003002e00f457b801b00322dc4050800b005600445bf8e850cea3b5423b8dd1001e3d8c6de8f1306d60f4c676808511c2134c0a98b691ae6145400481cd04d22d9c3a784a9019a24745b88b690012006c7748f13004611545b7811d0aa20432011cf1316e2000c16a826b007209c40438b69001200f40258b7116d2002400e801b06be3b5423b8f6300063ba40128f1307be0f7415585b9065237ec1128a53044615d402b8081031e008a025c5af0e4211940a3823304522dbc2eb85a5010100e6774853d0a86047458488fc8047226c069401796e20284005802b00222dfc01d835f00063a1433a8ed50b5e11dc6e8800f1ec63ba40128dbd1e2600d4351826f098a09b400b84cf081e25641ef83dd11ba0f4c676878d02a62da43ea80090ebe09a45b3874f0952033c06b891d12820474336802308aa14f427685b91de237ec01c403596e20d7c3c286230f261e445b482350a4a00d45ee80ba806b) (q (ReplayFast.packedGroup 5 0xe005800716de0006002887b0006009432f80010d9203ec11f81c68017069c5b88b6b0bae00241af80a90016115429e845d0b71002e5b78b7116d6175c00982f10006252400280250cbe096c56488c500ce08fc4d28078801300940d7800d000e06bc01281d100162dc40038003000a198c5b78455035e00940e882d512922da40d68009036a0d1c06285d1007d00360e88b6a80170014001894913ee009409589cf1142275c4ed804880132da40208b710a4a115416a8005000625244fb81d5018214ec01f4007800a2dc4001800d16e2001c004800a801b2da429281a9027616bc00580410ef6076c04b81ed03d20972005cb7116d606ec2eb800302760bac4694007800625242e280a11b7a0014680870d04ae006c5b880171d0a00947898e990276197c3cf86750b5e020c14081d1140a37ec43d8b2f1daa2c1450a88bd0e9e033c00c80c712820c9c044876d016500165b88003000a001c4a4813b00a20bcc0578b6b09b2002417b8181012a01140a04007834e00145b8800300a202bc0d680e1038900160d38b710572005c742801b001a008c6fd80a11b7a361c165800b10f6001c0578785001e2dc407183dd006235cc41a8b050d8e080400183ed000a176c7bd84551292009478982c50f062cd404d8775091e03dc04f8cec801f00340058007000a000c4a48b710bae005c0ad8785119a1db443d85e7086a11545bf800f003a00843c68337014a12f40ca400f8b5a08741aa81970162042426f851f068627fc1198862801b002c3c2800716e2001422a887b0a7a00440c284f68017001c5b8800508aa2da4005835f0a7a2b545b48b71002e14f402080a1059e14940d68455000625244fb89cf0056277c05684d300fa01ec06e80b90aba12aa005c01716d2010405082cf16e206b46ba80071ef6000c4a489f71b7a361c165801b1d0a3c4c017800b00aa273c015815b19da26fc41a82010f1a123c0138b0504261b1c035400b96e203a41ad40078006001c3548680800f000c4a489f7139e276c4ef801716e21db42fe800500161e140168003129227dc4e789db0bfa1fac1e2800680172da41678041137e02b401582a700fa06843ca81b10e5a0eac053802d03220f1451185ab002900160018b6f0bfa002c002838910c2214c006800500160e244308853004a2dbc00185fd129227dc4e789d708621e14466807110f62dc400b82d50d4e1be41ac810b0fde1ebc3d287a1003e2a4c312400d801a0f14003400d96de00143c2802c800f000c2fe894913ee273c24e8b21118a269a002cb69000a000c4a489f716e2001c4e7400596d2002c6fd80a11b7a361c1658281160a) (ReplayFast.packedGroup 0 0xb7316e2001c004800b0006115429e800109ee061443d80350021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040400082080000040800084000000000000000490200000a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040400082080000040800084000000000000000490200000a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040400082080000040800084000000000000000490200000a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 77, 84, 87, 90, 154, 159, 175, 182, 207, 213, 219, 234, 242, 250] 0x4040400082080000040800084000000000000000490200000a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j8.mp hpred)

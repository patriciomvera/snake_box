import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1101e9)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcdd94242)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0x105145) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xe75c738c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1101ef)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11d88a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c460881)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12d8aa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xee5d53a8)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc35867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe0dba372)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc658523e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeadce252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c440871)) (.fork (leaf 0x1171a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023c4778b1)) (.fork (leaf 0x15a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x102175) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc2d7e23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x5702e)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfadee25c)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd8daa248)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb9d6c236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc778df)) (.fork (leaf 0x10f195) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf25dd256)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe45c124e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc9d8c240)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61d439863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1298a2)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21b43582d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1161ef)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1c629c51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18628c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124818)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf05d9256)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b44682d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11419b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfedf63ea)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21c434867) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220438861) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x123816)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xecdd2254)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb836e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc4581300)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x142854))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbcd722e2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437831) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668c5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe65c5250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcbd9031e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x101dfc260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0xee19c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744a88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1d439853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be36c6b8d3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc838e)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1131ef)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d439835) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbfd782ee)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x5)) (.fork (leaf 0x1b22644b889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf7de825a)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba35462855)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x620bc1682b)) (.fork (leaf 0x14e29451883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd5da4346)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12b826)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10f18d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x106a0b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x640a813024043084)) (.fork (leaf 0x10d19b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12a824)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b42682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc39837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc357f2fc)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x6604c)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbbd702de)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2644b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12c8a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcad8e240)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x130830)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb0d5a2b2)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe9dcc252)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee1cc33863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba15422815) (leaf 0x12681c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e80c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x4e01c)) (.fork (leaf 0x1b22e44c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12e82c)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd7da8248)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf15db256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xff5f73ec)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21a433829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x15a29416825)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd45a1246)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xeddd4254)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b9370)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f80e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61ac3182b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdbdb024a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e470881)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf55e3258)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c436851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe6dc6250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x102a03) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121892)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1025fd3f8)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1bc33827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe7dc8250)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1121ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbf57723a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x20238460881)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd5da4246)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeedd63aa)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10e18d) (leaf 0x144858))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f8ae)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 17 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeb5cf252)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdf5b724c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc357f23c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x115195) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c828)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128820)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xca58d240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12222408809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1005f93f0)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d638c6586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214427849) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4778ed)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc157b2f4)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf95eb25a)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0x124898)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc8589310)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11620c05803)) (.fork (leaf 0x1422744d895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f725e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433849) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x20220438841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0x123896)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee1cc29833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xed5d3254)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10616d) (leaf 0x13583a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2744680d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b924c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4d82302)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x73066)) (.fork (leaf 0x1762744d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfc5f13e0)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbd5732e4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c436869) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe65c5388)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x121812)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1025fd260)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x114a27)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc05792f0)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x85)) (.fork (leaf 0x1422644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf85e925a)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3746a855)) (.fork (leaf 0x104169) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x16629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd65a5348)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b8a6)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15e2444788b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43a839) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f19b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf625e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043c841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a626c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a8a4)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21dc33837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc3d802fe)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x6704e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x101153) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbc5712e0)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc70881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437851) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe5dc4250)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcb58f240)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x15222414809)) (.fork (leaf 0x13a26c4681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13625449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xea5cd252)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1111a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12689c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e63ac71863)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11e88c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5602c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12e8ac)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61b43584b) (leaf 0x133836))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd85a9248)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x10e195) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf1ddc256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd4da2246)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61dc39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x146685286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f88e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11d80a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c470881)) (.fork (leaf 0x110197) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf5de4258)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c434831) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x103145) (leaf 0x1b235c6a8d3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc638a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x104a07) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcd593242)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda1341680d)) (.fork (leaf 0x17a2844e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x102dfe260)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275a1ffc5bb13a50ff64e7874f07ed0fee4e688970bb2184a1fbc9cf0aae24a433542ab85560a941284091812216ac4ec4195832a27421f9c61713990f9e45788b113d10f7e4cf89d287b321641ec43dd865e0cc412843db864e20cc1ecc85d04b50f5e4e889030d2d0f2626e8708877303fc080825487471fd43fc8252864f2764417820f10650c8e193832304a10e3e32389d285b30ac416c438b865a0cac128438786020c1c12a43839cda39f216bc2d719510e0616b8ca686f70b5c652437385ae328a1b4c2d7194109fe13f8bbe86cf09fc5de436584fe2eea1b1c27f17710d5e13f8bb6851f0a3c5d84353851e2eba1a8c28f17590d3e1478baa869b0a3c5d4429185222e4a1a5c29117210d261488b8e868f0a445c6434585222e2a1a1c00b17050cfe1518b32867b0a8c598433b85462cba19cc2a316590cde0a88b10853b0a745804335853a2bfa14fc29f15e50abe14f8af085272b8c157829315a90c861578ad0863f272c3d1431d939616f218dc9c70b590bc64e5856c85df272c2b542ed938e1582174c9c70abd0b661d3839485af32740008c9e85ab1c3c38887130e2a096c3f487ed13d10a860c889d08537232c46682528533273c3388a590cdd0a565848b0b012716a404989d885232e1c1308b88851f2e945d3813f827e19244e9413f93a204fc4ed4283972a28745cb427f9766099c5da40ed96ea2dcc5a68a19169d002e0058b6316e1002e16a80ed05462cd414b8b2705422c5c14e8b07051e0a0c1488295053209fc0058e7b1cf22a5a005c00b154909fe13f8ab285330a6455e4295852a2b2a148c29115b50a0e1418aea851f0a6c57c40ed85460a5c0a8829d053e2d245a58b3716722ccc5918b2516322c4c5808af301da0a4c1478ad315aa2b3c5618153158103b657180ed15b90b56151829702a22d7c5b08b4d169e0b4c5a28b33164a2c445848a0b16150b4e5a78b4d166e285459c42af855e2afc12e8ac0855f0a3c56142a396520994595429782a20a8458a415185460abc14b8293051e2b945738adf15a62b545678ac302a22b02157c29f15e90a8e14e8b0285430a8414f829b15ed0a8614e8b04853f2bb40018aee853b2bec12f8afc85370a0c14b8ae885070a441418ad885230a541488ac8852b0a6414a8aba85330a6414d8e791cee2a5214dc00b15450a6613f8ab0852f0a0c1498ad685070a441418ac685230a541488ab8852b0a5414b8e771cea2a4a14bc00b15410a5613f8aae85270a0c1478ac485070a441418ab685230a441498e751ce62a42149c00b153d0a4613f8aac851f0a0c55a828f052239c47378a8c8523002c54d428f84fe2aa2141c283051e39cc7388a8e851f002c54e4283955609fe4e48aa68017271454c40098012295c005427d80122954005427b8012294c00542798012294400542698012292c0054007801228dc0054005800a27e40034267800a27dc0034265800a27d40034003800a27cc0034001800227c40014261800227bc001425f800227b4001425d800227ac001425b9396271c4f24255939227144f14253938e272c4f04251938a27244ef424d80162704004424b801626e400442499366002a11ec9b10015089e4d5800a844b255c005422392a6002a110c9510015087e4a7800a843b252c005421b9176002a10cc8b70015085e45a800a842b1ed400342138f66001a108c7b1000d083e3d78006841b1eb4003420b8f56001a104c7830005081e3c08002840b1df400142038ef6002a100c779001507fe331800683fb198400341fb8cbe001a0fcc65d000d07de32d800683cf196400341e38cae001a0f0c655000d077e314800283bb189400141db8b9a001a0ecc5cb000d075e2e4800683a7171c00341cf8b8a001a0e6c5c3000d07162e080068387165c00141c18b2a000a0dfc58f000506ee2c680028373162400341b78b0e001a0d6c585000d06a62c18006833b160400341758afe001a0b9c57d000d05c62bd800682d315e400341678a82000a0aac53d0005054e29c800282a314dc001414f800e14d4002414d800e14cc002414b800e14c40024149800e14bc0024147800e14b40024145800e14ac0024143800614a400041418006149c000413d80061494000413b8006148c00041378006148400041358006147c000413189d60022096c47d001104761ed800882370a7c0024119853a0012089c2990009044614b8004821f0a5400240f185220012077c28f000903ae133800081a7099400040cf84be0022066c155000903260a98004818f054400240b1829e0012057c14d000902b60a580048157052400240a9828e0012053c145000902960a180048147047400040a18236000204fc119000102760588004813702bc0024099815a001204bc0ab000901ee054800480ef029c002407581460012039c0a1000901c604f800480db01dc000406b80ea0002034c0730001019e038800080cb01b4002406380d60012030c0670009017e032800480bb018c002402f80c20012016c05f000900ae02e8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x143dc427d84fa140a06dc0db1399184e30989cc8c2b18544e645cf84ca173a313c83513b1189641889d8863b0ffc18e426b800209aa311c83313b118863ef89d48c371f744ea411f84c2047a1adc35b13b10d761ae89d886c30d844ec435f86be276230cc25f00f1035606a89cc81bf037c4e640d781ae273206cc0d91399037606e89cc85bb0b744ea448184ba00c20cbc19713a10b6e16d89d4881310244ed44118822276a207c40f13b5103620689da82af099c0ab427984f212020c9c19313a1060e0c189ce8c2f05f44e7406f800601ba0bcc179139d06060c089ce8c2309843154263800e098a17ac2f513ad0b9617289d485c70b8c4ea42df85be2752306c66f139d180e33889ce8bf71f544ea45f98cd6273a2f6c7d713a9179613e89ac8b9b1f6c4ea42fd85fa275a179c2f313ad172e4ba89dc801300244da45c992de27722aec97713b9142e4b989dc896725c44ee441b8966277220ac25f0b310d26004850a8677105420d89e68087273c494866e8083010c02089d50aba273a14fc34906762df45ba8b730b920cec5be80ed16fe2d8c5b38b53053e2cdc2ed8b388b93041c4e6433b96c60cea26dcd6309b635920bdc17b139d0ae615c82c104a1171e06180c104a117161da888d072d170e5fa86a517ed17064e680b9020a03622dec91514fa24322bdc57b15c10cee19d8b6a8ac3158472045bb8ac238fa14ac295161914f629e8b1c8b5f0a9c4eb45ad93b21e64452882e8b571f644ea45a99c36387423989da8b2f27641d783b513aa16563cc88368b2734441848d128b23311438b8c468b1f358c42f8d648b1b311438e8c468b171f7c3ee89330ab6273c02089cc8b13275416e811105bd161e19183ab0735161635881bd04b6001412a45839906096464045818e06274a2bfc39314260e72170c2e113a911ae4e680d714220352050c46b13ad027e050809f054106660cc89d08afb09643b389d108e2016415045638272274c3b389d08a87275c15383cd0a5111e642d885713d1102e4e680df13fa036a1a1c46902ba111219ec7c3066f153c3eb42f9934e158a12cc2590eda2742169c47913b90a8e09484ec852f27540ce81b70fa90a461b5885f13b10a3e17c89d68507102c4ed427f84ba150a094c1290c7e273a0a8c8010ffa094a071c921118a243a062cd110632344a005c2830afa09fc147829d17460a4419e83370016054414b82a317062e1416980e316722cdc5ba8b7316122c2c06285eb1399038e5888b2506862cdc5b980e316310d0e5998b2116622d1c5ad8b6316d90cde19b8b41068603b45ab433d868603b419e8b5b16de002c5c2457d97822f2a141cbdf17ba15f45e68283179d15f614e8b9f06a60d9c1a5cbc117910a761a5857d06762dbc14e833d16b915f65c0833b16c62daa19dc29d16b22d5c169829f85262cf214ec293066e2d0a149c33b0afa15fc14e829f0af60a4a2bfc295161d15f629e8b1e8af72b7402d8ade8af3323c0038c908aeb332c0028ccc8adb275c66c82bf19b50f466ce83d11b3d15ae2b58e13126a38422b5c9d50ad6384449b8e128ad7273c70884571c25158671e84c91c75157e72e827d1cbd0cfe73280091ccd0cf619b8b47067e14f414b8b22866f0cf42af8295066d157e29e8b20852b2c2414a89cd011e2c2a2a0c9d7197e32f414689da8a7f27440d1804d032908de6228237188d14f658c83ff163514ee5b98b750c3e187412d453993aa1f0444b854d0fad14de4ee89830d8625d229ac5510ce514ce450889d13d114c6264895d097514be4908912883337c420c8df28a5b23ac53d88ec8a5720b44ec44b7896e2772294c9d7070e095402782fa8a4f230446182528a4b19b44e74523875e2752290c05505e513264c284c913b9147e3a98243139d147630c89cc844f036c070874f007e273a10dc3b904aa00ec07042038436080c11389e88a370fc41f782508a33275c17c8a0305f9145e3f387f104b514564ec8799111a1ffc4c0850c8a2727644198a7b106914464ed80a9019a1032287c38705bd143641789d88a131d3c3a989cd0776141e04680d68a0b21ac436825a8a03276412d859b09ff0f6441a44fd92421ef448744ed83de281c0f944eb8d2a2742274c4111442102a02dc05b13ad139e2cf8612832327444eb848f08d21174179819101e2029c12a4427902e109a271c6d30da213863dd825289bf1c7c38c89e889bb1d3c39a44db90ce218c12d44d78f7a232c48744d58f7a1f5a17bc2f713ad13465fd8c10899f1e4c12d44bf906e2762255c85514ca214a252c9d1033628840ca449d8c6618aa24cce2504f2389a22fc63304a510c612d8793106d00a61cb8a450725009622f80610052009421844979a6a352a134cdab04d236b223ece4708f9124638689d2891f275c23482f688ff2024409839288831104728447d8882393a23dc7bf0fad11e625d8a2f096111de4e7874f08eb273c33681e70cd5119e0eb825a88c3131c25b445f879a275a22ec9d108d20652223c69f0d4627a2220ce4b04f6393221eca49073510ee36f86dd04a510ce40884328873076c12d44378db61b6412941c38386094a21ac1dd0cd510ce40782528337066c4e8443185f6276a214c7991302239a1edc3db13b1109e40a825285f7275c17d8a3b05ed0bee17d89d6884b1b544ee4413879a) (ReplayFast.packedGroup 6 0x15262a4827e8f73274c32287110c911ede0ff81e30c911ed64ea89210f671e640d6c5ed035a1882218c9d907b60f642d284308f630f6412d87930c4d1ebe263841a8f5b27643cc89910a191eae4ea8557126617b23d4c9d9132216b23d3c0bb017a094213ac79d04ea27623d2c9d5089e00fc16e47a381761e5605e87308f1709fc1294223843e088c48847898396071c16147878a9a09fa3c2c15f04a11e0e2a7827e8f0300cc28343ed919e27741f689da8eff04943bec139023d1dee0928159023d1de64ec85a113221dde4ec87990e0d0846476821111cd1dd63c786288ee7024c4e6403d939e068c01e817c8ee3248c48b4507939a08fc283476d806602f40ad84808ed7277426381cb096d1d364ec84c7010a0d62398c3eb07d20942396c179144a05ea394c19f03460952274c4e913b51c7e4ee8981117e12ca38ec03502ca12021e0c3c1114a2762161c2c3058a094238cca5b139a0104385888d01ae02344ec470d918e232412941c9839204940f6470b8e16224c1de89d88e1722644ea47099126223444889d5139a113c01f82de8e0f2764446850c8e0b1d1c39d47038bbe1cca380c7e70d2f0c244ea4671939a037c50480d88cdf37346f043739b7e364c1b9466d9ad235f2335cd3f1ab1199669f8d528cc7345c6964335866a3402330cced1a0115e66768d068adb15e42b6465f9896317a32ecc4b18c90d5e1ab8c348cb7307c61a4659983e30ea1a6c34d182100c60188bec8caf2f4c5f6465580622f9a2c1cbd317cd0f461e88df50ce2377a1e8c3d10ce2378a1e8c3d10b0619bc6e043d187a2373a2c1c57506e619b46ca45758a8219ac6bf45418a8219946b5454186d2198c6aa436986d219846a04369869e197c697434f869e160c68c434f866a15d468143358a820cd41a78369196515062a08cee866b195419a865d18ed1956329865b18c1194e2cd86591899166e1ab8657186d0d5e1ab865518410d5e1a6865318250d361a2859b17f90d16018835717d100c61a6834517a9003e007800d04ba015415580308b0b1aac0da8584893b098446486dd093915de45985768b6722cc2d945bf928e25122b8c9a10f4915ae4d489408ac326a4396455f935216fa272c9a90ae10a06272828085270a4c34b42af85262d9c157856b16f50d36149834d0abe2da224cc4990ac11a1624c86848cf719ec34246ff9bde380237ecded1c011bde6f78dfe8deb37b46ff46f39b8e376a370cdc71bb11b6e6c483808db335846bb46cf9abe35da366cd611ae91b2e6af8d748d6f34d46a646b59a1a348a359cd0f1a491abe1b28cf885af31ac16b46ad98da0b5a354cc4118ad1a9e6218c588d373064615400b8016302234cc00b180d1a5e5b3834c85271a5c1498b3e8d2f2cec5aa433f9caa0cfa1b3ce53067d0d4e72a8e588697394c72c429d853a2fc2190c29d17dd002e14e800b17e50a7e1908bd6853b1a5c1a5836706a60a7c14e8ba08d2f0c845ed469586422f6219fce57067d110672484408ac338e42b046859c6e15822ddce350b7519fe71985ba8933383c24c467b9c1a12622bdce0b0af519de704857a8a7b381c29e46739c0a14f2338cdcb07a319bc6de43819b360e021bdcd9906f509a66cb826907a23692134c2691b6519be336866f1b220f446d0466f84d236ba336cd7b0cd7359c332cd510cc734f4330cd2b0cbf34542c1ccff0aeb1504675436599760d921b1ccb906c50d4665a83508adb32c41a7454186d215b42ba8caf0a8233022bac575199d15b62b68cdc85af31fc16b434798fa0d1a19ccc79067115e663a833486d319741b4857918e6160c64245798af2324a32ecc5d0cb7312432ccc330caf307432acc0f0ca72fe42cdcbe506af0d145e8434d96f20aba1a2c56b0b360d5c1a68b9916ee0d122cdcbc1178515ae5b2855f96762d4214acacf05290e0e5668294867f0e0c19f855f1cc50cfe19f8e6a87070e0c2b5855f1cc115ae19f8e6889331264711856b1c31126624c8e2c8af715ec710856b1c2d15ee24c8e2a8a7b14f470f856b1c2914f624c8e2887030e041e88da8870309a46db437b86f60f446d3437b84d236d21b9c37307a2368a1b9c2691b610d961b283730a8233221b9c57519ad0d962b68ce486c70d8c1b28541198d0d962ba8cd486c715b4671435186a20d8c2a08cc486c715d466943518ada33821a7c34f06a2150466143518aea33421a7c56d19bd0b5e16b834f0b0632321a7c57919350d1e1c083470b06322a1a3c57919310ce61bd83390b06322219cc579192d0cd61b983350b06321a19ac57919290c861908365053e2e741a8432197822f1a157c2af06c60d3c1a38b9a855f2f045e24295867214f414a8335055e0c842bd45598ab201044e6450f919218d4366861087ab363c1d88d8c82db0f544eb416b82d627540b680c70a1d104e3df87c508260e4a2cbc3ab0b2d166612f859b0b3101e612f808100f1194648a847313ad14d64e786a10a69139e130849c897301544eb417f939a1744273417d939e05f450d817e896b277425c8a49096910d621a89ce81670994059464f8d2e2742326c69b13a1192e25c89dc896312c44ee44bb89762772203c40713b5192638589d28c831c1c4e9463f8e12274a31bc70513a518b634c89d08c5719cc4e7435986b22762314c0010f0d09ee13d89a48a07))) (q (q (ReplayFast.packedGroup 6 0x103a3c0c9cd0756273405e8780940b274434e89fd8c8a18b2405c93b127a11e2393c80b0b7210522c6c5630af90cae6228c470b1a1c9c4f442a5865609c415288ac8677040c082833b077127e662a8c2f187127de157887f04b5107e20f89e6851b0a344ed49f593aa0b8451c82de8873078431f8439109d27ce05a80b704a127c66b88dfb13df36146f4837b13db25ec6ea49eb88d20a82497c74b125e17924f2c08d0a29278e51c835c93c3168c12d49df93b6119420744218842276a4e4c5df0bba094a4e3c08d011e1c1a07ac0f3142203d23bec1630ef9270e385888d06b927062ef89a8937f1b544dec99912f11e6e2cf879104a509d613a879b13a926ee4ec836114120d6a4dcc059091d26d64e889b508bb275c4e8805108d20bdc032845c8ee71d242d38612811f023c3b949b3877e000c12a49a98e8e1cd2027c04f01f5231e4ec8791130212fa2f0c5d90bc226a44d947bb918e1eea0cbc9d1032e28040cc49b7824a08fc0f649b580b206423ddc7bb0ee926ce4e6803b077603723d0c7a1080d0c5618a89e68ea71d4c3a780d5007627324d8c25912be1cca4d7c70b111a0d624d6c7bb0c5126ae3b387029353176408089cc934f1d9c3824209825e057c08f407381ee01cc07941c389f60b620b3c1670412070a0dec621035a06f230bc9d50f32248431087b5037b084c12d41b597ea2fdc0da81bd04a905ee0bd80ad0c2d02be0f680af03e12696081810513cd268e091812f023d26864e7863d124617e2146c28d13ad266e2638358932f2744099819f032d1cf605c89cd0bb61cf246cc9d911b218924c9c5d90e691f761c18deb0dfe256c3ee498587061f7236dc3d50db50dce42383d506e519ce1c1867284d30f5413446958b521a522b6c82d0ad90d4641683508ca716a414a865318c90d8e41683628d5f20b435743218b520c8214fc5a9053d00c614a85a900610a762d4829c86d30a5441685a906d2354a19ac2950b5220b419a43578b520a541ab459b8b520a542cd434f852a16a4416834f1a59195614a85a90ca925fe14a85a90ca6317a1a6c5a9052a0d321a2c5a9052a0d12076c5a9052a03b234dc00b0d3519ee1c1867a89330e0c24c468587061a122bdc3830af519de1c186768de7211c37946e1908e1b821bdc3d506f50e061ea8d8b070125f64238dc292f7211c6e249778ba217541294975939a040401c80de92d717442ea829a9233246448f89e88a6b273c29a85510d4225aa4b9c0dd13f6036a311c62514ee188a4b8c46502720a824b7c11304a925b64e7862b12d729ac292419b8326289c0cd4969939a0ebc01a80d692cf311411a8c4692c71b5439d46518ca2276a156c2ad056609424b0c9dd0daa26642e4495f8daa274a4aec5b7109d256e6fe8ddd1bc925663ab85f891f337c41df8df291eb37c46f988f511f20f9a4abc2950b520d14268834d0b862f8a4aac23f01ad254e181830513cd1e761c3828905f9024e3ce8355012614324a8c08d011e14324a7c9cd01b2281c06e494d939a00fc1dd8506929733f44eb8d1f1a42251e2c98d05128b339c67849439a3634742c98ce70cc124de220867f08fa24e2459c42313b51a663a7808d1399002e2d4869911662f844248937001522ce190800a909322645e648479b720fb46dd45a9972a04a45cb43838b52275a14ac847052a15641c14847939e211c14a88b3139a156c1c1484793aa0e0c0228294905b20b442489d487ab363c6c6894107aa211c4ea4941877a273249cce5b067d24de14f829c8f631ec44ec492d80e601c406d420d93aa153c19e820d0b5524ae2318444924f145c17d491d8b862f3a47ec463080d012e025802509010efe47e88fb04b50ede1db83bf13cd244e5ba810716e524161d5839e920306fc0a9825290d32754446886891ff015401948f1917e25e225dc999133e12ea476c21304162152474c9cf04a618c4401403380661202471c7f105f523864ee89990a15237652f861491b3298425f4049804a012424048d788ca1112467c5ab041a17b2456c28b04d522a6109820b109d0ef645488ad077a2752454c8a913b1231601b8480917b274434e86450c9920de41b862091770c3c12a48b98d3a096a45bcbf5035e2fda157cc450e42311a149c5c317c6160a076c29301da0aba45ac0410aae035a459c38300820a52455cd1b113f33c468246b997ea1ae45fb489b9be223f46f9405f81b6017c06b489997ea069c5fb483d907a274a141c9db050628ec20748959ba23792449cc1b1845222e4e889d30c8a18b40fd8490910f27444e986450c9207ec316487f988a1c9462345059ac614146b2487383b6075c31141e18c7e07842c048719252243a436c4bf03b21432435c8bf0f3224840fc48698f3a06b242fc2bd056e0942429cbf50d562fda424ccab0f3632b2423cd8d0782363a41ec5b710a2076c31f48338f3223c2387c70f106520de52e861a812302442d380d6906b184412948338e2a27a2418cd5b1ae120be0dc81750c9920b665582751959205e02b876c900717e40d486028fdb29a429247e99bd237ea3efc3cd0afd0a4614882548fbb19ec33b84410cfe0d2c23e83668fb71c4c12d47d9873229041ca47d7984630e23eac9d50aaa24a43e9c5ab14ee17323e8c5a108291f362ce841483f3239c0fc88ee8f8b15542d581b90a49) (ReplayFast.packedGroup 6 0x47a585ce4308ba3912584cd271612349c3fd8d28961327641948d2893f330fc4fc49b99372275a38bc0bf079a00a214bc71713a506de4ea8297036e29f430d4235846a08c412a4b079816303436bc6d713a51c0668887011a252c161e089d486c337946b6836096070ebc5794b0193da37a23c2c1610f092bfe448883895fb198457dc65f0ad901162ac8045139d2be657485c3139e06d4085893895ef0e6c521839895eb0f3405c839695e70f3405c839a95e32ba45b1891306892a164278a8510992bbe199839295db275c23482a905e5286640988090fee28641cd4aeb912e0ef41ce4adf95be2ba659b80bf16712b9e2398d0895cb276445185a70a5526b62998620900f201c4d64ae3875602e41cc4ae18f7a1f0c12948ef924223ba363c6c50d8e094a115c3870456254a56fcb6301d92b764ec888d097d1e6e4ec88d90f36144a56dc12911cd2b660b1816507b92b5e1e283a5072d2b560b0815f07b919c64e681010ce12b4e2eb878695a31d2439a49358672313c63143619472374204bc359012e0d8219cc97b06710d964bd83648adb25ec2b6434792f60d1a356c97b0d590b5e4bd82d6866b25ec19a434f92f60d3a22bc93508ae2752567c3bb13b12b360618053090119c64e680390ce1143e323850e89c71f0427149bd901226f2565c9dd10121722449c8c3131d208e62989f90b22224a40ec1d9104620740de488b884222cc12a488793a6222c53288868d772fd435d8bf6959337246e849b3916626ca2f8c5f10bde25b2563c4c504f91146228893513a92b1635e89a6958721740e2885094bb344468980c511750286326862d00b60284179462b8c5629743014ac1829205343d84abf8e861d444f44ab7956e2762351c69f0d460f9a55ec00504b526ce21089b29577021c0704ab993b623f423184118156104255bc9e107b52ad636a8aa4945b276442c8a2c91fb23f44ed42d185a20b2c07f808701a9194623186509407275c17e8a03051d2ace3a087650e75245e48d893b122d2ac668885171a252abe4eb847100b20bca556c9cd01fe28fa555c9dd1026172222bc4571246273a2aec9dd117e15724bdcc71048631ba14ec97b053a28ac5f5429d853a300a515cbf517ee2f8c5158be0955317543c3402f8e1a20d2015c02f0056060a553c9d50b9a1c643104aa58ece1cca4e1c88d0e16270c0898358850f0a1c1354aa3939e1d1c4d045498f82152240ac16110292a864e683bb007e11aa0d2c9d700b20f3417941a1834a06844f34a9f917e10ec4bc4a9d8b3e105254dc84b14fe213254ccd5b1bd235c453589ec952f2f3c32b89cf17fe300444c8be10b052a561d889d4933f0a9c4cf4a758b1e35b2506c9cf0aa22832534c9cf0d3a18e43014a5583e6283c0638386946302340f64a2d8f2e2362506c17312d9267e1d3839c919f074c467455d8ffe15724becc450462311a1afc9d906be28341b0455d93021572353c6a7187a30ba0e9c61503a6184a2aec9dd096629d42ae46f3817e1cd2370cd111a26164c3f789d48db71b6c379438187021bca1a8c3810dc10ce619c835086430c84601497b853a3012379c97b0de515d64bd8dd684d309a46b48d8286cb0dcc41682950b5215d21b1c363105a0d9467d475b86c633da239c36319e909a6134897c86f7361c1bd4247848e276a22ec99f13a5091e23989d68487090c4e782470eb627320c8c45d032127162938a6892e3050451648ff8fee2952104c1210411205605b88fe8eff058c4b8471d82b21dfa15ac2b50e390cf619e89d48b17162c4ea47bb80a628c2152c3e90549107e40a87ba883337c46f98419083d1df61f2877c8c47188c4ec419b833627423e9c7d313a90c6e047831a84ef09d44e282768caf1a5432b47278d821c9a549c7c90f8e094a548c799124217b2547c9870a152a364cc850a95071b242594a81917225b253dc9dd0a36106a53bc98113b929be1f089da94db1e644ea4a6b9b0a0dea534c2530c8e1afc4c74a6785361722530c9d51252155c2f64a5f917e26042ae4a578fee295a467c8cf04b529663fb89dc8a97273c2a589a0931f18d430845e5931e179252bc29b14ab261c36189bc94a7151413f47278b421c9a2edc3cd073d02fe05f85db139928063cc87aa81f303e450080fa94a3149c4874a4b8db61b82523c7670f92256a522c7bf13a928c605b815b0065289e5138a3113cd24e61a2834d09a222645f040fd9272163c4ec407581f2280c07e407180e201d40f84a3f939a021c2054a3b9ada28e64be8d8104d128de3a78a3292b7209c3994099812e02740f8407780ee02640f848b98d4222e2413c6d30da2094a412c825104e239a49ccd6306de3592085cb7502162dca37fcdc91ba237ac37f867b088224e423e867f12b619da51ac98b0bc9147e28f8a338e6e29cc39a4a319a22288c6894a2d8a4e1e443144a279a26344418989d6862f0c4c18b89e694470c5c4eb466d8cda0dca510c7670e75287e3e387c904a61b4439a44e18f82138250ec891110906064e7818313fe060250cc3a713b128563998a670e751f3631f8a6f0c81174e36085b90f9916762e9859d0d821c9a4b9c97313990afe15f89d69423046412a4a0f83da01ec0f94a0b93a630bc2c88c39189d25664e7855712b128266fd8676805b00b406c4a0780e61ca2087c407021e)) (q (ReplayFast.packedGroup 6 0x18425e3c37b0701150651c85408ce7374c6f28dfd0cee12641a9833f08fa19cc6fc8bc59b9219ba5e1cce7177d2f066ae8d70977f15e45978cfd0cc12ef660d8c2f0ad92eee35e8b5a9697134c26084b4845708ac1148952968f1bac3734b078ba22c1a54fc98113322a7a596cbcf139e2bec2b6887f0b0b16145fa436186c237da4d9cdf1136637ca355cbf50d562fda29ec5750a7922b619788ac8d5b096c1ec85ce876322441d843638d5a0d8a16bc2d706c51abe35686ae96530b5c357435388820d4a1a5c44106951ade59486b696572ca46a44b099652351a190c32116590a7614e8b2c868f31a41a34ae998022caa569c0bf15d1089e121822695832d2c4ec47178bb21c5a523c14f1581272e4eb816d00b20bda4b8c7c7148d1d7609d897088ab090c3ae43ad88aa0eb23d6c6bf161102de05b8b4687cb1eb44ec41b78f822b4a0cec19d036d08261f282088eff1dfc4e842f180b60bc22b4c05b139615a2177c05b05dd0c7e146831e809b00e408081a3009a01ba3d4c3ab0f512b8e1928ae2969326945a489e697732b844884a7d825229f25dbc4c90b590a1619283ab0fb109ae142826a905b090c39a417192ee05c4416443d856610f23e8c5b90fa103060608ac7812a2b1a453c8a7146925fe0ad815904a115b64bf856c96070a9c1d78b031647292457a443d82b62c8a1d8c3b1087a2b225dac7670d7a1cca32ecc4f0cb92ece1928ba28ca7353c6ab43398ca60ce23b9c77313992ec6039838694fb24843cc88e68c37186c53e85fa975f21743134bad89a219624cfc325133d2a5e54b8b2a965f34745974bab84b21cea5d4c3b901f12e9e3b38a14974b177454942e7875e0b9a5d1c3a707352e865ba810d16e52e7e3e487c713892e763a489770e692a7654e82529737099c52e465f8cbe15b25ccc53b06692df62ba8de88cbf2bf432f45a9969a2f3c5be84d1000a16a2309cce913aa275c67e859316710fce1f98612972f0a9c4eb4b959a0a16d25c9c0bf0e652e4626484b4971f1f0c4134b8d8462055a5c5cc67068d222e6f8888b1be522ae35e87490e710eb627883ad11552e263b3882714292e1e3e38883148d2e16293891497072ffc5954b8192222a244864b7f8a4e24525becb4d139a2f3c4e784d106e6214c29d45858b0a2fda2dacd1b165d16662da859896f7160c2684b79838e072c1284b77808200fc2f64b719a86355a5b7c25f15c1286e36a8a1483df07bc50d81f096db13446124afd89a2196a2ddcd111a261b843f589e888fb16ec23e466395fa198a48cc91912292dae6798d0496d3355c5b3cd1b165e350a5b2cd11061e344a4a1c943165d23be3cc88ee96c3211c00289f696bf2fd45fb81b504ca1aaa58ecc2516392d7636b89d316b71d9c50a49ff93da38c44ff4b1d985e282c61c8b1c96b3355c51d4b57930225e25aacc6306712d4e2688c2518712b1e03e861893ff37a46fd8677126d0b9617289d49157090456347e991562cba172c2e513fe0b8a1e8c6f513da1fa41e84b518aa616aa5a5c799130221b21dfcdf1077e37ca15ac053016e0ad25a4c24f01ed2d1e01a800e878709141e18ac6968b2ce43324b438ace15225a0c6d70e652cfe44687bf110920761d7892113221ea42cb85a115c2207259ec799124226444734335866a0d3c3318a638b26339a218c7b114c610c259dc4c10c952ce6330866295072174311498793ba261c5414297988a0a5c6234b378c8e184259ac9cf0aae24a423a4b33939e248c5344b318d8e2b42592c7990a55257642e895c960f1b4c5834b0b939e1a842a8852492af2f844ab89d087e706741f948ab99fa275c4ea8ce90b2622aa584c64711252c1e2dc8a9c92af19544ab4af987b2168c2894ae98bb22c92564c3bd11220e5a3d6c5a70f592ade2ad8a5391461e642f64985824e055a4bdc09b04a9255e268891d06e5250e67e89d719e634144a14939945a2ada439c7910a191aae35586b104b5211e6228235188d20b652982528fbb049408f47af93ba0c943d7432784ca096a023c32710e6096a012c025008d1bfe19a86628cff19fc23e45a9960e2be22a0cb0b0aea2b243ee4373960e2ba449c436596122ba45838364852b2c245748b0712f60dcc41682950b5215046be453d96161bfa1eacb0715d2255a1e8cb0b13090e0e5848b0715d225ec1c185a9108e0f54416829507a214f2331cb090cc5194e5748b070ca51ade58486b6892f2c2424b403195d200c21b4cb0915d22c1c4bd8368866b2ba4583833486af2ba458383568b372ba4583859a8cab2ba432a497f95d22c1c4bf434d95d22c1c1a6434595d20d12076cae901d9134658384d08d372c1c34d400b960e002c60c8c2c88832c2c220447d961611f2597cb091a612cb65838c1696572c1c60a4b29961234ca3d6c8a30f592c9e1ec84aa808f011c24043fb8c260fec05f8392964b0f341c94a17872a285c1ce47db8e221f6a01bc0370186003a591c03715992c862e383928f4b27541d787a4869f2c1c5848ae919fa0d3a49bcb0b0d0a24da1dfc88b04ca0efa58fc00713cd2c766288c1b0cb52c6e30585ec9633248c4874b17930202344ec4b15960e2ba432a84d110920d3232ec65d06712c4e22b890e962327744c18a82961f28f416d4b0d924222fc4874a118136018c5084add8f322b72090c12f0242) (ReplayFast.packedGroup 6 0x24cc3cc84691c6201641e68c6501722bd457185c515b22b5c1d98d39088a06943b6828900962d2c065846907c2111402c89a3077203dc127825713ce04b417d40cb87ba2b342ac80cb0bf603dc4dc82570625012e5e6829f053a002c23481a50512316c48980b9079a016461789d301a60f84456858f1a9e35e44ea89330f32339c6e48b79159a012c2ac80d1108e2a8c2fd8b4f0d52306c4718cfd15be2ca461383bf052630f4611882318722e2c627847316aa342467886b31296341424b8b090d96356c5258d710dea29ac4f68de91bf624dc2bd8df71bca374451c8d6d1aae350c062865b16c60f52115c7470c7a180a075c0eb04552efe2d28bf096cb0a3428c47c58f8a2752062c5b5177e2d94062884715f531ae3f9898910b62b72634c89b15f223e2633cdf3077e23544014c5d8d42183262cc28d0349003e007851a8f671ecc4ea4a0193aa228c50089d49897268c621c28904a91db6197876d02ee2de462148c98e9e3102214c9330c6623242144c498b8e01ca546c9dd0daa2a32620c9770e692da60d582549677014417b4a8f8b8e0e6a52fc9d50aae228c3fb8981126616a42fd87c1124d20de4ee86c9151d1fbe51c8b691ad91f0631c88e503fa19d219bc9d50f820cda393c8a318911a2652f89dc88b702c40f540d381a6274a22ccbab01e5034e06989dd0fee266406989dd0daa260428543898f4e0ebc1cf43418bba1c9a0b2c165189502ae05580c9032d0b2641b89d4846704fc34482a0845f1d1c39d40eb846608bc12a40d3857613ec1e680eb13b6034c56c83e112560b244dc428187c2273415a8ad907120dd41ee81c713461df409487ee84ef0f8459d40eb84ea275449982770aae228c2f687bf01a62754499827504ee228c2ab834100b20f342fd8333175e123c28b86390e9e13ec075817f0cea0cf429381fd11d509de27d89cd01a62754499805904ea11a4075888d04ee2734075837f01a509de62c89db02230f844e689d515b20e241ba87bf0bda1564566894f07ba0ee40e389a281d7034c1a080eb04ee0a0422d805904ea0f34620848f15ea0ecc1e68ad913aa24cc2348445025a04444ed8c3708b131061f089da986f071c38e4ba9852621245c1431380b2288c1898b4881a713ec06948698ec61cea3f7c9cd0772253c2ac803b0bf20954043822681d303a411347ab8fde27a2069c0d307c2276a069c2bb01a621a43a7827513aa228c2ab87ab175209d443489d511461eac3df8c64975305fc5d440d3879a11a40d289b901a60b1c1648bf902c611125d4c469034a034c607486990d2273231bc6370c8229cc4e94079839601e254dc08701bd21a66328c3705a6016423482bb079a2ff44918c590e160ecc1d283af18c202e413a83df10d22a6c43c89cb0c42288c6204a9b8fe6275405c8a9b07fe03cc12c8c5d13a521a63f980b9110621ec434885515360f641ff82671751319615d87de90372a4c44243cb87960e5a21cc84f10b210e41ec86d31035044619783dd0f4e015c240876d0ab2044240dcc5f0a5a206c631c33d0a4d04464ea83970b8a0ecc2fd845914460bda077c0ef02220a3a630c28d05e5317e0f181ff0c6d317639984e31109206e40d83d90c722392225c44f06850f0e22583c28527195c5c1829315d13166077811105fd315e077811105e93136069825096430f345904c4b82c60942624c9d50aae24a457085ec98871df41ee4c4193b6134c26c8b48987709640f04c378fee274c4c088bf137d30d63a48c338bb21cd25a3cc4f068d2c6e4c88635168e224a321c8a3163507760ee88e6805f190c317802e985b051c31d8bf08ee727342ea8772982f2b7c60b4c2b807e0ebc06c4c218132095260fc32b12692b964e68b4f15e129fe53f8ae4983b347c35b45419aae150260ccafb0b222ef21abcbbd06ae164457d4181833e060260bc657170529b653685ec982b1e643f04c1391021cca114cb9f170106ce43f89670b09055e11481b302ad30463b382430e75303e570841304c2171a606cb7701bd302e4bb88aa97af29741328ab08a5f2b84297476f86462f5a004c8b1133a1dbc00448ad856e22b2604ca270b69301e4bb8ad0980b2d8c08649f793ee000c423435386a60cfa601c7bf12211c464e987670d7a1c42541c99115050b9e01f82e6950716945414c0190da06f425f4bff9ada0dea157c2af0a752ff605c85da97f71d6c6844bed9ade0dea5cdcb9b15611c464e986450e222fb25e5c1fb04b529962628bca892329942484bf98b8e176a5d7c5a3175d043661789d318362f845e78b4d15be160c4e6810d13a116a62d1885d107104362d4865b02192efe67e89d719e62efc6828ce70b2616d25f9c63511cd1e964ea82b10f492fc635e87db0dcd0d9e264898108350d2e1a5836693271b243a4899297df2f746ad459f8b3e14324dec981137915066b88d6d14d615025f6c49114ca1ee25f4c1fd11c9282e5058b548ee72734451854d0ee50c2602d830905f52f9e2d285b70b9d11863d78a4d08c12f96526841a965b0a9c2ed410d95f60abc4b38b2d16ea2dcc29d810d000a211a0eac23f03aa11aa5efc0ed0b052f7668f8b0897b7353c3324bd9864a2f5e1d38a1688c30c942304bd5932224e25e9c03f075e035a5e8c4c7011a07c25e5c4c113492cee2698b3a9793230c368862f0c86)))) (q (q (q (ReplayFast.packedGroup 6 0x275a029ce03058605742ac8c7d1c060b0c232843f06e209bc128805305fd31f646b83e31642275a2acce030586285c21f826f151e275a1fbc9cd1c0610b438b89d6835f273c3a78e0313a211944918633093a0a641fb85f9027e27542ac8197074e06ac2c481ae850f20243fb881313b202e470183ab15ee0f344eb427d89e609f2041c9d90756020c143897306ba026c4b74c7b93ae204c40486d5174e273405c8e030fee27641d583cd15ed0a1e4ec83ab01060d62137c26f050d296e52d85cc835f095439481af0531069e319813f1282069c0cb4b518f862aa2131c25b0a2e2d42084c24f0212098a547c3cd151d29c639b8a710e6531e61198a25944a064a624c0bf0bb20e6a1b4c3ab15e506464e882590b1a0f3402c819106d23122633cc6713b931de4918921139e31d601f89d498e702fc2ec894c93c7275c238805913c62aba4b4c7a712d20942638c8bf163128d651a8a9698df273c3a7853498db27744048c67951a2a2c4b04c65851a0bca630c38701d6022c0f74c599aba1b6452586f50cf60d4c33f86771bf637a44f68a6b189f194c6b94c4b8992131c2e54697828a051c28b869692bf09644af8a14978b24844874b7b9706170c54b441197c227444e78bcd0b862dea203c411080d2d965e281eb018e02a40cd486596ca213a430c86110ca27a2258c3df133212c2157c357055e2bea1b4c9d708c60a2c179429586d219b414a858f1a7530fe4e6803b020203624dec9bd16a930ce3e08afb1863259c0da4bd39ade28e234cc2430d3207b25e2c0a5015a066a5dbc4dd13992eae00789d6975327341dd803508d5024e448809296d309541c3828914050276045809d03dd2c7604780ae946308fc5184aed93a21ca412a8133032d01ee03d809c953f27340cf872907720226044897282230ae40884a95810625ca539cac513a5297e3a087630e7125562ec80bf12aa2732498c93109a128f612187470e922a844e749e3947a0bd2387c9d50f3211ee4ea892108f50b5638787e305a91a964ec89e306b502764ec809d13c61a9251ac69513a22f8c5f58ba8943f308c4e98c3f10451a9604e807b06b506ae35281ab13a1229615f87bf00510e4e4528a9480db09442e3805500e501a6034806d0725272e15f82a7161a27524decadf0d2a2fac5c18b1c929737ec49bc677126d25062ab89330ce924b61d58bfc91c7248c48745a9914616a20e7c1c5039e188a468c8a5075630022b6cc310ad922ee12882c3159922de5b189130ca9229e4e688a302fd1de64ec88010ef10ed61da8940884f277421384b2836b2fd45fb81b5139e170c4e888b716d1223e1ff80f290331b542e447f1841a096a3f3c32515551c5e15d87168fcb2734046823f15411f065a789cd16c6244c5de44d1911e28d219ccadf0d2a2fac5c1858309a22c7460d8339185d1ede00c801b003a150a3d5cae10eba094a3becbc51bf11db63c2844f0889003e15d800e8e1f1c3c3f282d48e4727544998a6c8b4703fc1dc831905120bd221cc7eb0f55107e27d8c6487f703dc17f83b886330c6445d4395872a094217fc2ff13710f0e1218312872b2de44f98ac6862b24b407c431380b22eac07b431185ee0bfe07882f285a31d3c61942b5851a0bca119c25904650a4e1ee8b20801f003c4ee89810fee2a344e9405780ae0942140cdf311a2319a11bc9cd047e2f4a05ac4970d95012e49888a6801f274c27d804b016a2734007874f046e29cc39a4237816a27343a7804b0e6e003e23480bf0bb201641e68ad3091e0e5c56c833105960b340078444845b1c8c12d412d875e0f745fe40b593a608dc4ed804b00b211a4096816d13962bb427d80b481d70c0418380ea816b0ad41458b7906060c14581805908d20a0423483e10a3e0ad41458b79060e0c0c18280590daa29cc1168737016a27cc3a7816518960b4422242818e660a0412c87670efe27cc45f822c85030ad45bc8733137a09643b3822d0efe27ca096c23713b6012c5818281112204b2140cb030fe62214096874f160e287a11bc04b1606276c2ec812c845b0f0c13b8b4909b207fe12b8348825b0f84581805908d213ec1d783cd17fa248c225828105120c0417f404b93aa012c4e6874f0f32016411689d5139a228c49987990aae17ec096874f02fe0f3427d89b903fe145c31c867503fa318c296422d93ba0f3452f89da83ff27340e98717175d04b64e688a30e9e155c49987990ff60f3427d89b907f61f9c3f885a3103204b2025c04b13ba26043fb8a8d13a504b63e0825a809713ec0254111902a0942069cc45188e08dc423822d06220c52068c1ff09221eda025c9d51266012c4468799066e11a43f980d107da034c06883e113b5034e4ee8981096610ec62c841e81a3012c3f980d301a2276a069c9dd13022a344e940d188d227540258933111a1e641e6805905e60a2463080b90f7e28040888bfd0766274c3f989d50f7e1d7444689330f32188402c8337153e0b4c26c84d306260bea025c04b13ba26043fb8a8d13a5032e3d383948097274c06588bf1c62032c4ed83e11bba2754499879908d201641e68c6501722bd457185c506662b6469c844512160694631876d14da1ecc14686d30b72012c2ac8acd07ba16343be8733025206fc21c8bb708ba192a065c0cb13021fdc4df89d28197276c1f08ddd13aa) (ReplayFast.packedGroup 6 0x2f842e18c94993b287c5c544d592421e3c26a4ab793aa00cc2408ab71399326e1da87d893d705744f54c998da218421eac3d50cb5229e4ea89cd0aae1d3c50088a715c130de3a2875513d110e621c8007062d158e09f856309d514fe29f82908c97192c6b1474d93b20cb43a64b8d87d630da0cfc19f024e2e32359c6b319fa342264bc85f1451160e56f8582991b0c9464649cb8e92169c4c889ca94f31d9c3d68c0a943b01641e680f48b1729e42c547df857e1efc3ef89d6940f1fcc50e4187830e281a64acbeb1705324e1e689d681970ab41d780ca9923316c5c54c8f87da243c1f089da8c4b276425f83930c49323642f836893cb023c4f24c5393b21fcc25f4b9f973e29423e2c9d50f7e273c4ea89290f8923de61e8c5291e723cc47b89e899172e845b04b358a4e238a467c7bf1789080e4ca899d04050b7649082dc8f8b27344ea88970aae2cd43e288ce90d7260443543278d760c9a644c6d50b95321e4918914990b248c48a4c83848e11a448a42dd98ee115c16e89d4961f275c1458aae8bfb18042fe8512822f274409c84710541035608b80d485bb2c3c16e4a5589922952640c54d01651d5e3ab89ce88570fb42158b1298ff275c1c3847116761e72147c38705120a3a53ec4c9141d294e0f881f5099229f2059ca5313a901ee4ec8099011601ec05942e386020b8a16ec45718ee0b7263ec9d9011a131c138478795c21e1a63dc9d719fa297435a46758c7a19d2430c27305c9186630c89dc8c9721846b24185814e06120cac9d103460652032c45d1332192a030c54d152100ae01582fb00ca0182635c7c904fd31a61f087ba8a33275c12a831905121462632cd4f0b1e355c6b88d6d14d628e41c0853c86770cec20b841d1349318e0f381fb0dcd29e653c85aa985b18f42fc4c2b9bd21bdc4a542e384e60b8a4adc76712b52f9e010802313ae0aa41c3828908c6280a5f2cb7907de0b4a0e6c649039a160245ac3ab11691c8e2a787228f0704d427087828a4705240a289cf11722c2c29289cd0aaa148a5edc7db07b22f9c12d49b5936a275a117c6bd045d0c9e35c832703691dc629387708c3322fc30c44db89b6000c1484baf826609525d3c433137d1eee22782a9125518664c184b281130eac044407f80fe025430c476d85621db20efc2c50f7507760ef81dc96f70fc41ee48d993aa223453642118c7a248c10846258c4a236404780d68f3b1e7412a444b801e112c4e74b578172253a5a5ca3917b635ba58dc4fb057628a2588c25914e12c1e4cc8a5a896f27745f284b694b71fdc45f8b5684f7137c13d44cf93b212fc0e784ce94530c944964089939a0ee40448254937b275452d8620808b01144ea4411809209421eacadf08210dce1ea8373139d25a643f89d286430c845fa829d053e2f3c5e68a2917ed178e05f85e285d3273402082e885db273402082ec91a30ebc468481d903a2762041c0831399168e2d189d68d7f1afc58d426384c62752096c2a7025922ee4b489cc82cb059445d434d869a26f23e2c7c5139d031606289d695ef31a44ec4a899512318a321c64313a9272e0a78c2c83ab07544e646998576272a0f1c7470d3103460f180d084ef09dc4ee4add98562732225c2a908951f463fc87d088c311844ee4ad1975e2762541ca8313b12a1e5a589dc94eb2b744ec493f848e24fa259c9dd0b962a1c25947cd8f9a274a447c2bf18c912464e984910c91205e12c888e902b31ac4ec42b582da0ad23acc2bd102d012e3ac804a85830b0440a48ad87d222b2522c7f9160d0a461488d6292cb2dec51a46a58132022c352495989f60ac45ec4957803a00640da484d8046007c0da48198082035a13cca2304f11e1e45f8bc48eff0bf402e82f28e5b22fc58845318e5a273a20dc6d70992259420d43df87be14c21bdc37b1ada35bc2c78d3b0cc91d5e3a78a6884e309c44ec463190322772217c0bf085e274a2acca7506f514fe13384da88ef26244c589e8887f091c48a441192ae1042217ca330e9e02e44e6442d93ae0afc2258a44830727745bc87ae80c301840c143f78d922b42036c3cd00d90dc615d836886df22fc62542ff939e24a42ab84768323273c49481908523359407e829085b305744e7405393a6014c17f82d884e309c41ac42ff851a380c36a80bf0e661d9c0d789d085b3380c40486d500a60a343fb881305b22e9c0d789d085b3380c4ec89cd07562bdc1e689d6835f275c15d81ae832b01440ca42c396b6285412c853e850f01044a741c3939e1d5c4d041af88d206920c8c63112b1014e40786d5050e27340c889cf11920bfc14389cd0daa203c0c889cf09ba25ac50a80bf1192014c63d89db10121fdc4ec8a871026380c1d382b11432070c16c83f702da172c22184c906ba06bc1b782c309390bfe4ea863307f90b0e37c884c84df0f3402c80728323380c4ed8c7b0daa0a1c4e68a1513a205744eb82bb032100be408880f005e10ca0c8c19113ad014e36a8811101e0a1c4e68a1504b2380c4ed8c7b13a2119440487f713b2204c161815d0a7e0bfc5768053085e10b4215844f04de275460783711642275a161c6d5139a380c4e784dd11920984042808b05860fdc0d784430e2e275a1b8c2610efe094c4bb805b0f0d0bfe04589d880a7021470189d108ca057436a8a1504b214fc57680530b1a)) (q (ReplayFast.packedGroup 6 0x33aa536c9cf0b86316c5e68a730f81266e26c84d313cd1b664e680ff1535102e6798cfd128634146a18b2b1aba1b641a8858f1ae1068e046899a81bf273420580df160a0104536406f95c22a42028c1a300a201ba685ccdd1836287a612ccf118492c2e4e78929161534261e680b915c62bd457783b50a2528d602d8a349a0f27745bc84609a070ed41cb4d0199e615e2526c1690b9910264ed8409149a103267fc13913a60e2c63642e385c6275267dc00f0eb2273a22dc0cd08b533e6010802313ae0a9c1e68c7e8c8318fc3e68c790c8133de62d8b8a807b273c0ae844f00791116227844495632ac44ea859313ad297652e89d692c32774407896099eb28ac35b4c9f83d2327c5e74cef8b862f7c57e4c2997c230a2193c32715f931665848a2b99fa3412402c8b90c990b864ea895305c1167e4ec88050b3d08ce31f82330c6d1b7e09e81410dbe2322438c9cd0756141a32bc9d7002e005442f8ca48ab70afc1538870808b156c02241d78dae096439941c5838a075c31b41e98cae2e0c5748a2b0b0507960f281e901ad313e15389d68a7b37246ad86d9149637746ab8c4f18b229ac6f88df3113614f44598cde85430a844e84ced95fa1972521c6bd134d22d604688b48887275c2218a430d921d1c37989b5879a275c4e8826f136933ae5d68b5518a1337e51c84db1ad9336e5c1884901d92226444888499932bf4424865a998b091c234891487c70f8c14588fc906724cc4194a3580b213aa391c72313a9084e4e789331469083e10782130b9908ae11589ce995f2e2c658452187b22a1215cc9d7057214841284c9d909a2f5a642c58315f928d62a78a3498ab1e64446862098a330bc57e458193a61d9c2c04c3d874a2d22084c239021130b661c8b4681db03b45c18ae914562f7a614cce117d62ba464f8bcf17bd0f961f289d8982f273c5e685c3182d29fe54a8b6d179e170c6628bcc87cb1e644c88a7f07c92ade34d8c9c8d4b2764399873714e21b5c12186a4918b231455b403199c200c2584cd2116112cae6908b2a8d6f348435b475b9a3e2caa359c75b0d65309e3ad8d0a88e711cc3594c2588e6342a1a3cc51068d2d566288b5497cb30f462a43218642309a5dbc3211851002e190800a853b0a746134adf853a30a232cc29d00150dce1b986588cb70dcc32d4a9586e6309232bcadf0cad1a5656f869481db03b432b481d875620723cec79d13ad062600a8a94830f06240c34b5797ca2772592c7bf1991058e59289d8823f058c08f4a37857632ba4f5c9eb13a10f4e15383d28fbb057c3ee45638272158a2c5c58b13a9263645f8c84925f26344974783826e1e0a396c72d13b925962db8b5689ab13544ea47d1946e274228ec51d1399034606889d28d831b043e8482398b62b7c34a829d16c63364489896519b6274c16b86bd1716337c4118373134e2f3a58ac8590f3e12aa33ac8b90ce926a62ea89a8946b273c3a38c2c90472f8c4e88b6312262c52408cc5b17c60c844e98c2f176e2b7c16b8a351045174e40885d2993b1a9c64e82d699cb24a4671482390462e2a671c7bf121d3386076869499bf30a461289f8952f316c5948cdf0016336c4e986a7184e306c5b180ed152e2b1451a4cdf853a2b7c34a4cdd93a630bc2c888f699b7002c61486a6886710cc4b04823985230f44114cd996c6244c0184cd78772038266ac3cd072d334e1908c1b0016309c3534bb7985e274c00586a90d4e164460d8c2685b3003c16c459b817202fc5db456d8b3615b2315c62b139d2c164e6840b160a036a668c2bb15e931e64e88259027e31e250dc76714352ece1538bb295872b0c3134ccf811a131c60cc1c7136d21c643889d48adb30642b64ccd8736129c1cb4ccb92fa136a664c2bf06d2275a30dc61b13a90e6627883a90731331e06684ec935f27542e685ab04ea26ba592c99116492fd613a87990f49047e091812b07e2047a1e5c2bb09f20f2a54ac9cd0f4e2a525abc5a50e2621742e741d3939a155c0e946b196ae2732210cdf11be623ec2108bf517ee255c19383bf139e1ac4662c89913a107f60f381fd0a59330e0fc8c008b530e8c2d44cc193a206840ae8196997f204c4ee4b2f898e12f627d83e1097919865978cfd0cc111b604680ae87a70ebc5fe434987a611b41a44cad995a276265ecafb1977255c35d8b60959f27646568b78885f2b3c13840c3885e0afc06189d513a612a436b8bd9160e2762061c4af057e12a41e686d70fbe273420980c313a62d6c4e88b79161e276a217c7bf13aa12a425782bf085e273c4e98b8713a210f41e68b79161e276a217c7bf13aa220c36b84dd085e27341d78b2c997327744088c66899b050409a813d1392256a13ec9cd010208da120c4cd04820ea413e4445856213ec2224a3782ba008c00f801b08ca2bb23eec3f10fb923762ec8a368a3b237428e4cb7939e24cc2a785f8944b02fc39947218e42274a41bc9dd0fee20da150ca25054132d6042825099670f844874cb199fa275c35986b514c611ca657c2bf054e2f144ea4c2b93da30aa4a5cde9129505ae0b58178995b0eec63e4cab875e089a548ca9113a932a6080803901c103c60d280f105ed329e1d782a715e932964eb83cd161d2aee07f8aba9947275c0d782bb079a0164078848e9943275401f844f075e0ac42c44c9f93a2) (ReplayFast.packedGroup 6 0x18644ec832501720da41e782bf13aa2484487413982b204e40cb41b185b2273c0d882bd0d7a274a0d8c9d305b218642ad899113ae273c491822b0e8e18f44018aa3036228cc1178a4302a617dc3b48b0313aa16843718833170a178c112893f0b7e17a2380c7bf09ad1b8e4c889cf12461d1c31e88030dc5156e4ec81b113a50af63a387351382220c2ee8527163106c616c86190e0213dc278832513b6275c4e7892304562a8c3a386bd017208bc5218a3304b2054c2fb83cd00b20c4c082810306761fec27889db08e20adc15e855b07da149c12f82510272064c14181b113351fee1b4894913411c064e982d90c320c941d589d7139e1af405c8285165a25244ea462b876a0ebc39145a58c56200c5e542d985b213ec30c416390ba169454181630ff6326a16cc9db13a6275c5df83cd01722f1c00789cf17ea33ec16c82bb106e26441f088d718d211444ea85c5125e32944dc8701079a02e415d87bf12163344577829303f2098440e47018c422fc442e85a50e0234225f8c9d30d7a145c3f5863b11ca1d045f7483793ba266441b4bef93a603443b488f2978f274c4ec89d7177f0aec1d58cd1145231b25d9c14d177d25263a389c112910d2626c825706912ebe2738c790e752e8e09982a09343273c3a389230c7a200c11589a10d7a270439a873b05d217743b485650a4e15ac11089148a7b350c6a7853c96e7276469c8d4318c92b661538ba282ab274c6178591185901a63a48b5100d20552430c9d5074e2182567c3e71035269e2388059177628ac15383cd13b2169c4c88a45134e02fc2ea83b10a4e2b3c31a861118f22852567c977074621ca515c3a7064a1d2415383cd18921cd24d3c749146501fe099813919fe095403f82508f8b27342ec87c49003244c5b188b719910c9e1938afa8ef327543bc89d90f32264444689210a4e200466146bb86320bd235cc6b90d76269a30fc8c109f902265158b2a8043008400f8019139a02e4044452f96ea187c5b940f1985e274c4a185b501e20d5c0a5852e90d324844da412187d6048210ec21d1a0d07964e680b9007e0ebc4ee81d504fa079439884b480a30e1c02882548823217c2084531824e14c23a0c74110d11c86623872118892af6011802114b9051e0a28147156129360a6814f1561283600c801b14b9258e12c896293e327641ec86228c3327743648618936b31544ea49a7957a06d22bccce7178615e4595494b93b2071c1c58ace92931efc39a85dd09ad14be0858b9a82eb149c297416982ea05a42fd45419a9e2fcc6a18d5b178e15021e8ca6b1c620f4248fc9c914e102de0ad80b689a31d2c48f84d0923724844468c1491ff07941ee84b690972db454a8655179e269c5f148179ae22ac45f7476f93b20c944e683bb171a023463e89cd0f4e08da222c46507c2111239fc2bf0b891c064468c5282ab055439f46f382ea2932371ccb70a4e16862d0862310b22fc235fc8bf11fd188e2d087f90c4511160ae8444879316dc1e4468f887a0f7232fc151167d18065ef865e8aef2bec2b4c6611a8512965f58cda88b31b244ee444393da1bd4718894a80d301a435e89d286872f7471889f085330aec1a1426f9a762f7210ec017002a0ab43b741918b6a2caa078c9d70b6a250c3808d0e80d30a6410e89dd0d1e1d2402d80690e6a13ec2ea85d10ad215dc4a4819101e20afc26b40f184b21d242e989d7079a03dc13789db08e20bec07882ef054101a63a485d3043a27744eb868f04b201a415d845915a62b6422144598e921cd2177c063175d06464e781910aae24a457082ef0a49110e4eb82bb136901a622189d705320f3410e89dd0d1e09643a4805b0c0202fc2ea85d104de116403482bf09ad01a62ec89d7079a2b4c034832f12fe1292300c7490e69174e05f873489af2484293890e894b276c23884a501e21ca2221c299139e18f41fe42ef92220924110421d93ae0a644e983cd13321da410e868f04b21d2402d86f3102e0bbc4ed847118f218dc51985d512d615a42bb8949088613ec2de893f1236135c4498b9c888710cc25986e30c210bbe3a489cf0322155c49484431096149426b82ef12ee15dc2e9894904422ee210ec9d30ed2275c14c868f0c0202fc2ea85d112d615a452b83cd0aee27644a488a50e2e16f4487821d127d18064e9874914650a6614c8618879f0f345d9429993aa1a3c12c805b13ae0a9c1e689db0cae11c435f89d513ae0a9c4e983cf139e180414c46bf854204e409985c704de31fa300c3a7149213741e68c48879f2754347825900b6346c4e983cf13b6347414cc9d90b4e1d244e789230c7a1afc50689a10a960a641d186009a3b275c23882a70cae10f4150813905250f3e68d89d517b20a9c4eb41ff89b20f3c0ff4221844224fa68dc5d90e921cd268cc3a7054e2fe268bcbfb1611318e35c853a97ab33c45f9484b82e605a429246fb96da2eb2300c9d917aa169c4c8860118c628b45ed89d28df31be437d884a97ab27645ea85a71322318a5eacbd513b12a6e6ad8a9a9a2b273c31e83fc9a1f14ec1ab4c598576156a5a2cb450cd92fce6138c589003264440081510a4e2fca686c24708c6243266fc7f712f106160938184978f353c2c78d571ae235b45e34c2b99be3742584cbdd128e2c224f8cd5b13e224da54dcd71149629ac6154a739836))) (q (q (ReplayFast.packedGroup 6 0x306c57d8c8b0ad91a9e6178c3913a624d40d98cea8d371a5464f468593ba26643fb850a8cff22fc471467b96c6244c0f2447d862611f233ac30b06a519be5a783648cb31ff43ae45418a8207a2320ce030ced09361b0824c8c472f5c5b344d1860a1342286c57b0a190d861df853f06c117a66e488948a1b0b6428644c39a9e05544188a6b0702350c26145e5909a29722e2c3ed11c5130e6e48d4f1bba355c1c18a6b16021bf42d084c289a30d4c5be84d08b7f199413445a19bba276c6fd8dfd1be237cc44d8de5084630aa2bac2590e75156e238899689330c4c24c447d88fa0d4a2a0c849192914f615e835289870c14261450d857a0d2a274c3771aae292c1c184e88a0f355c0a38b66806303b4424803089d31bd453589fe87a31b2c4188a4b07a1130e261834a89a3282415e44c38cee0af21e0cdd1078112661a98dfb08fb19dc18542699ada09a2220cbeb15d110ce3378df8882b15d437b43e38aea37aa1e1c9ed0ded0f064f68dea870735746b943779ab61b3a1b9cd5b1ae50d0632c86a8867f1964353400b80161a9a18ac69b0d4d0c4e717867a861b38bc342430b9c5e19fa182ce310cf50b667188684857b38c433f42b3811e1052126c38306420a7c5f5858315d2308c4fc8b8b15ce2f746ad8d7114d627b46f48c39126a33c468285b51a86355c6b68a391ba237946fe857b08fa002c35386af08e6125c3658a4b0dfa126419f84411cb5092e5098c3c84831d1c33a407b828a2eca03bc43313b901c6038807700f5089635e8740843f188c4ec421d8f7e246a0ffc4f703fd068e0d189d88437093412587eb0e36137c28b420387c6276a08fc1c7023d0796083837283ab113412041b1838e1f720b1c5df0f05055668b89d6820f07a454a41058e9624942f240d98102086a044c2b3043900c60188b8280ff2c8c579406b915e2222034c08900d6276c0d882d90c32274c35e8a4500fe29244eb89a713aa24841f28069164a149c487407f93a601fc4ea81d513ad01fe04480b90c320f944eb807f0509022616c806b13a61afc7188b4f0d2a19642c88c2f0d521af40f28ce70b1e37740d888991c062d8c66c891317062b7c66e86af020a316c4258b8b141611cc6788c2719ea02241d5837d1a7235e45ea86cd19fa34146a78d5b1ae22dcc53585b5070228340a383bf0dea24dc6fd8de91b9227b2044c619020a29244eb808900d607944ea8799124206c457987f3111a1efc5bb80d8820b275c04481b113b6186408280b913ae0f3403581e513aa02242e282d90c3228a44e9879912421fcc26883410f7e205431087bf0d7a2484601890f09ae087c46185df14be2b3a082c3cd0eb215fc5c683dc81b302e44ea87991322036405c850681b3143411f80908113275c52082bf05b201ac4e986bf1c622d3c34a86590b2230bc35486bd03ca27543cc892119ce276c23881b10b1e22647018b6319b2244c05c8b8315be337435780d9007201044fd8b7711b21f4c1e08d79044633f4082888b18b6212c5c58a0b08e62b9c6788cf51a0a022402c89d30e2625942db81070c82080c1894089973616d404486cd1bba353c15e410581fe0c5206cc9d700b202e452082bf13a61af416c81e513aa24844ed8471036201ac0828341136a0de4487852701b2177c4d585a316222e8a082cb4f0d2a19644e98591185e1aa40f28ce70362226466c8b8315be337435780b912262d8c4eb82bf05b201ac35f8e310d7a27543cc89210b1e264430c8e03020a0ed41d583770c4224bc0b18cf719fa316c3a0884b08e6282c1128d1115621fac31d8bef11c9041616c81e51af22d3c34a865913a6164461786a919ce06c444c8cd917062b7c66e86af0172244c5b189d7148201ac35f8e310d7a276c2c786191c06055427884f718b6212c5c58a0b08e633c46138cf501b2041c081810512ca10646a786cb01fe353c4ea8ddd17360af667e8d050b6a37240448a9a81b30f0c06c4225850a34e424b8ae717ba1b346788b9519e20a1469c8d790a8105564e981b10c3202e44eb806b0d7e1d640aa89da83cb01ac4e986bf13ae0a9c4ed81b10eb2186405c83cd00b2075427884f705f60c0c1828b4909a607920eac06b0c322c0c1a087f3054e276c23881b10eb204b413081590b1a2a4c0d2828d0eba247a0c4c063189e0b7a0aacb8d03aa23fa09cc4970d9901ae4ec815513ae01ac4e9807f85b2167435e861914562754034852713aa1efc490890e80d705544e981891182230c4e48bb50c3205544eb818907da08944ed865700b211c40d8875913b204e40d889d7017218640c4815513b6195c46188c113921d644e986bd00b20f3423889d912fe20b45888671143a0a8403582bd00fd04e64cb8138844b01641e680b913b611c44ec832505120c4462b82f5071a046c185830d02320d2427489bb09a6130c5a4418982aa0b6411289d512421efc487413980420eac39483b90272062412842bd93b20c941d58c57034508960d886190ede276a0aac0b913a61af411288c311822e744e98591185e0b6430c89d913ae0a1434a86590d52316c1e78ce716520c941b482b712262d8c35e84f709e2276c0d88759044a22fc71883ed1af20eac69d88991c062d3c66c8b8315be212c66e8155141611cc5ea8cf1092e33f4682808d16f225cc29e8a8702063022112c9d705b2) (ReplayFast.packedGroup 6 0x2d443e181af03a62ee402d86811a76091c5fb84291af2225c1be8539071a16ac13a82f305ee22b404b840507f20c5c1078319024a055a107c6951836238c6738c5b16520a744e688c1118625dc4e9891b179e07a450f8b8b08e630bc3718cf1184e33d45b181490af206bc6ee84fb1c062754490813504ba074c1288d3b085235e41be853904ea1d320edc6951836238c6738b29053a07a450f8b8b08e630bc3718cf1184e33d44e98b63029215e40d7885f08ba11c402c8233079a353c4ea89cd0cae2abc17b842904a20a342028d79159a2a142be8897008a076c10781e104c50bbe17789da870719ac5a542ef816613ec4ea89cd13a603dc4e889cd13aa02cc27d89d301ee05c402c83cd08e22e344e989d5139a195c2e382ef057e1ef43e1831105f6209c03942ef816613ec4ea8921121d03de5e28b5b09fa2e3a039ca1504b201cc15082ef01ed0bfe3a78baf119107f63298382835f353c1bb411d97c2160a059c9d7139a05c44ed89d3023a06bc059865708bd02ce67386951836238c14e869b143e1abc6178c231872274c4e8876717c233f44e6817113b604740d789d513b2228c69c8a450b1e074c05989cd13a627444ea87bd0f86209c5ad40b394021ed45e785830e3611cc57387dd092e0f444ea892113b202cc2a68799137a228c3da81d313a20f341f082bb04ee0bfc1998ad515a224ac661844d0992262425a84d903fa262c49e84390576118c1e682fb1406015420281b107b907f64e88921082607f44fe4413924e096c51a820b071e1eaa17fc9d513b21e64490836705fd0f4670188cf1af2377420983331a9e2bdc6e483d088bf2e344ec89d5124229140e982570166104c022833107ba217c4bf8acc84af276452285c700b20f344ea88a30f320afc3df8ae105262bbc5e4815b159a2b440228256882727544ec8799124212dc26482ff83f20bfc4774257924e186a0d7c9d90daa2c1a08ec171139a276c08e8461035e27445c689d5064a195c2e38413161906be50d89d2823b276c0b889cd13ae0c9459784d303aa04742308a1b13a504764e88b8d13a20aec1e681af0cae26e42028bf9023a095a0f3c1e717d110a65b18cfd19ce33c468289d5169a273461780f10ffa350c335866507062fb45e9838116fa259435f425793a211a402c89eb04ae33021b5c69d0c72250217fc9d513b2228c3cc89210f6a18841ec821513c214aa0e9c9d511462304461825300c32b84030417193aa27344e7817107fa18cc27d81d31236274a0e9c61f12ed05c60b889cf13aa27344ed83fd0c66118445389d882ff259c1b54171939e27544e6817109f6117a0b8c9d5139e27342ab874f02fe273c4e689d507fa18cc17f832502e2275a0bfc9d91402228c0bf842915c105c645f89cd0e9e2754499855718b20f345698aeb0e6a1b7c0e9861509aa10ec57081710fe126860da89f7069d265e60d8bcd185e196c4e989cf197a2ef24b2c66d09320a5222fcc7107fa1ef43e186df08bd20ce3198c4090430aec495468f971a1a3a084c1a1021114be4108628878f2d341e344158a5e10521e3c6cf0216306c5e681e91846273c67583c7029a1ae21e3cc1b169a2f340f48c23139e27343678c6319d50e7e1e3839e8a5f160c60d81e9184630e429740c599fa339c3718cf11a0a2d8c60d8b4d018a20cc085865a835704cc0d549499bba2c02419cc1b169a07a46118c3919ce27544eb89cd123e16d432d8a4d10650a3e4eb828f04a910560aa8414928b2da44eb493f93ae01644f1807318851f164e689cf0e9e1f1249bc9d70cae0c9415d8b208d9f306c5e681e91846273c0f283450d9d24be07581ee924b0a9c21e82928d9f24d44b38c1b19d624d41b5c9690d710a5667389d519fa275c60d866d1ac6359407e836b10ce06d45cd86cf0529247e67e8b55113e0312297cafd0a5d246e3a78a328dc7306c5b180ed184630e45a686e3126a2d5400288471742196a0d5c1ab0325242e60d8bad0edd1b8e0768c23169a273461c893516aa1c8437148ff879a2b6232ec3ff0a4114be5b18b4d139a1974297833891c70a7419f48d780b6193241bc6d50ece28523eec1550fba2f7220accf11062341453585b516e210523fecb630ff90e8660d869b184630bc61c883713a50e7e1d0839e91130f342e3802890972ef430947fd8292306c5a689cd16721ff4526826712fa2e6241bcb550d521da2419cb9b029614ea3fecc1b16722af45068a5d108e1ff2416cbdd16122af4506884712691da65f0876913a110563668a3b149610523fec10b069d1fee60d869b18462f844e889cf179e160c35347eb983a33d42c989448fbb306c55e8a0d149a211c5af8cec8293306c5a6858315fa05244e6478395f2096a1b0ca3b0b4237442868de506c210cc5068b448d53306c5a6869b184630bc61c8be113a21aa44e6459982a216623b7cc51068d11f66ee858f14762df46e486fd0b4211f23b4c9cf179a170c64244159ba21052354c6a70caa24d4297c52f19150abe5d0856c82930abc0a486a8811327740448bd88e830d84286471b968e259c5a3834710fe161457e4673906229ac1c086650cda355c51d83e39ba60f8c6ee86f70ce514fe60d842111f22bf44b48afa89332e84297853e882b0f8c20a84988def377437e46e38a76196a367c72119951afe37e86728d53)) (q (ReplayFast.packedGroup 6 0x195c1e680590512353c5bc85c7151e0bec1de80d3126a1fac0ca89cf179e22644bf858315fa156c0128acd123e0a4412a804504ca08cc69d8ddd035d08ce4ea8921148a1e6403785fb1792145a0d7cbd5035e08b66a18232832b27542ab819509aa230c17f83fc834f00a402981c70396275c42f89d10cae22220cac61f1191031606289d682bb0ff44bb40c593b6014c27d80290f1227444e981c713aa273406289cf02ba24840ca805309f600a40e3893713a106564ec80590cae0a4c12b81718b8e2312062c4fb001e24dc4ec405393ae27744e989cd1436276c6738c5b0d2a306c14e89d117c6150450f8b8b19fa2b9c4718b2908e6308c4e989dd1af200a436b89d5139a0b0c44c8c670fee014c4ec8d3b092e01646178c39105a06bc06286951836238c6738c5b16520a744e88be30a82287c5c5847313ba274c18b8c670fee34ec24b8cfd15ce308c1618c2f187220b40d783cd00a6203c44c8471133235e401486d713aa273415d815d0fa2328c27c84f31372069c6a7819501a608b45e789351286350c3fe8672818b05c45e78b63018a1ff46a78d4305290c5e16189d113ba274c4cc80290dae27544e6865707a2195c15d815d062e28542c6888887a322fc4908cb91556303c48742c3939e27344ea83e313a5055e4ee83d10b9101de1468a02805f0efc445814712ce198a014c02f00521862017c02913ba0b0c4ea88bf119e00bc01489dd139a286c4e9402f93ae00a44ee89d30daa339c34a8c1b11c60a744e88be30a82287c3578c231af2275416188bf1242055c70189cd160e32e46338077096634ec5c2802f048e33f402c895f07fa2264150813f093a18445e788db0b0637246f989db121604cc2398c2f1a9e136c5eb849708290ff64e7863307f905c64e88921117e320c0b842c3858600a463689d282932d8c0a4406f80de2752116c9cf13a222645e78be3185e2d8c0a4421b9a22344c370821b09be08b44f442c3939a00a416189d31436277218bc9d513ba276445187f7062e1e644c0859f08250b0e4eb80290c32276c4e98405179e273c6bc89d102ba30bc3e88ce70d2a07a456f833f11322f8c2c18b6d13f21abc62d8b8b08e600a44ee8c670fee34ec24b8d4f14e62f541bb8cf108d2014c36a89cd05860a445b181491786350c3398cfd0ff906566b2829109b620ec61d81948827248438f86890dba210c5708c810f55101620289cd0052277441b89d287f30a3415c41a793a21d3c4ee83f912ee069c24e440593b627444e6802908ca10144eb805913a6277436a88bf12c222fc17f4405805227544e689d307c7277436a88bf12c20f8a1fcc9dd0daa13721f1c74f10660ff214ac1fd14d60e045a689cd1aae11f469d86730706199424c829507c50f46545850a871b02fc452431793b226042ca42af96c6255c15742ef820e30e210ac9dd0d86260c3d6842680e72754490899113aa228c3cc8a910f662cf447789bd0a9a085403941f993a616dc38987cc805300a44eb40f19186243a039c799132218d431d85a904b500a60788029139a01cc4e9859d0bb20672014c9d301e201cc4ea82ef00521b040cec9d50f3226444e688a30b4e24840ce81d311ce07e431a83d915c220e4548854d074500a615d84fb139a02fc1f283cd00510bbe03989d304c727544e68bbb0d7a34544e8805903b506764ea89cd0aa6067428e40f181e2276403989d309f6273438b8749146508ce4188d5714d60e0408640f1939a01cc4ea80f1041e2742078c07301e227344ea86c91a2a01640ed420f8c3e24843a4820f0baa2d443e18b810d1a1cda107c7490d8e2cc439d8c070ba2230c4c7868716fd076e49087490e6a1cec2ea85d109ae149c57085bd198a263c3488c7881e3273403989d30466274435e80f1186a35e2078cc5b1a9e273403989d51a2a22645a6869513a62eec5f1854100b2083c5e7858316da2d8c67e8d3b19ce282c6788d0501e2350c6ee81da84671af45ad420f9776248468a86bd123626a42e88527198a05c20edcd571a76274c2c88b4d0d2a30bc1a08ce716522b7c6858b8b08e6125c4e68bbb17c6380c4ea858316da282c5ea837703fa29ac1c0810d1ac6359407e849910ce2e6c1ab89b316721bd41c184d082e313f417f410d94762df437e830506a60af433b8dc90b4101ce03989d6816703dc460895a80e70434059820f02e204344e680b303b613ec03989da841f27444e689d503b613ec07b89d280e727545c6807301ee274a039c9d51242195c2e3847102ae0f3402c89d3041e0afc3de82fb0622209c039420f93aa248448741db93b2074c52289d282af1f0c487410d93ae1a5460d88e319ce02cc62d8b2909f6380c27884f71492131c4ea8921053a05c44e682ef07da22fc46088c3096a276c6ee897709a6274c6178d4f12362f3c0f48a1f171611cc5b186e3079a33c46138cf5021a274c4e688c1118625dc27d89d51242055c5f18b5b12b61b4c5a886931771055e34a8c1b11c6339c62d8b29053a273446088c312ee276c4e9891b179e07a450f8b8b08e630bc3718cf1184e33d444c8b63029215e40d78b8d1a9e377427d8e0313aa195c107852702ae29143df8d3b1af210a20abc9db0cae22644e98ddd1182275449089cd0a4e209c12f8a450b7225fc69d81da821b27445f0810d16b6256c2bc86d30a9a) (ReplayFast.packedGroup 6 0xfd46758aaf023901f64e6811713a600dc5ad86d1007a35e44ec84fb1c06292427b84f116ba08cc34a8c1b11c60a7462d858f1a9e00944eb859319fa34e46ee89db150e01f448d80bf12ee000430f8ce916521ad424b86cb00ce1a6c50f8b8b15ce2f744188a6b070204346ab8d430fd20a5203ec11713b2274c11989db139a00dc5ad86d116ba2a1c01e8d7909f6380c52484f709e21a5460d829d148a316c2c78d4f004a275c2c98cfd1a7237745e781e91846287c55b8b8b0d6a125c365807d17c2160c0798bcf17c2160c4ec858f1a9e34e467e802513ae164c60d8695053a316c0f48ab70d6a125c3658a1f1716308c4e6811713a600dc5ad86d1007a35e427d8e0313b61edc1198ddd02121a9c0aa4109906229ac1c08dc9021103ce29380f719d22b9c5ee883114d60e040868d571a861a9c3f4404b939e31bc491804b12361d3c53485d5017e25dc1ec8527166a0e8c1d88791040e144c3cd84ab190e0a442f885ef131208f422385f90432236c28140c187d20fac2e389d7054e0f3402c8cf9034a10f40c382fb08020fd439880eb0182261463f406793ae0a9c1e680590e3a10f417d825101d6254c0608239049e31fc079812700ce07d2084cc5b021a2c046ab86fd1a8603146fd8421077e29cc2b38b510fd101f64eb82a7079a016438e8657087a0bec1288a8f12a6030416682cb047214c463f403d93b213ec3b38a4511221fcc2ec8a930e6e206c0ce8b810eaa22bc458893b101611dc1f3851318a61e6c4ca86050f221e2c2b3893911e609ea01bc11713b2274c119869518360a7462d858f1a9e00944eb859319fa34e46ee89db13a22f8c23880590a82287c55b8b8b0d6a125c3658037149e128c1f483eb0942380c6e482ff1af20f3415381a514960bec54783f5059e37c467486f515ce0d0a01bc9d90b1e353c69c8cfd004a275c2c98c1b0d2a0a7462d89d117c6150455b86b5092e1b2c50f8b8b00b2045c4e982331bba276c4e6822d13b2163c6a78d3919fa00944eb859318361a5414e8c5b13a22f8c2a08ab70d6a125c3658a1f1716308c08b89d30466273444888dd0fe6273c5e783cd1132160c6758c2f02aa20c40a48d431aae00dc0e589db13ae274401289e30512273c02c811713b2163c6ee8bff070201f426084c51b922c040ed8e03055213d42478109007901f64e789d1022e37744ed80250606275c4e889e30512273c02c82a909ea13bc247803d01d601f40f743039c06076c6e48b00845b35e427d84f109ee0f341538a491c060bec17089cf179a246c2c18c4916c60b3c1e387e902aa08b217fc9d90b1e353c69c8cfd004a275c2c98c1b0d2a0a7462d89d117c6150455b86b5092e1b2c50f8b8b1846274c1198ddd139a224446e87f3006e273c5e788990b0633ac6178155029220c46a183511aae2ffc58081da85c3275c4e88059079a0a9c17d865719f211c45c6843d0b8e2a3c1288b79158e0b1c16682cb059e2a1c63f872905c204cc1278192806f274c4e688dd13a2273c4ed89d7004a0f344f1828b022e2e344bf803704a1052662d81491285042607583030212254a0edcddd0dfa045c4ed8025139a03146fd868f0182076a161c5450ace31aa14acc5b16c60e82148c78313b1034e069825284c71af44ec85a70e9e264431e86e71396248c5228aa30a9623a429382530fb60f6427387970a561bac2fa88aa84af2ffc22142338fee22fc4c089be827729143a486bd14ae04dc09d8c40841f27641ec8991145a17f45ed41db9366051457b41af92ee2a720d3c3e7167d06763b287450e6d045e4ee811713b21fdc4c08a8d13a5045e01281170b5e275c1e689d313ba1d9c36a8c67144a286208bc025074e276c4e689d113ae195c15383cd033a274402c89dd117e274c4cc86d518da2aac547815912be045a0cec9cf13a6277436a8c670b3628620cac83f103505965af8356806300c434d403d939e27443e8803d04a9009601289d680e713ec10740458eca27a2014c9d117c60112012c025005201cc4e984fb04c501ce4e989cd13aa00941f281650ee62914293819d079a0e34039402982ca27743fb8025139a1d2401486d7130e25ac39a4165939a27540b28025041e27344ea80251a2a27344ea8165004a274401480590dae076a0b8ccf11a0a16d4261416582ca27644e680250e9200a436b84fb0e2e1cd20b2c619004901b65be86fd00da031618286770a79025e53988990d9d01b62f48dfc808b22646424025805227345ae89db004a1f144ea87bf139a24844e888970052059451781c70396275c42f84710cae0f3402c8b790b8e25fc208831105f612044628aed008a162c036847b1446093c13a80c514920df404b40c5838e195c2e389d708e207fc0e5885f145e0314192839f0bb60ea404589e706da0d6a0b2cc6d13a500964e6802500522d72069c64709cd03160e381cb13ae217c4ea892113b2274c02c865712fe095c0b88b7880a7195c0b2402593b603144e8802900a6274c0e581c70dae27544e689d710be11c406989d91146069432b83cd00b20a245bc85c705f606544e7897f0ab600945668255008a099411940d399ce274434a8be30a8200a40298c1b053a287c6488cfd15ce275c23881c70396217c0628e0311c6316c5948473185e308c61c89d31af21b5c4e68325034e12a427b84f1034a))))) (q (q (q (ReplayFast.packedGroup 6 0xf344cf4009927a0022044c9d70096045c01b8025139a02244c983f7017e0f3a044c04b139a022450d89d28113274c4e8804b0daa275c02c803713b6045c01282a5009612a4253848d139a13c427b83a7079a0a9c62482fb09ba03ac4e781ef171a10f465a40858f8e2cd2025c037022e0c94025406d8f0a31a2025c9cd006e276c012804b0112176408b84c7096e1b5c5ae84dd13a2273c4eb82a5087a2de2025c04b13ae274c35e8037022e00944e68749064a0e9c1e682a718921cd2025c04b13a5019e46186471931012e08b810d139a2d6c3688c5b006e276c01289d7054a164c67e8b5d0d2a306c14e84c71bba0c9427d84f109ee0e9c3db83cd054e380c624891b033a147c4e78bcf03d2287c55b8b8b0d6a047417d805b00ce276c01289d7054e0f3401b8117098e27345ae8325074e312428f891b139e047417d805b19fa164c62d869518360a745e781e9156e1ad450f8b8b14661d5470187b716b61b4c36887671bba2e1c5c08247127a24ec325804b13ae0a9c1e682a5098e10f402c8b8d04a20bdc04280af18c1012e5f0858314060a341448d4f108e30bc3fd8bfb183a1b2c0368b8112760bec02d89cd0eaa1fcc448880b00961d7456782e50f16262413a860515fd01b669d86a502aa06d44188afd15f6250c6a18d5717fe0e0403682690cca184c55480b280cf01646bc8a8f0ff604940e48bfb180a283c60e89431a9e222c3ad813b06aa0b9430f8066827734ec6a18dc909d104760758c61024e07ca086c10d139e045c01b8025139a0c941d389d7079a0a9c624891b13a504364ed89d1022e2e3401b84c7004a13c427b843d13ae195c2388059079a0a9c5bc825105ee0214497403d8fe62bba01bc03713a600f44e689cf13b2272c0e182630aa21fd410740f38bae0b0a01bc11713ae03cc1e68025054e00dc4e9803d0d7a04344e88767139a1d2439e8aef13b22b244ec85a7021229e2086c9db022e00dc079802513ae195c49289d302b2163413082a7079a00f44e687490d7a27642d38739181602fc3fa8ac9021327644c8887281e700f44e986bd186a2732062cdfb0e810306617876880fb37746e98de51bfa1df42864067948a2d44129404b8e02275c01289cd0a9a06dc184821c807b273401e8b4d0d2a306c14e803713b2163c6a7802513ae164c67e89d31a7237744ed8c5b14362d6c52286d10f6e0f3415380c1139a27644e9803d16b61b4450d8c5b0d2a306c14e80370b1e353c01289d70b2633f469c811713b6012c34d8a1f156e2e2c35a84970d96019c6bc807d1c06031448d897716c6187c67481710d51031601289db022e00dc4e689d913a600f4033807d1c0635e40258a1b0b1e34e46a78c5b0d2a306c14e869b143e2e2c67e8c2317c22f3c2c186a7004a275c2c98ab70d6a125c36584c312863012060c9cf179a305c63785c3123623744918a1f156e2d842ea80bf12ee35e43ab8b8b0d6a2d8c1d18ac907b20a4424b85130f3e1b2c2f587ab16ea33a436781710fd237247018d43001e355c6178be1049901f64eb82a707c2118c3dd816115aa057c50b8293051622b41638a0280cf34e467e802513ae164c62d8b4d0d2a306c14e804b0d362adc35a8497143e2e2c6118be113b627344ec89d3007a2d6c36887b70ece291450d8117006e163c6a78ddd112223743f985d9179e206c39b8b630b061d143aa86a711ea05545fd883100ce380c1f08be70f76211c56a8c2f180a106c4a18dc9145a350c2058b5f1aae1bd45ff8b011bf614346fb8de51ba209a433286130dfe1ddc2ff8b7480cf27642c7869518360a7434d8a1f171633f469c8c2317c22f3c2c186a702aa20c45fd802513ae164c55b86b5092e377460289431b92350c2058d5704ad012e4e689d3007a009408b83ad14362d7401b89d713b60d242388657171a1a3c2e384b709820304033403d8d2a306c14e89d117c6150450f89d700b2276c238803713b2163c6a780250b2633f44e98d39022e273462d8233156e2e2c35a84970d9600f4701804b13b6274408b8b8d006e275c01284450cae10f4701892516f2372417f404b939e2f3448d88dd0b0602fc6bc8b63079a0a9c1e382f7072e05c41678ce8807b0f84225403793ae274c4ed8025139a00dc5dd86bd0e92274423880590f6e0f3403e89cd13b6274c4eb8117006e2eec4ec802513a2012c2c78d4f1a7233f42c988110d6a125c3658c5b169a1a545f1854115be33745c58899149213dc2788b63027626444e583e519d22b9c5ee8831007a282c5b685830caa0b845e7853b07da084201ec9cd0e9227642d381170b1e34e46ee899113960f943f48d431aae2ffc1c0803d1af213ec701810c80fb273c2ba85d3127e06ac491822a80971af461a403d93b2273444887f30bb20fcc49c4037939a274c4ec8a45022e275c012803716b61b4427d83cd054e012c4e6811713a600dc5ad86d1007a35e44ec84fb1c06292401289d7054e0f3427b84f113b62d7411986951836238c14e8c5b0b1e353c2c98cfd1a72377403e83ed01ee37246748b290d6a125c3658a4b018a2f3c491865101821a6c50f8b8b15ce2f744188a6b021a355c6a187e90529031667e8c5b0d2a238c6748b290d6a125c3658a4b053a37744ed81e91846287c5c58ae717ba20c4535810d1602355c37e8d43018a1fa46fd8df10842) (q (ReplayFast.packedGroup 6 0x312c2de845b0d16067c32440cd8daa10f403480ab006e02344e7823f01620164150825912be1ccc55085dd0bbe275414d892119c502c609989da80d301a401b40ab806e10f402c86d5011a111c26384fb0156016405f84428157110c2ec89db02660f841a484390486091411d8a210156127c056819a8157276c1f08133098e11a410189df0162033420e8417067602ac27683b7129e009c5bc443988b610e4141444798da10f2056c0ad018f031c276419b8aea066a221c6d51362110c3b38732888706745b2443d879a1b544cc8037017210f45818ad91026055a21ec43d13aa110c15f8b0c888700dc1d580b9079a1b544cc8369199a204c0ab443d8daa266415d84430daa266421e80368887009458d83691026055a21ec95905760f3405c8a1902ad10e6243849f015d1046056841082d7115c490892318ee05aa214c9d519d2164c54b86b4877b03b44e88be10b860ef201dc2430e7500b600c89d7070e00ec1d7802d05f5109e3b38732882b0a7450f88f7186232521cfcb7d0dfa08441cf835288270ed41d58405880a2762208c0c703d5102e4ec888d080905fe60d8b4702fe1dba202c9d50f32330a200c3bb020217843a9873486830d0419f859118360a721a6c0b91575035601c80d483eb021c07f80da834302e41d580da82fb244c5788b6305520d340348be082f7273c4f381a108a605f20b5c9d5139e0b7c1c3812702f605ac0fa43f78162331a1fac0691486274210acb01042909066f98df111f609021f1c89f02c9042603489d113a61af404883e313ae01a44e889d30ece1af45128c13163604221f1c7bf099a26ac26b4225812201a41f141098d7a01a44e887670e761d2c11289ab158a273c60884cd01221efc3bc8527138a00fc48b810887d72d8c6144241926609042aa88f886ab2dac1aa43c799fa05521aac19114c6070a17fc1f3128e076a166cbe1078e2742125c5dd0bbe2724293878f100d085612588950599024610a809113ba204c396410993b226443c883f70c49024610a832513b20ccc52489d5075e275c03489d1194e02e44e986bd0ece2b144d584cd176a1cec4e78875048600fc0488109138901ee4c889d30b2230bc0348be113a2316c5b183a9126a227c0b28b6700f62f3a166c2cd07d50a5635e8a2084532ffc6a78d56842b27544eb8215075e0a9c579421593a61af403489d11356133411489dd05360852114c06913a2274c4ea8ac5139e00fc35e8c110ece08944d584cd0e761d2c1fa8401052a1af43b38a250f5a26441148527138a054449e879105fe189214ac06913a2274c3b38a710d7a1cec4eb89d5077628f41aa82dd052910064ea83d313ad0fde004847887eb01a44e989d1158a1af461a89d50ece273c512894d13b1059661789d316ce15a455e8a4d02c90fce09c8bc1149629ac37a8b01043208e41f5c2bd06a50f4e27d83d287d3260c2878ba687cf2dac1848a6316cd0f8e4e887ad103901ee03d8ab0873f0c2c1cf824e80f718f43a3807a87672f741d943058322081c16c830487a3023c303818e879f010454043c7939e2f3467742958bbe17745cf40c5877e03120ffcd3917aa0dcc0ff829486e734e45ea889f1a72276441883730a0e14121d3c9cf0aaa1a843f683a68783187c4e243bd97be0d6a1d9c20716ce07f418243a7874e273a1a5c69b17c2274432a834a876330bc4e98ce713aa0c245b38c9d06ad0ea65b18c2917c2274445b834b85de24745a94303906229ac58086fd04320d2c15e8239049e108444a8a3b15fa0c0a1d3c55518b90e8e2c78bc0866b0a2c088430395f60c0a193cabd149a0cd419343a196ce0cd457d439f9b9222521c6c93519760d6a1bbc8270b32094a005c36b00150db6190800a86d709ec5db426984d22eda138cbb105ed022e045809d04e22de21adc6fb068731445aa4335957a283442342d9906207f42c782d8862f29ac1c082c6862730bc3eb430d87860f041864305949629ac182430d843208e415e83528527064410782e1149634ec37a858f05250c2668085688393163c0e4430596020f0c10882390ce90c0e68085691aad0bfe42d885710162462170c19116ce081c0fe829485b334ec5b342cf8a4e034a166cdf70499081e6a7820681a7209c06942c3843a2f744188a6b07022dac5b38d5714762df437e821905860d2a0d9cb4703661dba14aca4b14d60a52165cb0104710b1e5be86fd04320d4c161c2bd0bd2093a149c831043229ac14983528553306c04486ce852b2c041e1824b047214f2149cb0104720af210dc147149a086a13dc6950a821a6a134cc2919c21292131cdfd0619095e6fe82d8849f37f4320424d9bfa15ea125cdfb05b108e66fd8640845b374c6f2421d99e6309a10cce03060908467018312841f30741bb42078d6e0dda0ffc49706ed07ce60e86ca83b71adc36541c98d6e1b32083c10713f1070e3308b2a836f19846a241ab8b6a35120cec2430e69063e40c89cc830f09640c788d682e30cd44eb408981121a9a0a4c3b30495025e0448096827706ac4e8411d8e9e0daa08bc3e10b89043666483d481d7190c01240b388de07fa044c03114fd012e0188be30caa29fc4e88bad1092079201bc9d3004a045c01b808913ae02cc08b8037064a012c4e68a1b13a2276c4eb88dd139e045c0128037171a0a940448d188167) (ReplayFast.packedGroup 6 0x6ec0f689b715b60f7412e870c817b02f44e941a5806e13ec0d081df04f22ff44eb41a1806e27640d08b1b13ad06860af8083029227444e986d5133218c42dc89ab0535057e4048037017220340ef89dd09f61fcc4ec8c93120903a633485ec8107020c63689d28127024c07040df93aa32842a1408381060cec56a814913a2274c27d8aa50dae06844e9833b029227440418aa50da61b4436b87670e6e0a6456a815f02c200dc11f84fb017207ec01b80b909f6077c00a8079010203a44ed80370dae13ec23089d9047e02e45fa83e108361fcc03b885d13aa138c0d2888d110a275c0b6846308f6248430b80df154e099c1d241fb8a361e1420d87af000227641298bf50fe601dc0fd83d90ace15244ea83d313ad07ee4e887670c8a317c31b81fb03ee18b448188e481d302e41d780e907110e9607285a281070a6419d8ad502c2274c01b8109047e13ec05f85df0bb222041f183a50dae209c0008785010209f44ba805301050e9644085d9017e0a6419d8161029227444e984fb0b02276c32383e1139200043c2818304fa0e944ec43e388ba2d5c0d04299829227444e987670daa266455a8c130e061774386897913020a644ec433b8676105c4eb433b806e0cec58d89d686770cec4e989d90fe60e960a489d10ece014c399433b93ae274c36986d10dae0cec0a489d10ece00dc58d89d90fe600ac01b8b1b13b21fcc4e984fb074a276c6348052874b00dc58d89d90fe60b044e986d30da202e411f84fb03be05244e8897110362cfc503870b0e1227540fa844f007e04b40c2838685432f845ef89d101120f8a015c87910de21ec01b8b1b13b22fd416083cd017208fc27d81df0e6e105c4ea806f124201043058669191e2a9c4ed86d908c624ac224844d05420494104802b0a310a861ee8bfd034a0b4c1d280df09b20a8220bc4fb18d2276a0c2c18503610cee4e9880905320edc4ec4299806e02e427d81df064a324c48240bd806e202436a814913a21d9c4ea83af007e22fc4df8b1712aa1cca019c161017a00ca13cc037075e27541d5870b0fe62b044c0859713aa1efc435861683bf0aec4eb41d5817232a20d2c7af06ce1dda0d0ca6f096105260d281490fe600dc4ec89dd1636275a041c9dd13b2131c04684fb047e29ec05780bb010505260d289dd09f600dc20b89db171a0f84222842d13aa248405c81df01660f7416984d302922e3401b81df07ba02cc05c844513aa13ec1f0842d08ca08fc3858897111a1c644ec808d03aa131c0d089c3067626944d78a9f089209e20a4c88513ae05b415d80590532176c2248148882f276c01b81df034a27744e98445082e277427d86571a0d105e02989d8834b274c0d2803713a631b458d89d6834b08cc4ec407794ea31d43124053910621d45488153004a010403b85dd0a4e00942ae899908ba13ec4ea892113ae2c6c1e689db07c234341698417065e0cc40e3805302220ae44e889cf051a1dd41674077910621d454881530aba1774293802513aa24844da85f700821e643da887b017e275c15d8b1b11da276c6868427179201dc3d586d9051a090c11f81a51666274203bc9d704ce2f2418c80770f55109e1ec8ac304b50fe62ee85df13a6220c43a8771048e0fe401b83d313ad0fe6491852709f6276c1f08037152201042138367038e072c4eb8053079a2744167800107f21d72213c1eb1636275a20ec3b713a5105e25a84c90a4e07aa205c3ed1965064e4ee88bf03250ede4c08999076d00c65b1891300610fa64de83e883b31324263877703b229d21c5c9d9071632b2098c9d9099607c4098835c8227044c0d143e9831e1732193cc1b064d0f46020803f11b102661ae805f013225ba1dbc6d511e1037e047860701bd0e763e9873f0bf50dbe4ea85570e1d0d2615f82a714010c9e5b3832707cd0a860818a65133612f2122c8a31609080e4ec8b9b14ba2174436862709922c720cfc9d50f7e067a0bfc6fb02fd07ae4ea87bf0815067e4ec89d50f320dd444688d907a2189a0cdc3d10f9e144a0c9c9dd133218c2066c9dd13323222056c9dd0daa26643ff8156815702ac4e887670daa02b450a89cc815b033405589d10ece023436a803b13320dbc22d80af01520a84056815710261a641b440cd917e024405680cd032604dc09a8787064a0eac15d84fb079a0e720c9c0ab07d22742066c9990a6d02c61218a20815b02ac4e887670daa26640588037021202b2058c6d50156274405888cb119a272421340b18daa02ac4e88767007602c404689cd0bb21cca058c9990daa0dbc057845b01520a8456540a9815202940f540ad9356133439d829b0dca172a055c0ab08e2276a055c9990daa10f403480ab06de00dc02c80cd033e02c4121819d12c602b409989da815b064c0648203054202b2058c059087a01a405580cd033e266436a836f006e023405784110162064c12c895f03360912150c4ad093e0a0a101c5dd0bbe0a6c4cc8202848b00dc0468ce513aa2ea467289d50daa2664399820316f20a944ed42038c6221f433f419f8daa1d9c0cd8427033e04a459b8ba518e1067e36a803700d21d9c01d808d1332109c4d584cd0536312c0f582310c92191c3458ba51219066e46588cd13921cca066c069015600dc046843d0daa26644e7823f016203343b3873313561334639829b13aa))) (q (q (ReplayFast.packedGroup 6 0x4246ab8b7d0dfa01f43368665167228340a38dc901890b260e383dc85870ccc65f42b1875e0ac40008af4830b0ebc158818500022bd20c2c1850586273c00789d10ece1cca016c01b005906164ec83250652109413c88e1030a18c2161c2b1075e00ac57a42bd97c627440348cd285372f8c4e8806918360c82048c091006d0a66185803b0579085601d821484f326644ee427780760fca12bcb0d13b9092e01d830283ff00ec0ff40c580760312124c03b062d08de01d8256846700ec161407d807601f210cc03b0431088601d830c840b00ec1b041fb98e227720faca1b13b907ae01d84b683a300ec13b41cf807611820e4c03b150d06f655a89dc837700ec16941a1807612d20cec43713b9062645f89dc830b2a2c4ee417180d2306a088cc5b139e2f3446487c08077275c1e6803b13a61b5401b80b91332275c088869913b20eac66641659836022444f8c2f02ca0c9c5e740d984a20e5406c416193aa24840f5403b807627644e987f7076d04266a7858f16b100ee01d87f7076e274a061c42f007e057a01dc109018600dc05e84c7011a00ec60c823f13ae0c940b880df085e00fc0b0815e818727543df8b0c8077275c05e8109006e131c192808d02e2037c1ae89cf18e21efc3e487c70186275421d840105a200ec0c1c0af184100ee08489cf18e21f243e3843b0f7e263449188bf0486067401d89c90492139c3198687086a200c30182e9044215ac2b24171875600da04ec9d5011a131c11f80af1832037c217809d007e09543d3818901c1058605589d282bf27cc66b4121928a044e00c801d0a5104464c088bf19bd042601b810913b208cc4e941099636275a06fc11306b900be0178664813302bc04c40d38ece1cca05ec109006d028e16083dc80a70ad4290400193ae274c00088811106177c36a882713ba2c6c4ec8053051a1d72029c9d713a6000436a89dd163627642ef88270056273c4408dc905760f340078d3919fa028c5b185d9169e316c48986cf13a22f8453683e718362f3433d829f053a03b46858c2f15ca04341a38ab70d6605545fd8b6b03920e8c4ed8ddd1a9e355c43d8b151246118c2e1872f017e0bf43bf80531be237cc1df811b1166148c05e405386a227642c78bff16021bf467e888100562f3410a805300ee2f9c4238170817b273c12a83b904ca0f3c4a740a382121162000c0a3000222044e9899913ba276c27d83e1015a014c4ec40a38002028c4ee899913a5028e2ef85dd0a4e220c2ee802b139e177c3b88247124613ec00080bd01a602b42ec845d110221d405f83f906fe0cbc19880a313b60ebc13086330c220f74296813f006a043c207894f08460ee2051c9c90f2218a414688430f420ae446384bf01462e42069c3e113b502f64ec8b1b13ad02b626383250976274a049c66b0ab1020e44f8326809f0404027407793b234e42c785be800317742ef852701a600ac4e789d7110217742ef80771636276400789d1015a024c2ec888301be000401589cf13ae22042ee85df00ee2c6c4ec800f13a20f3405684fb012604242ec888310ea21ec05f84c9017a0a34102879f13b60f842318a0305e61dfc4e9805b00aa1d9c05888bd16f2020c41e842706ea22e434b81f507ae0284553813f0f3a0fdc20640df82be00044eb83cd09f60424440888310ea02fc01589cf051a08144a889db07c2118c50182f300aa2de4041837507ba037c090811082bf1e4431440d38056273c4eb88810bba177c03b8b1b13b2003c4e880d313a504865f3830f059104461dc80db0162274a06fc9db08c60f8455c81230a22121427640bd8a5e2152056c8810bba177c03b8093015a0c9452d89d8815b13ec440841d13b224b44eb40938576275a041c8810056273c0c183f913b101de53389dc805700dc05689dd0222274c01b802b0582275a015c037010602b44ee810900ee132405e8093065e13ec4ed83e10b7205244e88767066208fc0af83dd16f2098409281b1024212d450784030eda275c01580df00a62cfa088c9d91636275a049c037015a277405c808307fe01e404983ef07e204444eb4093806e02b44ee808307fe02e403c807709f60d9c1ef841b012602b44ee8037038e000408889d6812705244e889d30ece05840a489d113a61d9c1c78733029227444e98767039a192409e8137015a277439d80771316262401b8bf5021202e40af887511061764049416193921cca05ec0771316262401b8bf5099202b44ee810909f602e40af808307fe05244e8816115aa01e43c2851b14f600041ef841b13a61d9c55289ab142a1cec43a88830bba27241c78649039a024e2938201106a034c46f862f08aa2ddc3af876110e215842d9872b063607442898237037901de01b80ad13ba08fc27d80b902be024c01b8bf5015a2774084823f0172057c041888d138e06844eb8b1b00ee073c38387bf108206ec05e831b110a08dc2d880530abe0c72049c9d51942113c1d7803f01260ee44eb82c107a604b456a818483bf13ec1e98ad518d1069601f83af10ea25444aa41a193a600dc05689dd02be2fd411f86d70106223427d80b90da2138c4ed846100ee2114420824b110902f62ec86090e6902b605e81a1015a274a049c03713aa1e9401f809315b902f60d281a1017a124c2578325006e042411f808313022fd428a89e51242) (ReplayFast.packedGroup 6 0x2764e78923006e0244109822b0e8e187c363873b0cfa2c94488409b93b6276404d89d9006e072c0e38c8d13ad026e0e789d70092273c4ec801113b6274c26380370172023419283ab01160ccc00b851f0162070411d824309ee13c45e68913169e0a7c0f48adf16c6041c19f8c5b17160d8c2e1817d0d6635e46ee8d3b16062bcc4ea8ce7057e28dc07184d7184a33f40e48cb7113e289c46a8dc91be60b82045c049139e00dc4ec83ab064a022c46e89d28117274c013c09b123500464e9808b13b2274403484c7006e023402489cf07560c9419c835d0022147c48d805f0306072c0e3809c802300dc4ec801107560c9402489cf013627440348be300922f3460d8c2f006e0ce462d8b4f16c6200461989d718b627440348be300922f3414f8c1b185e00dc0088339082a2e2c69d89cf13a6160c0f487d7071a08741e38913057a0d8c35989d9011a131c1d5832506ba35e45818ce7061234040fe82071bba353c1248d5714760e0c0138d64813b00dc00889d9191a275a04dc0370baa17444eb8b35057e2bca013c0fd10c62682008c9d30092273c46e80270f7e275400888830a3d00464e8806913b200dc1dd808b0022131c0468ba916f20c9400b40278092273c4e988dd011600dc4ec808d12462e0448780f1048e0fb446089c90a3e0eac19280d700be036c01389d9098e02341ae80df12f5009e4ec89d100d2131c046841108b602a40578409081e072c0e381d7093606640d180271899022e05c803680c7276c1458408809301244ec832500c6274403484c7006e0eac046835d067208fc05c8ca90306022c03189d10cae276a045cb790eb2275a031c0370172012404580bd00c62764192803707561f644eb408b80c601244ec8325098e022c02489d9039600dc667806306de275a045c1eb13b5018e4ec808b00c601244ec89d30ece275c19280370dae122c251849517262d6c39d8243013602f41b482b716f1022e01b80b9006e2764045808d047e0124263832507560d7419c8ca90305022e02489d913a61d9c6178ddd19fa275c6e48c5b064a00dc69d8069017a01cc35e85910666022c5f08d79169e2e4c5e7826304860dac5b182371a16244c010867111fe2e2c1a5888b19ce32c4573893517aa227c04e82e10bca0d5a04dc9d9064a0eac046833906ba25cc02f809b04aa116c0548282813b34ec1848d0103fa081c53582e8811701a414a89d080e32a64169406396ba1e02024c03713b201240318b2504ad018e65f819313a501264eb803713b2275401f823f009202344ea83bb054e02e41718cd6809301244ec89d70156274a024c037012208fc4ea808b13a2012406189d70eb200da024c9d9064a0244038803713aa252c0e5808b13a227646678011098e018c11f808d077600fc1ae80df0f4e0ab4070804912f501c64ec84c701b201c40f589da80e300dc4ec8091011a08fc4ea8011199e00fc1dd84c701b2037c0388255011627440988a3117a2018c1d687a709ee038408a80cf02f605dc04e40d9864a2762045c09113b2131c01b823f011a022c0578091006e276411f8ccf13aa004404683bb007e0ce40af408b93aa2d743f2406393aa018c15389d680c700dc04889d90116333c4ea8011098e018c4e8823f011a0eec01f83250f4e0d744a680e116ba02bc5188a1102de27d2045c06313a227644ea808b017e25340fa89d28117018c4e881bd13a5018e4ea815b012200dc11f89d900c6030c4eb80ab13a5018e01b815902b62764191823f13aa0eec01f80d900c609cc1af811910c20b6c15f8b1280c7275401b823f02b2056c06c806313b20c8c04589d28187276404684c7129602ba045c037047e276404689d50776033426480c280c727641918091047e02344ea83bb007e131c008894b0672022c51887a704aa05bc0708063172e27d206cc03713b20c8c1dd818900220ce406c42e986a20ba219cc9d9011a131c19283ab01bd0a466378290847308444a4823881d3275449480e8860331b44e94045957e24c40228736849b2d8c4898338845b275c144830105e9086611682191b9210cc1264079806e02ec03c40998fae0e32012c025073a2752016c02d1399005e04c83588023004400b838a820b228408242d181221ea401b426380d20faa11bc823006d0866168823704c50846168821904210c164468d028527090c30780da81b327cc06c403b860a00ec14942e1876600ec1704389806e101c204848907ed022e04589d884e309c44eb4377875e104a1bac9c906ed0dbe64b8036825b04b401b41138036044a1b3c89106dd0906120809081ab03544e642ff85fe275a01ec03d08fe2772039c0730121025e04b82a8858b27c40484033858a00ca055c0ab13b90d8658d803686ab0e9c04842c7873e00ec163421f843e02421a9c2790c610b5616a8090865b0cb401d876a86830d544eb433b87ce275a199c3f5006d0ca61f280908427084c048431d8f4600da18dc34113a505fe60d817e862f287c55b8cae861b02e401b42cb97360a6637a8bdd043220c41a98a6b05960a62185c9d5148a1c9a017c66d000600ba181cddd13b634e44ec8dc916021bf410c8353053208e41278df11be6226c44a84230c460422154cbe113a2195415442e996020b4e37a821904720b4614c8352818b29ac36d8ddd13b2163c6a78d3907ce)) (q (ReplayFast.packedGroup 6 0x2cd408b8b8104fe0724123805b051e02bc26280df93ae0a9c1e6812d02060bdc27b8952819b05b408940cb96ce33f444f40c78b1e04e204ac9cf047e049c0638178804f177c2ee85270bb202fc18080bd003200dc44188811632243c26b89cf08ae31dc4ea823f075e30fc153858905ba0b7c12a8275024e069452a81788033006404c89d280432f340f4401993b600845e6829f16c603b456f803701fe02546bc802713aa273c30f8c5b19ce275c67e80cb19fa275c62d8ce700422f3414f8b6301da2b7c19f8b29006e02e407f8d7913aa273c30f8ddd1246372408580110726228c03f8b4f057e31640838911171632c400c8069042608ac36389d10cfa1c1200ccbcd053e03b456f810b169e041c5c580110726273c4918265003200dc3678087129e0a4c020847505022ac46a7803a8197032c01089cf0666274a065cc1b062e033401b80b9002227543cc892307560c9403f8b250195033606f8b4f019a274a06fcd3918b62f3414f8b6301da2b7c60d8a1f17162b9c01b89671b92042c07e86cf0cf606dc52581da81970d2414385ec812b009c00889d50042273c01b836703ae2234387804101721b6428f89d2804f025401b83af1492274c01389d7019600dc0eb8b028197274c28f89d7012a00dc0658b02804f00844e788dd004d032e1c88aac812b2d8c04a80df18b6032a04ac095006d037e0108bcd053e03b456f8c1b143e316c5c540cb9bba037c01b80cb0042273c0ae85df0bba220c59a415d93a600844e788dd13a600dc28f80b91559032e19281cf0396071c06582a513ad037e01089cf006e06240ae8d7903ea274c28f80de82bb259c0ae8c2e83eb35e40ebc021139e177c2ee8883166906264b3893500422f34076818918360c4a0c4c095006d05766e48d391a9e03f40108bcd053e03b456f833f05ae1acc05a8a4b139e042c00c815d1a72353c07e818914d60f1c41841899b92353c07e8021179a0a7c0768adf067e0b5c35980b51496273c08582650032004458082d30dee226c1df8211156215541278aa3112a306c0848b67031200844e78019077e15545518c1b04ca226c558842101fa2f3414f80ed15be0cfc16b86b3016a1d3c5858cfd17c618041194189969e196c57d8cfd16d50576674809117aa306c418824b14d62f7c1a28b0117c62d3c169874f0a6a0efa07cc3fd0615037e07f80b911ba28fa066c9cf02ba246a04cc011031229dc066409593ae02f4581402193a6275c0fa89db00e600dc07f83cd004203e43ac8095038100866a781f50042075c4ea8073013234e40fd8ce718362d8c670829d062a316c594896701fa09940088be11852287c5c58473016a080c5f080110042075c4ea8073013224840fd8c5b006e03fc043823f048a2d8c08581fd169e1b6415488b701be33f46bc802103ae339c07e8d4f1a7207d462d8b6319c2306c14e8c29143e2e2c5ea8831062a2ca423980b513aa29ac36d817684072f3c5ef8203148a074c67e88cf15ce35e46e48a4b03b605dc37d8a6b10a6205a101cbe1179e2f7c6a78d3901fa306c670829d062a316c5948c29143e2e2c23980b50022248401b823f02162d3c36c82a901be2f546bc8cfd106229ac36d817683fb00444ea879912420cf45228a610f7a0b3a0fdc03713b607d44e88b8d13ae1d641ee86570729026601b80ff010e075c4ea823f002201cc12281f507560c9455d8b2500822a42039c0b9006d008603489d113a61af43b380211a7201ca010c0210e921cea039c03703ea02f405c8b6300d230a45f08bb718b627444eb8c2f19ba2e2c04c828500e6008204cc0bd1af237246a780fd006e275c5818ce718b6002c5948473016a292c1948b4f012237740348be113a20a5c5b1810b04ca0ea449a8bd5106229ac580830305a634042108241013107d60088a590e3e10944e9403b97f600ea0f9c069078227420edcd391a9e24d441681da81a3034432288eb03ee12420eec6c503ba224a0edc89f106229ac181407987ba01e412841d7806e00fc11f83af0699070e62d8c1b13a60e3441388c915c9070632b8b8d04a106f66678c8c836f2f5409c41a79a9e02c20d1c249033b2ce40db81088333227c5b3815504ed029e5f1827a814b029405381788327344c3e5820283070c3466a4181970e2e020bdc4c7146105de6e48ddd06062c0444f82d308420d6a0b7c09b0491018e0318b7882bf20b405a883106a20b4c5808bff064e355a098c9d50a9e00dc00880b90fe624a43df82430e861d4445a84d7136a20542ee8223034d04664ea87bf10d2004208acc1b0366274a024c473184a227c0e181db0091038e4e781270301037e3df83d08077227c01d40d9848a3032005c06917c2002a06bc479043d033e4ec825b07b21e4c31240c383220b62058c1f3041e163c13740ab805635e204ccbcf06ae274a038cbcd139e07a42c180988093292c0384011802201244e781fb13a6276401b80ab0f7a1f0c008818904f206743f38b24815727644ea8037077600440558cbf0092273c0fd82bf06022bcc4eb40ab802206241a989d28153275c1838b3a81372f5c26d87ee8117063c30640179246177c2ee8a510f8e0b3a008c011013600dc05c8017170e274a00bc9d900920044192809d0136131c01b808d0756022c4e78923121e03c446089c913a6147c3b38b41002d) (ReplayFast.packedGroup 6 0x24840098337179e14e45a78301017a306c33d8ae516c60a7c14e833f19ce07a450f86af139e006452e8dc90f7e23640208ddd13a22f8408a8cfd18f62b9c6a781a70b1e01cc4388c5b1a72025c0aa80cb1062355c1a88bff058e2c0403b82d316720abc4454013800e27543df89210026276c00a847113ad005600389d502321efc0068011124203c432f8151002a00dc0b688d90082276c00c89d700b20c642d182fb06f2274c52286b0802b05b449080f1003200443d5828d13ae016435d401393a2294426689d2801b001c4ea85df0bba1c02003c301017a306c00c8011006e274c4eb8cfd0b26004c00a89d117c20c844ed8ddd1b92007400385d90bbe177400b8b4f16c61c044e78bcf0d3622dc48981e519d210a46398a1f036634e45738bdd018e0034674803712262d8c4eb859319fa004400d884d1116093444f8b6707460d441698b0118b6212c049400d879a0482003c01513a2274c4b8801d13b6004c4eb8019001a001c008400d879a0482003c7f300220c0405e8c1b002a2f8419089d1000e1a6c62d831713ae164c01b89d30a3e034c36b80231a7233f450f8b8b167e33a45738bdd018e22144488b4f0032006c445897d109a37245b188b712260aa46178afd113e2bec5b386130746024c1a883c30471001e00a89d1170224f449d8301017a00dc4e9851f003a276c009800d003200440b680cd0f3a0ebc4378877099a034c51986d70046009c0478513042e00d4264898908ee2afc61b8007139e008401f83ad04ba02543988453034217044cd4035806e0c0405e801513a2274c28f816d0026276c00c801d019a1e7406986d7004621dc4378027011e144c10b8d3918b6306c5f083210d36287c5c58317146625f4426826711162e0449e893b1b9237744eb859319fa00444a887770f2233a44ad8ae717ba031c6a7858f07b6216c4188b63122603cc55f8351185e2d3c4e78bcf05a60d3c15080931601009e01b8301017a00544e889d30a3e05b400989db00320074066879d01a61b5c0118d3918b6306c5f083210d36287c5c58317099a21dc1d7897d04ce222c6e48ddd13ae164c67e8011015e05ac2648a511a9e163c05a8b63017230bc3eb893502aa20c41a882d316022ffc6ab8b670676227c57d8ce9059a07645a1803f019d008e263846c8043273c0b689db019a1e740938037007e147c0088a5108ae02940bc80c908120a3432c895a803b0a9c4eb4015860200544ed800d13ae274c01b801d002e273c05b81c0803b275c4ed800d060200dc01089d7054e00544e9801d13a600543b383011682276c00480110fe6275c02c8013001a006401b825d0f921cc45c083cd0d2624ec1798c7f161e09fc146826704a2151c4d18027031622bc02280f5132a197200ec01d099a274a010c9cf171a02dc1558251079a2c3a00ec085059d00564ed801500ae2c64460892301e227246ee805106023724011829b017a306c5f189d3003a008450f8bcd057a004c0068cfd13ae0064008803716c60f345ef8d4f015231fc587858f1116213412889f3185e1bec0bf825d006a316c46e8a3303860d8c65887c10a122fec5b58d3902bd015e44189d300ae275c02c87c713a61f2441380150026230c273873300221fcc4eb8879079a223c37c4057952616e400887f30b1e353c5f1801d179a2d8c5ef8037060202f400a89d30a3e1f1c3e4882713ae33f43df842919d201446e4829b1836008450f800d0b2600645498375035e0acc4d986b9169e05fc1268ae705fe227c0c8883106a2015c088861280af353c6e485930356355c1bd822100ee0a9445d40518602372414d80bd18362f8c4e9801d0042287c5e680150026275c2c98cfd0032004413081c700a21efc3e387c9174a2a4c214882702a20dd428f89b30d722d8c02c8bdf18b61ccc0888d4f0df605fc1a18259043a2dac1a086130b1e16e417f809f106206ac15983511aae07b41bd84c700ee0882028c011002a0c044eb858f04c22c6446089c91a9e377405e81c71b92008c14d8c1b17c6274c00e8021143e2f340098cfd003200dc5b1891300b20f345ef8c5b11ba28cc11680a918fe2e2c18b8b4f036a222c091867b012e15b46178bfb16d6057c69c84c703c5009e4eb83cd155e31fc1468267164d008e15389d6803b00344eb8301003a0aac5c689da803b275c0068037003a276c05b8251079a2c3a00ec0370032004c00e80270e5205640958196803b275c00e802300b2004c00c828f13b500564e78301002a2e344ed4015806e273c009800d13ae00641558015001a0c0401b89cf047e038c0ad81c113b500561c3802700a2015c3df801505c9015e18089d7001a004c1558051055600dc3ac82e707ba0944215826a80a3275c136805701dd009e01f89d700a2040412a4015875e00da009c24713ae274c0c089d108e2276a006c9d713a60034123818113a211c44ed400d804e273c01b83af060202f4040803f017608fc07083ad002a003400980790396275c15383cd01ca039c06f8271098202ba013c0370176275c15383af060202f404081cb04be004c00689d300322374013851f13b6036c0c7805f01fa00dc05d89d30602275c0e580270a3e02041d788dd031e036c13e825f13b6248c00a800d002601e400c87c915262e1c5c2863313a2091c306805919f2150c073813a81fb)))) (q (q (q (ReplayFast.packedGroup 6 0xdc09f88fd003e06c419a401f806e274c00186f1000235e401a858f007e34e46a7802717c2002460d836d18b60c8461786ed188e23dc5c5836313ae32c405a8cfd09f637744ca899d0ece273c5e685c3004205544188a6b0702160c57e8afb067604245be86fd00fa19b433286130e761d443a185bb1672329c67340018002034a009cddd1602353c6ab858f0212081410a802f00f900260048037017a13ec4eb82bb0afe0c341cb82c300a100261e689d68007276c4eb803f1a7200d42c7802717c2353c4e98767185e001462d80371bba2d8c4898ce1185209a418d8d0b17160d8c00189d519d202440ef8593160611cc60d89cf179a1edc05a82cd077a170c4238afb17aa0c244188d5704520e04004801f111633f430986f500ee2df410c836511ba2d3a004c037160600041d780b9000a0ee412a8087044e1cda001c4fb13ae0aec02289cf125200d41e6803701720c1401e803f004e274c002804d009e01144e789d3000604dc09e8143059d000e001897d183600dc00289d70576009c01a846309f602e41e6803d008a273c494804d060a2d8c01f89d30ece004c5818001170e0024266881510361cdc069806b0ea22afc35189171276149c316864f16861bbc02d8052802700d42c78d4f007e34e462d8027179a273c1de8be104d230a46858b8b185e0b3457d83c71062007c670831b06c61acc05a84fb07c2275c15d8463079a00dc05c8305007a244c6ee89d30ece339c1848d5717fe0e040398147149a2e6c1ec85b712ba214414682b500aa004c204813f025e07340e2863707ba106c023404f8d7a0d540fc84308027273c2e18bcd18b6108c6e48df305221bd45a78215069e01da001c0350b1e00fc69c8d4f18b6009c5f08b6304d230a46858b8b185e01145e689cf18360ef41668037000a275c15d84fb01720f3401e8929009a244c6ee89d307722f5c001804f0c8e13ec1e682bb006e02e4182803d148e004c57087bd0f8606fc4ad401389f60f3415d803701720c1401e88590f2612fc2648a47011e05342318929002622a41058517124e16e437782fd00aa0a2c5bc81eb030a08343d5404f93ee2bec1e38831009e0f3401b80b90576118c581800111ba048428f8aac809f339c02b80730612024a001c037000a0ee401a803f004e273c4eb82bb08c613ec05c83cd007a24a4026830513a61d9c02e83ff0b6e013c07d807504aa28d40c38087127624f448486a10d3e22e400184cf0f26004c3f1847680bb0ee44e783cd01720aec4e987670b0218dc36b86d30da22b840018851109e219414682b500ba028451a8255046a1a844838265010e096c3d8851714a61e4c3cf851f12021f82039c0350b1e353c01f8d3918b6009c1de8be104d230a46858b8b078e20c46178ce106360d8c35980b50702170c4e98ce70612355c02b866500ee2df437e82190cda35e446e8cfd0cdd015e6738cfd1671004e31087e1075e004a001c9cf10ba21641ec88b9000620bc2aa82550faa14940438caa809b273c4e987670296053c1338645140a22f434e83b9127624f402d80a101f60a341ff884f0c6e215c42d81f7157e1692022c03509f6275c1e682bb006e02e41828c2f16c6338418d8c5b004e2f841348c291a162e2c1b1803d1226118c01f8d390b1e353c002802b015608fc160801d03be15fc03f82c904c206c4092820919ce011409f8473016a33f4573805118361f5c4168831009a1c844298935018a2bec57e83d517be2d3c08e8bce809b1e6401e89d3009a0ffc2dc804f15c2095453e8c00809b16043698ae10f6a0132028c9d30e220892026c62111520f64600825b10ca189c2648265011e02bc18c404587c213ec228892910422b544e7403f86c2275a01ac9d706c22762013c9d7006a009c4eb403586c22762013c037001e273c3ac814908d20aec05c8059083e0f3400e8b7b05921dec08f818d07f5008660d8c2f13a6316c038401d806e028c20f40159426060a002c4fb006e275c15d801513aa00141928331065e27643cc80b9079a0c1400e40178372005a00ec9d7079a275415d89db08c60a24490831105fa0ae402d830f0236188420489090ac5005e0d48024800b001401b841f13ad005600280371606275a002c0370056273c19c8bab002a001402d89d705760f34188400593a2274c3b389db07c200ac4e78015006e0ce40008005002e1174087813f0c9a22e400e89d3006e000409b814312b5007600e816317ce275200ec01d02820dd200ec9db07c2005422e84fb03760e141bf80ad006e0ce43f9801d07c2071c03284c90a4e2f9c0b0401d87ba12e4188401793a2274c3b3802b139e001400b86d10c8e0734402401793a2005c09a814112b5005e01589cf002e058c5f389d4802f094c4eb8be705760a241e689d505fa223449484e10f1a0c3c310401593ae118c4ed40138082155c06e400d98360d6c04140078022001c4ea87bf124223640068015006e0c0411f801304ce003400389d5124200443df88d900821e6444681ad13b60464601822308161fcc03583d9167e08f44e98073146603ac4388c010336067c23b837d0ec6106c3994015939e274c0988a328027001c4ea892100221efc4ed888d0f32046400c8013066e2e044e78247002a00dc4eb8319079a01640268c4305e9005601b89130022001c4ea888d0f32) (ReplayFast.packedGroup 6 0x2b8c69c8b6315ca001403489910c9e005c162400585de316c673869506362ca42398d4f000200442c780b515ce27546ee89d7000e35e460d87dd012e196c418889f000a026c084897d0aed00d6000800713ae0f3401b8ae31a72353c008858f19fa316c673800b185e274c5228b4f0d2a0c6c59486b5016a244c2e186d308ba1d9c2dc81e11bba35e40188adf1a162e2c5738bdd106200140848b67113e05f45e6803500f6306a016ca4b0065007600089d512422452009c00113aa00443fc800c801f00044ea80110ff2003649085bd11862ee2002c001000e35e4535838116fa372444a80048017316c673800f00162ca400e8b8b08e63724006400b862a002c60d400d93aa353c00080110b1e33f46738c5b003a2e2c573800d005a34e40038d79016a292c0094033800237744eb80071af200644d982ca802700046ee8d4f0022163c69c8033006e00f40188b4f0026274a01ec03713aa000430f8c5b007a2754000801113a603dc52281d2807b2d3c0be8bcd179e00d460d8a4313a500d601b823f169e2d8c4eb83cd0172244c000801113aa1e6449089db18b602244e9865517c211c402c8759038230bc12f80810fae0b3c49a87c30c5625f41f485a301b100ce00080071af20064426842114ba0a62016c92113b600dc19284c7005a0684592840a805b275c0008007006e072c0e38c8c801b33f46738c5b003a2e2c57380010022163c6a789db000e35e417f8a4b003e009c00689d5000233f462d801d171600b40038d790022163c6a78ce715ce0bfc525801f004e0c943cc892113b600cc4c8809d0f0200d4205873103ba2dba01ac4c70002275c00380370342072c0e38c8c806733f462d801d171600040038d790022163c6a78ce715ce0bfc525801f004e131c4eb8037006633f462d801d171600ac4b480370002001c6bc80110b1e353c6738ae705fe292c00f8027011a13c427b800f005a1a5419f8b29064a0eac4ea892113b6275c00c83ed063a128c51b843f07360f1401a888b083208ec02f403598360004008858f1a9e37744ed8ce713ae001c6bc801918b600dc024803b15f6344452e82eb00460e2411f8133018100ce0d081cb038e3232015c001000e35e46a78ce7003e377400c89b3005500b667e8c5b003a2e2c00080071af200442c78d4f19ce2b9c17f8a4b003e009c192803713aa24844ed84c716ba0684592840a80572ac401d402799ce227c6a7800113aa37740038d791a720dcc4f780011bba275c0038d7905a600146f88df311362254459809a804300444ea88a3026e018200fc0011a9e27546ee8ce713ae001c6bc80190296226c5cd803a803b003c00e89d30026342a00ec9d3169e00dc0188767006e287c60d822f179e2d8c48981068027000400889d5114607f45e78b6301d9003e34a836b053a05c45f0400d93ae00040038037064a0cb414287950375002615f816705a20e6a002c6fd049e0842001c35b033100064eb800113a2000c002800f139e2e344ed400580022744001800f139e00740158bab139d000e4ec836113ad000661789d309f6316c01b87671a9e275c15d802717c200d42c7803f1a72000c22e899d132a276c6ee83e10012306c0dd836d06420b0c1868cfd003e000436b86d30da21ba40328c471b92132426288f717160d8c65880b5000a273c5e685c3053e32543eb893502aa20c41a8800d0b260ac400989d30006276c1f084fb08ba00240dd89d7006e000436b8c2f004e00d401f82c319fa1b4c3748c4700ca13243b3899d132a0c3400f86d1098a00142c78d391a9e2f8460d836d18b60c8447b8b8b06c632c405a8dc9179a0a7c4e785c3192a1f5c49a815510620d4400682b1194e22340ca8a74802733a444f8b671aae08a458086fd00420dfc46e851f0ed22ab40168afb1116184c0094021994e00da009c077042900362c78d4f18b62f8460d832111ee2e2c69c8bcd053e273c2e18c950fae24d40aa88311b9237744ea8ce70f321da42c18afb001a08a458086fd002635e44468a8902c1001627d81d1065e0cc416182bb07c200dc0158ad500da2fd456b882113aa11442248ae1000a24ec4838377080a0f2c58f8532800b114416182bb006e18b40f388d100fd00064e980031bba13ec4ed83e108ba00240dd832f13ae0cc40108dc9006e00046bc80350b1e00fc69c8d4f18b6009c5f08c1b0642001401b8035004213ec4e9800313b60f8422e81bb065e275c1988bf500da27543b3801f092226544ce80270e760804333862d1276242429980e8800b2f3c14f858308820c5c05a8a4b19fa30bc3eb806d19ce001420a8b8b15ce20b44188a6b16021bf44ea892117ea1d9c00f8491058626544ce873b04021fec44f80c5006627544e9893b120e242429980d1080a1ed431083d908ee1f8c2338512806718b4275888700b605cc019853f07ba0b2410a82090135008601b89d3000235e43b3801f0922275c01380350006002467e84fb17c2306c1908ddd132a267401f8d390b1e353c617800518b6273c5e685c3053e160c64a841515fa0d6c18b8b8b02aa02d44188a6b070200844ea8ce7001a04245be86fd00fa19b43328767005e2d6c5f0876718b61cec10085bb18662ce2017c7510e7500864e989d70006117401b84fb13b60f840c281ba803f000c4ed83e109f611740dd833113ae)) (q (ReplayFast.packedGroup 6 0xdc00589d3185e1d9c67e8005127a24ec001813500422d3c34a831b165200540188adf1a162e2c5738cb1003a316c673800113aa002c6178003026a00845a7869506362ca401b8005002a00c456f8d0b171632c4004893b127a33f44e987671a9e37740038d790032004401288a1113a0034195800f126a1cec5c982430ce2222c6e4803a804b00540008003026a04dc4e98767002201bc0a98732803b273c5e682130b8600bc19e8c1b113a00340be8ae515fa0cac058889f15f6005e06181a2802b00dc00483ab0002000c09a802113aa1f0c09b8011011a005400089d5185e274c35e8c1b006e000c09a8021169e00c43eb8005127624f40088c5b1142227460f8c5b19ce00044ea89db001630bc001813500421a5418d8b2913a61af460d829d000a24ec49e80111142227419588f7171632c467e8ae7001220a440f84d909a61b5c0e784f1002600dc04684c70756163c6a78ddd000e35e400c889f05fe030c124810903562ce457d8017048608fc28f876902a61a0c4b6401783e207b409480171b9200ec015888b0b6e1c9406a85ce802f273c3b4854f0d06010a00ac72300de273c020823f08d5004e0008019006e2974513823b004500260008003026a00845a78695000a24ec49e8cfd13aa30bc4e980110b1e353c67380071af2316c01b8d390012228444e832b002a1af460d829d006223dc3eb8317171624d405a8ae717aa20c453583810025005600080051276275400589d3127a004400488a1113a0cac69c8c5b19ce30bc001813500422d3c34a831b165233f43b3858f1a9e275c0038d79006e00c456f8d0b17162b9c65880b5001a2f744188a6b0702003c49a889f0605003e617845d0002006401b87d7183601a40fc821317c2161445b8b52801b0004008889d1142276c4e989d700322e6c10d83c8801334e46a780010022163c62d8ce713aa002c6178003026a00845a7869506362ca43e18723179e07a456f8d0b171632c405a8cfd15ce273c4e9845d1bba001c6bc803716c62b9448982ef001a244c5b189d30ece30bc004400d8212003c35e87dd0019003e0008003002204d409b806f02a6274c3b38732801b20c4124400980121af43dc807a800700044ea89d30006187c41340099836043404b889f07420cea001c0090002001449d893d19fa275400589d30ece30bc22e80110b1e377467389d7000e35e400c8c5b006e187c5c480b9169e0a1434a8d390006004408289911566035c0f9400398360a74001869518360a7469c8cfd13a61d9c61780010022163c6a78c5b006e16e40f0858116c600c4345891306960f54685831717c20aa41a380b5116e0032001c2cf04a6273c5e7864715ca19ec0f481cd1b922f9418b89b3173616145c5800280130004002893b127a275400589d30ece30bc22e80110f32248467389d7000e316c01b8a490d2a120c24a861f12b62e2418d8827017e2d3c594873b0486003c09e825f0b7206fc0f085810c7e2d8c018868b0cf208041e68adf1a162f845c588b708e6005408280090e2a0b544d6401599fa339c5738be1006e244c5a7800113aa00442c78d4f1242275c0038c5b05520bfc00a8ce7113e353c00089d51bba275c0038d79006e04a415181ed0462023469c837302dd005600683ab037a0234045400f93aa000430f800b13a62e245a78827092a1a5467e8767185e11746a78ddd19ce001c6bc801918b600dc16781f304a6273c5e78c1b1792191c0338ae50cf607a414e8317039a04a45b18be51b9226cc0bd891301122e2c0ff400d99ce227c6a780011bba275c0038d790022316c69c8373049204240b28bcd0761001600089d50016274c3b3845d00221e6449089d7000e00dc002800f1492187c488800d057e1f0c36985b90ff2256c0f081bf164a01fc1da8a4702d21402007c0050002275400589d30ece117400887991242275c003803701720f345718017001e264435e87b90f5a0b145708b80801f000400389d7079a00dc5718d3919fa30bc008858f1a9e339c6bc8c5b1836003c09a8021169e00c434a8adf1a160c5c3eb8b8b016a2b9c416883114d60e04009400f800a00044ea8015001e00044ea801112421e6401b80b913ae0f3400b800113aa002c4e98827000e275c1e6803715c602e43b3845d00221e64490801d05e215bc2b984e505f215c42f3802d0b7229140f083d9109e0c7c1058a4d004a00d4176402d8f32094c2f18bc9114617cc27f401d92b6274a00bc9d50de605a415f8304802b050c0a08174800b00044ea80050019004e69c80010022163c6a789d519ce275c0038d7918b637240ed896900650016000801d002633f44ea800b13a61d9c61780110b1e1e644908ddd19ce275c0038d790032316c01b86d3148a2d3c34a831b1652001452484950e661cec48881bf04860afc018836900fe2b7c6858d39076a01442d68b8b0326189c52388d308e621743558dc91be600f40cc4005800200444ea800b13a629145a7869508ba1b4c3b385b903c233f461787991242275c0038c5b006e0014000801d00262e04000801113aa274c5228b4f0d2a04d44608cfd0b1e353c3cc8ce713ae001c6bc8c5b006e0afc3ef801512b60ccc19281bf0062306c69c83cd15be342c18b8305171602d43138ae710ba37240164005939e2f3c0f48adf1a162e2c48980b9079a) (ReplayFast.packedGroup 4 0xffc0f787a71b9200640068a5d0756316c14d8c1b13a6002450f8b8b062e353c6ee8ce7000e35e400f802b007605140a6872511161ab401c805f0c3a0382006c03700d208fc4eb8759011a131c4ed84710266008c22d80628017316c001829b13a201a460d8009143e2e2c6e48d3913a6000c4e880691836316c67382bd16520004008858f1a9e27540038d7908e62b9c05a8a4b0066052c43f8027126a029c3eb8c2e80132f8c13d400593a6316c001829b13a201a460d8be3000209ec50f8b8b19ce00144e78899179e160c1ad8c25057a2ca423980110b1e353c6ee80071af200646e48cfd113e0bfc015887f185e00a457d8341009220c44458249141a0672002c0010022275449087c30a9e1f4c01b862b18b6339c00182bd16520a6c4e8806918362f8c09a8021169e09ec50f8b8b08e609744eb89db08e2163c6a7840b01722d8c45b8cfd12260f3405980590cae025c573804b16f2227c17f8009011a00144b9817b024e168a004cc5b00060a6c4e880691836287c5c58ce715ce0004008858f1a9e27544eb80071af234e4416883114d60e040bb400580062744034800113b6072462d829b18362f8c13d8a1f1716339c5738d4f1bba001c6bc8011064a0e644cb8013002d000e6a78001002227543cc89211bba339c0038d7918b6))) (q (q (ReplayFast.packedGroup 3 0xaf4594858f1a9e37740038d790f823724024400d8002006452e8ce7000627440348c1b000200444e9800918b62f8c0028bcd0016160c1ad889f0536287c5c58ae71a9e030c2c7831705fe37740038d7904921f040ce400b939e27543cc80f8800b000c4e889db0cae000400889d50f32000c4e9800913a201a460d800b098e30bc3eb89db006e08fc4eb8759171a02340028921000e316c5bc87a704a207b412f81290a4e20940068935047e02341d581d516c206b415f83cd0b0d003600580010022275449089db000627443cc8005006e275c3ac8b8d04a2097c2938069011a08fc2638b7903da04a4473882b00f2) (ReplayFast.packedGroup 2 0x1092001ca770003000401b89d70006001c581400399fa000c4e8806918360a6c5f18d4f0002377467380071af2006462d89d30012287c18b8b8b000a213444c842114ba372401d8c2f00e100160008019001a006c445800313a201a460d801113a6002462d8be3000a2f34005858306b60a6c50f8b8b19ce)) (q (ReplayFast.packedGroup 1 0x14006800b000e0dc44eb400393a6001400180088003274c0008098801f0004180400d800209e2005c00102ad00260008684800f000465f40058002) (ReplayFast.packedGroup 0 0x37001e000c4ec800113a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086000804000080004004000000000000010084000000460000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086000804000080004004000000000000010084000000460000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086000804000080004004000000000000010084000000460000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 58, 86, 91, 100, 158, 170, 187, 206, 215, 229, 230, 235, 250] 0x400086000804000080004004000000000000010084000000460000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)

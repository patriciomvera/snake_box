import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbf57723a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf75e725a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdcdb2362)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10e615266)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x102145) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1422744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12b826)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63bc768eb)) (.fork (leaf 0x18628c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12f8ae)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2043e)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd259d338)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04406)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f879) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x110e1a432)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba56d236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1a224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1341680d)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1005f925e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe5dc4250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1368bc)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc758e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762744d88b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe9dcc252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x122894)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf95eb25a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdf5b724c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10fe18268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a844))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb8569236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf15db256)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d264)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63bc758ab)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc8589310)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xff5f725e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622b45582d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeddd4254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10760740c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10a163) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12781e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c436)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf55e3258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023c4778d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d239434865)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce31c53867)) (.fork (leaf 0x104a07) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf85e925a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12681c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x134838)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239462865)) (.fork (leaf 0x1021e43a859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1422744681d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf05d9256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x124818)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xba16c2684b)) (.fork (leaf 0x1101a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63b47586b)) (.fork (leaf 0x15224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfedf625e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe35bf37c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1121ab) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x114621440)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x112a23)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xecdd2254)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106e06262)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x20220430841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe0dba24c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11161b434)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbc5712e0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf45e1258)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdb5af24a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10ce12266)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde13c1780f)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5388)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2b45282d) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11762726c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d639471863)) (.fork (leaf 0xf21dc39857) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeadce252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd159b244)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x105603262)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x11e88c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x5a034)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb956b236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf25dd256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e264)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x120890)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xffdf825e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x128820)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45588d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x115623444)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2844e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd55a3246)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1328b4)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239454869)) (.fork (leaf 0x14624c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xfcdf23e2)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe25bd24e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12d82a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdc5b1360)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10de14266)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1025fd3f8)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe75c738c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x118e2a26c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129822)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff260)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbfd782ee)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf7de825a)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdd5b324a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x154878))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2844e88d) (leaf 0x148860))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd65a5348)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13224444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc758723e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xfe5f525e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10f1ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x11462126a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x106605262)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2022043c871) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11161b268)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbbd702de)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf3de0258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c678af)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12581a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe65c5250)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da394668c5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xea5cd252)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd0d9a244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b452825) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1318b2)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12e82c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110619268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8d6a236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf1ddc256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10a60d418)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120810)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe45c1380)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744d81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xee5d5254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132834)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239464869)) (.fork (leaf 0x18622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x160eba572))) (.fork (.fork (leaf 0x10c163) (leaf 0xfcdf225c)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144858))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12789e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1358ba)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbdd742e6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf5de4258)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1025fd260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11862926c)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d432855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x122814)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d875) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf8dea25a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdedb624c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1348b8)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da39452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb7d68236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ba2844e81d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xf0dda256)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x124898)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1111a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x109e0c416)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfedf63ea)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc037e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2b3))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d88d) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xed5d3254)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x107607262)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12622c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x103163) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744a815) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba372)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645488))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf4de2258)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdbdb024a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xeb5cf252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x140850))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105e04262)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10914b) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x6d05a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb9d6c236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de3ac678af)) (.fork (leaf 0x16224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc9d8c240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1288a0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13683c)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd5da4246)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x150870))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x18624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12f82e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe2dbe24e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x113e2026a)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12d8aa)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14426)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x102dfe260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe7dc8250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13783e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x256a278c53113b214ba277c2fd129d13b63b889f90edd135e3f782790601130637f88f1105d12fe1c689a3071d12f64878670884f0c9c21344bb8572122c3838776896f252c07883d902a112d6488867089670bc42bf85768963061c0bf818504e6244c33880010b3a0a4a257c94b0b36186a256c2f10afe17242bb44a989521b82255c2db05ae0aaa208c2d908220b2a0aac155129512a634684a78d16122a252c77313ee1dda247c81910360a4a245c7810ef60ae2092c185024a06f223cc73511521dba23bc4870f021d4a23ac33f07f511c63e7847088e70a5414b827288e31f4415c446f8182030c155446d8f321e74149446b850e0a0c1394469929e08fc21644679bca37d21f9c3f3184d11961f98c2488c70fcc611446187e6308222fc3f3183d0d8e1b18b3a88bb0d8c59c445b86c62cda22cc3631669115e1b18b3287070e0c596445587062caa229c383165111461c18b26889b0e0c592439387262c3a224c3931619111e1c98b0a88870e4c584444187262c1a21fc00b15fd0ed61da8aae887b0ed4556443b876a2aaa21cc3b515510e061c08a8e873f0e7c53f4437873e29f21d1c3a314e10dce1d18a6e86db29841b6837314a510d61b68a4e886725142d1443191ea135432d4331928e021c19880b2885f1e8c4a7832505f110b618482fa8857252c31289cd0c4510a61478272884b15842b1895a881f1bf4426872280b3016413943f5816e251a1f9cc1b000230721f5cb110b162c4a1f3c67d0cfe1a0434182b90f2a1e5c4ad415182a2252a1f2c9470166008c05c43e3903a207c14943bb950e2a241d5c4d712990e4e58182f116090e0e5908b2301e71684079894a86ff2c444c38b1286e32cf459f811486c72cbc17a8b3086772bbc57689811589002e559800b075e0ed4574833b153e2abc55f800b076a0e04574833b15d62b445698ac515762ab41dd8a9c86772b6c56c8a9512fa2a5a005c3e307ca0ed455883af15460eac549839f150a0e4c1b1837106fe0e0c19d800b1be637c450a400b8016288a19dc33b14610e0e1c18a3a86ff0dfc524437186e229621b1c36314d10e4e1c98a7687cb2acc56143e3876a0ebc1c08ad515ae2b145598abf155e2a841ddca8f150e25e4544436d86da28f415f8a3e86db0db452043b5954a0bcc55343af87020eac5484381875e0ed41c0837306da298c5328a5d14a2294c5268a41017e28fa1dac3a314e50ebe1cf8a8087570eac1d1839314e90eae1cf8a82874729ac0018a6c873f29e41608a7a87270d8c1c08a6686c70dc41b18a5686e30dfc1b88a4686ff0e0c1bf8a3887070e0c1c98df11bde284a1c9c00b14410e0e19d8a2e87030d8c1b98a5486c70dc41b18a4486e30dfc1b88a3686ff0dfc1c08def1bda28421c0c00b143d0dfe19d8a2c86e70d8c1b68a4286c70dc41b18a3486e30dc41b98ded1bd6283a1b9c00b14390dc619d8a2a86db0d8c519836d06e237a46f38a0a86e3002c50c436d8676289a1b1c36306da37ac6f48a0c86db002c50d436394520cee4a18a24801724fc50b4009801227040054339801226fc0054327801226f4005431f801226ec00542f7801226d40054007801226740054005800a25ac00342f5800a25a400342f3800a259c0034003800a259400340018002258c00142f18002258400142c18002257c00142bf8002257400142b9928a25044ab42ab928624fc4aa4293928225144a94273927e250c4a842719276002a137c939001509ae49a800a84d324cc005425d9262002a12dc91d0015094648d800a846f24640054235917e002a119c8bd0015088e45d800a844322e4005421f8ff2002a108c721000d083e38e8006841b1c6c00342098e32001a103c717000d081638a800684071bac00142018dd2000a0ffc6e7000507f6372800283f71b8c00141eb8dbe002a0ebc6dd0015075636d800a837716ec00341b98b6e001a0dbc5b5000d06c62d98006835f16c400341ab8b5e001a0d4c5ad000d06862d58006833f16a400341978aea000a0c9c573000506462b88002831f13f4003418389f6001a0c0c4f7000d05ce27a800682d713cc003413d89e2001a093c4ef000d048e276800681ff130400140fd897e000a07dc4b7000d03e625a800681ef12cc00340f58962001a073c4ad000d036e255800681b312a400340d7894e001a06ac4790005034e23b8002819f11d400140c988e6000a063c471000502fe2378002816b001c23680048163001c2358004815f001c2348004815b001c23380048157001c2328004814f001c23180048137000c23080008133000c22f8000812f000c22e8000812b000c22d80008127000c22c80008123000c22b8000811f0024229800a811b0024228800a81171124004407787ca002203ac3e3001101ae11b800480cf08cc0024065840e0002031c203000101860ff800080bf07ec004405d81f2001202dc0db0001016606c800080af0354000404f81a60002023c099000900e604a8004806b024c002403381220012018c08f000900be033800080570194000402980be0012013c05d0009009602c80048047015c00240218056000200fc027000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e0028017000d004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x188e311894a8ddb0004376431f863e230248dc327123d1c8e002872288970ce422543038606253a180c301129d246617f894e922f0bcc27f443381e610ca105c001041512e600184b892130bc406e45bd85ea16f2481c2c100d100b615f802c82af055c4a54239800a08e20a9c153129515de178857692030ce449b46518ca22532059c0b3128d152e2a5894689870b04261454f8a9e251a2a2c545128d15362a689468a8f151c4a345498a92251a227c009089d111e33f867888770bc42cc85768747111c21d8af706762bb45778af90ab22b6c56f8ac915660e8a21dc43b120210ec55983a315962ad421c87a9077610dc1b987f9086a292c4b78a4c92032b145648ab30745184666d861119b923de48786a48c5b2dd43168b76856709e425582b291db002422740b98172251a469c7df0fc6256a440c88113f621e23fcc7f914bd1ee63dc8db8919b1ee46db443b88762b921ddc3bb15151ea63d48a989193253426988be8c3b18744a548bf929a1a0432a488d910e2234293426d991e09b464848bd978a1a145e348bb891a1d5245cc63b02f20ae400282aa916330040f78bfe91372f4c5e2899b178d22566478783192121f604480850ce10be617c894e8943219c43588e080ab0154250894690a322443a048458956210e13c8309056120fe14482fe907b122c3b582b882b305644a5483b91de23b44ad482984f20bfa40dc2ff134a0be240bc4e909691b5639784830e9d173e2e485cf052507be0f786d5128d20560e781be901b061c0c282728ff713a42a2468b9296167c30d447b8bba177c149443f87ba1a2a1d7c2bf08f5099e2ec85d30525098e4a7826704c60be21c9c727111e1d5a1c1c94d0cb2278c32a4381929a23cc1bfc5830ca10d8e02d806504e50b662cb867f0ce502f64a383f512f602f216ac2d905aa2562005c37f0ff60d8c1c1839f163e0e4c0058ab307022aec21f833b1599002e21f833b075e2b44573800b16011fee1b88b4886ff2d745ad87fb06fe2d323fdc39f1636115422e844986e22d1a1cfc4490ff610ec573839f075e2b4a3fdcafd08762b8c56c8adb15f62bbc4c18aec88770e7c5678ab307470db455b439f86da0e0455e436d88761fec406839f07461fe41b6480d87762a323fdc7a915351fe63fc894714b6128452e47f994b6015452e47e5981a001c60747db9896001462647d798b21cac62d47cf8f9e251c68b83351a291f3e68a87f71a2d1f0e6c588991b191ee66da86691b6510f66ea83391bad0ed66ee80091bbd0ebe1c08ac1076a1ea41d78a9e870310f43dc83bb07011ee63d48a9c8f6f30fc1188c3c8f6b253447985890ca11ec6074815d02b11eb64a58161009205523d4ca9501122a5a3d1caed15de15ac2b382b88f17322464d8c9d191e324464189ab18f512f62cf86cb09791dc615c82f305551db647988e68ed71bec3ab47658fd21f944ad47618d0219fc2454213800208f4109474d8f1a256a3a5c76f0ef2125438f82b90f0e256a3a4c21105711d163bc87730412125415c471f8f0a1c7a35ec8a5111621fa109c2130415195e4a68589129a23cc35e86568e8322044fe887a8e6f133c32d47358cae2532390c5890cad1c7e3c582b88e3b201c38dc89110fd1c66281847f08f51c5e3d084cb09851c564a3865f0e27140428182928dd71c9c447887e8dd3251c26e8547030619d2257c94b115e12bc374870d0dcd1ba6251876e8dcf12bc14946e58e6a0bea371c94d11ea194a36fcd69074235aa36ec94d0352067c329418f9296187c0d080fb057105ae4a3816b031e151a346c68f0d1a13ca327c64f12991b6e4a68657139e194a0d0c94b0c36068430f468f8d1e1a4c24546d992961b442cc861a8d8b252c4a386d10c3614a42ca84dd05711b0e03f82aa8d4b237c4ff88e688530a2c214469990f627b44414067858e019c166468b845e0e1a344c80910160a4a337c94b033e06bc30e46699202253232fc9470a9218fc324c5530571128e39887330525015625180551295191e1cc839b0555190e3fb89468c7f251c2a481270a890d16202834507f518f66b488511ad5186e30d894a8c53079c08281c08c4b08a41cc838b872226241c546218c8a19044ad461589160ae437787548c2736ec2108dbc8c231f6c3eb82b88c1b122c3a946058e5a1d3a301cb7b171d180626e86748bff272c2a740bb8176251a2fec6d109c6150a293c9050a4d17ee4a5815b131205522f9c5810aed147e289851f0a9117b66cf831f1b41179e4cb81be89fb078427e45c599b60b7466e44eb920a242c27942fd929e0bf44d782f88113022427589468b8332c466145bb8b8622bc39385748b73348c17b8d248b6f22bc44245b19b7e16c205bc94703ce02da2dac94f051a0be22d9c7a909e915b62b68dc88b6315b46e345af909621244ad45ad8eca1d8c3a845ab8a26147c2a545a98fee127c29445a38a02130a2d0c7ef05f70bec4a7458b855a267c157457590fe282443e4573990632622b8cd69073a35aa2b7c74f13f21d322b6cdc3064e3712294c529128d150e487859f0ce113e63d384f88a83249c49e45298a8a27642a342518cf219c412885279216256a290c9b105f5135e26b894e8a3b167c4a544fd82fe06f227dc5c3110913e63d2829282b7056c4a544f7830606c415c44f585f2253a279c77d0efe) (ReplayFast.packedGroup 6 0x28564528889110527ae20289ea930b04c44c281369427086416b82b0942312041d745d18baa1744149410f821e09ca379c6f30e0a1bb22e5c76f0ee6081c0c745c78b96171c1494a0f8bae22bc43c4a0d8572122c3848778941720dc41a86fd0b0e0ae2107c835041e20ba503c5870ca527f64018805052527ee37b86ec93f3173435449e789ba1a040b6c67913ce19d20b3c16702da12aa4fbc84d109e0ae24f6c8f311c127ae33488e093d30d4c4e180710b15274e01b810700592746116820a939b038c09a49c9842a082a1a9c15d02c212aa075c0eb12110d461a9835104e504b6096898d025d270e0ae81610555259e192830492a7173444b874086930d244a8c40507f525260f081cf020a0722428c5cd10a12516478880711c1250e28584c2902309241258272901f203c40882929283203c49fc70b0dd924f62e28ce8927735b43b549399a8a357a49bcd451ab1118669b8d0b08c124d66708cf4926732dc6684931996e332a497cc95195110de21b8c7e922b31ac63f47e598d632123ebc7e50fad23f65e58bde91732f2c5f248b188ae2ed2450cba117691fe65d08bba889b11345c7427784ee2daa3fbcb5116d51fa613b8b648f9f2d445b247c38f7235bc4a98d568f731edc4a98d5a8f6f1ee43db89511a711ee63e78d468f6f1dc423089491a191dc63b8894519ed1dc635d894319c51aee2d389411999169e2d3893f1971169e22f893d1955117e228893b192d114621b88b1190110de2d3843708a2117c61845a78f6e31b221bc5a5086e24e45fb45a58b4a24d45f045a58b4624cc5e645a388ae24c45db445788ae1fe45d14457889a1fdc5c8444d86e2115c5be437184ee11345b3427788820dc45a94069858201bc0be806884eb09dc3c4878f04ea1dc2272c63302ee22e2233c7a709920b0427285a2888b1aec19c87e9114223f449b4337922a169a0fcc92f0b49062e0fc818a849f0cdc12741f7888a07da1b6c36d12cd0eee1b68adf07761f0c57a444186da11042338ae08bdb17b43dc495d92ba1ee24b0c5ed12c127064ae8960937f359c6bd49bd9aca35ea4ddcd671af126d66b28d78936734fc6a949af9a7e35424d4cd0108c9268666c8cee933f335c677499d99b233b24ccccd719d926466588cc49313322c64f4987991a327a4c1cc8d1941260622d8c768fb71f6c63b497d8fb631e21f9cbeb07e525ee5f683f292f32f0c5eb497797822f5a4b7cbc317b125ae5cb8bac886b10d45c44969886a2e1a005cb8700162dc24b3cadf08810db64b3836d1571259e55a8aca876b37341da49659b960ed222ecdcd1ba111566e58dd0873f0e7c5b74449873e2db221ac39f00162dca1d1c43516a90e7e4b2844908ba11541d1839f1639259621a8b5892c710d45ab43b59b9e0ed22b6cdc10ad91ee66d887b892c336bc3dc48cd9b5a23324afcdab119917b66c485ec92bb361c2f647a99b0a1ea24abcd830f511dae6c0876a92ab35fc3b549539a861f3e4a88d3488cb344c23244639a22118a2dccd0f0b721f3c68e45b98b7234aa4a8c94912a234243e78d1892a316e4693494999e6251666f89439992250665a893f994e24f6649893b98fa22c63db8c6888b730e422d47db9876116a22ccc3508b1114e61984528faf30bc22847b788be1f5c3ed8c2d0f6e31023edc7db189d1f5e3eb8c5c87e72ff41f9444397f6110a21ccbf908711f965fa843688bf24e422f87e517e622c460147e58fca304249ccbdd126b2f24499cbb312632e7c3fccb8d0fef2de422bcb63089b0dc45a7444195e60eea1b8c7c306e2115c2268b1515e211021b8c37116811f0e56e8467956a2b1a1b9ca4d06e510f65258372876b119c1da843d1bb50ed61da8de288cf119c3e1843d1bb11f0e1da8de08bdb17b46ce87c31b2517b62f68da68f531ea46cd87c31b211ea62f68da48ed71dac6cc87c31b1d1dae2f68da288cb11943e78d2088cb16e4697446388c61f3c68f44638b7234b2230c4610f9e346a230c5b91a51116e22d84610f6e3122230c7db18ad116e3eb8c6488b3116422d87b7188d116e3ed8c5488b31f5c631445388a611643db8c4488b31f6c62944538fae3182228c45108a61edc62144538fb63142228c7d718bd0fce1f984511162302a228c7e51831110e232844311623022221c7e5182d10e623184391162301a21cc7e5182910de23084371162301221bc7e5182510d621a845b07462c64229443586e22d121ddc3bb08b211442218b1687770dc45a1437388721ea41dd843706e610d43fc458d8b1a25323a6c8110b0615da19ac7f7066a251a38fc67d0d021a0c33f874b0e120ae424a87730e3e1d3238cc67d0d021a0c33f82b90eca1daa321c5cf09460a4c24d87188953001c254432d929e0c2441442ff85fe0cb432140dd85e20d0c07080dc8e2f0b0428087168ffb0afc38c45f385e217ca3efc2c1010a01a217bc2f70fbe1ff22a0c2f1023203b406e40098012150228fc51f128d24b63fb85b492470b042d145ab8b56251a2d4c5a9128d222e44588a310fd07d60f781f4881f0014207491f95de1564576491d859a268c16748c185a225ec16548b5837e26440e1410185ea0e6c074815d01c6040227fc4d305e61a4c3f184fe8daf1b5c00488b50fea24f230fc61f1295195632a894c8ca7194c4a646598cb22532370c0070dc1))) (q (q (ReplayFast.packedGroup 6 0x20bc3818268951b22bc5464af593e229263c0848b0efa137433a86810cfe1a0c33e82b91492256a578cb610892252c5c18ad295c7253400182b90d720602570c4c70ca51c0652f83a9074e12ac3804a5f87160e3c11482b501d21c061558071055d0cde3a989c5072509a64a682a905620eac15a865307161a041d482b9000612aa068c94f159e246417d8a59100e223c5438af31296073c4878421129e2b3c48c8325128e296419a82f701a222bc57840d1929e2b3c17d888f100e13042c6894d0b12041457582f7117a160c5cd86ff106e243c2108911198e242c4828a8712320c9456c89471a82296463d83351a0a2acc6788ca517b62d8406883df066e0f7c17b894d121624144478807159e296448c83350ac21c04332876114be09a2380c105121e10844a78919064a251c2b08ae1070e08b4118880d13f60afc5718292866f36a447084a11afa0cdc332876104ba09a219bc89517de2ec45c58ad316222d341d1839f17062e545d48bbd17a62f9c221896912d625dc1f9870108b225f44c48b6916fe2e4c5d28bb9179e2f8c21c845318ea321c64d8caf132229a43098d5515d234c46338ae118de0e3c1c38c8307520e9c15a8c990196336c656836d133233043e789a919a6180c4d78ce9114233f447e84630fae34f448a8d4d125e358465e89bd199e299c6728d7719f235742dc8d3b1a9103464a58105129a243c21089051216251c29588e115aa04d409b82550762010c2ba89f109161dfc3be876109ba232406886790a96151c21980cf066d2bce4858905064a251c19a88af093e2a2c295848b11c2137449085470ab613ca55dc9470ec62aea343c48b09e6156c34386e095e3127c0a7814b15ba1dba575c25504ae04ba543ca8711e62532574c43d00860dca571c4e30e2d2b86079813b0cf204dc26e8043091627c256ac15d02c204ec0a0838f070e0e9c11882ab0ef20bcc245452b830a061c46888111105067e0cf890f0842073c17a894b159e2b54312852b129a19fc570452b95ae2b8c572419f929a19fc33b819f0dba14ac39a4ad592322b544a54ae789c60a4a572c10515a12b8e4a6867f0b0a1ae439a44318d7210c2570c94d0b0e1354371486f90ea21bc4704adf9ad221746b54ad5956a243c210894d0cfe2b5256ec231070d2b5e03882db0b152b564a680af0156201c4478587141620bc329885d0e0601cc1c582b5055d2b4e5ba816516ed0b9e66d82e719b92b4615589c3007a261252bc78114ad2b3e186894e8e0f0f8c3834acd88aa2592565cb750c762dda564c421082e2a42563cb9d1749188e4a585950c4606e433c4ac391aa234443c4ac19296165433b81b90c4511be4878a65046210841c54067864a02ec033846e8af3173c2bc4abf903a2aba430c9a30719217e42f886111c117ce4fd85f305252af633a81a90ce1002645680089577122c279855b09ba151a55cc92111c12ade4a585950cf206e430e4ab5900e1bfc4478a42956316542234aaf8dea1bb2556c3df12952aae123824304e52aa60bd817d04e52a9e0ef81c0954b00ac13949f58ee627d43ba4aa3892a1dca550c57f05250bde0e78105038107564a684d303021b8c0c181d50d1a256c3b282f68b77225c2dd4a9f96ea18cc5bb4a9d9aaa15c44da8d611aea299a54dcc290e0630aa380cc290e0230aa532c39714c92a6637f8838952f201c447858709812a560e981cd12b115e62bc8576952724442748817035219d2548c8e51412238a547c335064a129424a894694fb19f453e49c7938e1d52546c3251516251c3b08a1e95170cd41928773093e251a50cc67f14312a2637f8392950f253433f85870e6a14ac3294269914a22b438c41d79152279c50640d183ae09a44ad40cb95de2bb406580d105552a162bb8292950708b41c541b7836e1cd253fca7f128d2a060f487cd87b6113a383c2930af615da238c2b908e21c1c3e64a7f83ce02ca53ec68312b529ee6698ce8831f02b405380db031d29e60f38a41823e06f24e9c05113a515864a7831105f6090411e880c84bb1e044a384950a8e1dcc52085610ac6229412e895a94ef122c15c87070ef129d618682fa94e71a043294a718dfa1d4a537c5cf10f529b638888a90ef129ae17682aa94d336541ef8d9694cf27044ab856d12be11542d8896494cb0e544ac4a6381b603e42a34a41928e151c073875111122902530c1cf0c51297e3c08a551296073c3148947092a151c3b980e70ac61584452895b0eca224c3a845e58d020ae219bc5e1066e179252ec681122d296e1238243101929664a78919134e0bea52bca5513ea125c457877493e31d444f8875294ab125c457877294a7251c24a854494a31a0433a4a4f89160ae437e8392949b1a042708674949712143a88a2701f2273c29b4a498dfa1e4c3a94a478992130a522c94f061a2462521c82f036e20da4c7c1bd131e070a520c893084928fe2ca8a3d8cfe19da51dc1bb035619da51cc88f146f1bfc07ac74f01ea1d5a51ac4850aa614da519c9470aa2137c2a54a318912227c3a74a2f8fd61224516c4d50d7214c2515c5db102928a60e681dd0381289e07c80f50a65060632881810e6928962a884cf0a69288e4fb8a0a944322944438882943f19dc33a859509ba122a50ec58710ba20b250dc90f13ce1d842458a198b2e19da50bc17f1291) (ReplayFast.packedGroup 6 0x266422c89a918e6321c64d8caf197e334c6748cfd08c634f44d98d0519e224446638cb3194a253c52c889518f6319c5ed894d117a2ec45cd8b8b07d622bc5788b9517522ef45e98be708862a6c22c8c73190e326c6578cbf19a633a467e84631a7a29a417d8ad316fe2e4c5d28bb9179e2f8c21c845318de320c64c8cad1976333c6728cf90b7234ec6a7825d11c227ac0c2818710221d042f885ef0e6a19443b080730ea60874154425d90d623446be8da91539053e4a681f9129e2b3c48c880714b209a40eb800b066a0bec12e894f159e24644a681f9100e296413481d700160bec485852b120a108408288e1038224840a7425d952200244748185030e0fc449088110aea04540e08115129a16240a785ef0d061cd20eac36d06760eea065c90b129a162437f84d5019620e423b86530ef6214c38c414f8c4a25342c48807064a251c19a814f066e010c01e81d515ae191c12e82aa866f201c19c894d0b12135419b81d486730ce44a6858906de17a42f781810d0e1d121b7c5ef1072194437b84c90b9d0ce638e83b10272013c1bb8375102200ac15443378bee1ed2134c14b020a07020fcc807129a253c5678919064a251c191831b0016296417d82f7020a052c0eb81f9115a0f7c13483df115a07740828807066a2414210836f0086007c01e8339157615cc415875284d32a4447483f112420dbc021801f007a2bd44be880c83f325340eb8105100e0c944a383350db625340eb8105100e0c944a38335121614ac4828af308422384312892104d220ac2c68583066e010c3a9848b0ec213cc17984dd0ab6270c33c8547026a10cc24d83c503f215d42f185e08db72a4400488e907e2248436d882b0b1a292402183368db7253413486830db525f656b864715050ce619c892114ca2384380ca83101915ce1ef8335157607543a98ad7043a12863238a5e86df261419b813b06de0e3a19bc985025e04ec0a08369071d09a63128105129a0cd40a78985008600f40ea8ad70c8e2b9412ec38b02020ad4342858b0756194a0eac9f109161dfc0ea414f8c4a27a456a8a988297253c5678919064a251c52c8335033e28fc457849f029e052c487876f046210841c3400b839e002c4038acf05f622d40df894b077a176c45786ea81a302c436240cb929a135437186510d02199415c851b14a5002e4a78acf05f6223c005899702f605f440880cb020a252c4578afa819707040e7400b801623cc4a6400b950e253c5678919064a251c4038a5905f633c46528a1b039e03444a78acf12320bec52c8807111e2a1c579894b0016243c210888f064a201c19a894d0b12083c41a882f0e061bdc13483ef11c22b8c38083d907be25344858905128e15d42e780cb0e7213245398744819725344a384e304ba0ae43408ae08017253c567891905f62964403888f150e2bcc5b0894b15a6002c17b81dd020a2d345f780d115361714659890f14d210843098911198e35545d8889506460c6c1928d4118f60cd46828d31171633c46528bdb129a2e6c45e896b12ee0fcc065858d16222bac22483a318ce2e0c5b48981172a2dfc4c48ba9172617045de8ba513322f4c5dc89a917ce2f3c4d7844317c6116421c8c7308a6321c6378c9b190632bc64c8cbf195a334c65d8ce9199e33f4672846319f234f42dc8d4d1a7635846a489bd1aba35dc250890b120a223c4038185030e14ac4088d7d12ae25742b6845512ca16c446689551ae235a46b586df074a208c4ac833915760cda250cda914ce25846be856d09420ec422a813512ca2b542d88d6b12be35c43d440cb97b62fbc5d8894d117a2b4c0058b8b173625ac4bb83f3129e0bdc5a68a9b0b8a32cc48784211222331c6aa888f14b2225448c832515b2201c6a08c7b05f634145748ab31a6233c46528b13041e20d4417844907461c0c5c18b69172a2dfc5d48b93177a2e945e98bb917ce2f3c2218be308b210e44be8453131231d42e08c871332326c4d48caf135e32fc6698ce919fa118c69e8d4d1ac226f413483ef143a35d46bb8d691aba0ea41d38d49019634ec1b685b90f9e33e43018ce51142333c47e8cbb0fae32b46388572943b36a45348613143a12846be8a66943b041453484210c260cd42958ad51b52299c6be83d9076204c409a803d009e204401582af056a12ac074838694372a444748185030e0fbc1f88561124225344088d7d151a075c0e7894b129a0cd4004888f100e31ec5ed8af7129a002444788070dfe130457a88370b1a16240218a1d1152279c50d8744943b0bdc082813702821bfc4a6888f15fa1d8433b867501e613741c78a1d09152bf63f58a8895ef2bdc2c482f7020a32cc44a8a9b18ce2fbc5d8894d117a2e6c5c58b6112962b4c005896b12ee0fcc4c089890b822d342e28dbd1a8234146988d5514d22bdc2c68b1115e20e8c5ca8b6917522dfc5de8b9317a62e945f38bb908862f3c22c8be318e610e46438453193631bc6578c83197e32644ce8cad135232ec4d78cd519d233f42318d3d1a9a35844de8afd0b8a3504682870310460ac46b582bb1aea331c4ab8ccf12ba33942b68cf908aa16e44b28d3b0b6235244668d5d1ae2255257ec8371492010c09b813b02820d4c1c782ad074e2be257dc5db0ae9075e1928947066a075c50d8a8e95f301c44e14a4994921d4a57bc20f106a)) (q (ReplayFast.packedGroup 6 0x1ea621e87a892af10f44ab49b394a226ca4d7ca51135d118e524846288cb2924681846495fb294469d4afb94a234f257bc5070a120a4a480c7ed12012bd6283850907c52b960778908823b1abc5724027825e009c09a4119823204741394af38a0617641d746958a06176450846918d2a1a4415c4af1877a35f2575c94d15d31a041c14ae58d9e175c3544ae38e1a2aba570c79f0f420a4a56ec3d901da054215ac90f11e20ad256ac2790956162a13acc8f04ea3242172c49f11661dba170c2e105ca2562567c23d048209ca55dc91111bd20a64a7830d10512ae60868814956f243c2cf8676954b24ac5074a9d861a162a40dc81b129d1566577855915d90ce665985c506712a660f081c4951b35d46bb863d1aaa3572543cd6910ba35aa0e1c1e3038529d64a581e101e20562136c26d1906319c6374a738ada257c2d88a4094e311ec43c4a6f8e4a1ca41494a69912e29ba533c68109ba19ca52fc94f047e0c44290c52109dd294e1908279058d25a64478882886b178c4b4843516be2b4a21ac4490869294669888211a65178e588858d162510f66cb8a690bc50dce1b9848d0879292668387ef1a0929066e983b4947b079c17b4a358c5a2d3250ec0ff01fa151242ec85d10b60ae2091c94d0d02097409186749437047c090887a939b05744e64a1395ae284c1554a07811213a416549eb921e204c47443df87be0f6444149e984520b5c46044c7929a131c45f443b8526160c13382930d1210ea4efc587138f1bdc41749b9845e0c8416840f7806e00b206cc0d901ee151a063ca75129d02fe06380bf0a89035e2a580d70a8925f615c8a0b0dfa08443ab496b92222a42491c3ab09aa0aba434c91108420b4242fc553090a28d44e785328fbb137452847db8aaa155c4ad4765928e154426e854e8e330eac26a858a8e0f163c4e785e08cbf251c15c84950cbd1c064a588af093e099c2e546f1928e154426e854a8dbb0c8419a848b151e283236dc94d015602bc2c38a0b03761cd2343c3d9077d189e0a68149071d184e3aa8757091a2264097460189c6248a2fbcab5111e28e41b74009921600222f9c321115e2a2a2f1c8af129517864a6867f140d163e4a6867f0b0e1cd227dc89709f515ce38888468abb1ad435f84f2842b085423b455b915e127c3b7420d8ea208343a7452d929601444a583dd01e204740a8452b8526099c2c7870689431b040e08104836319440d8865488ef08ac105446f928e12542134445807600b2219c94d0dba28f2213c94709d214a20d4c1a90c390ff620683fd07f50fae2ae855b12b50eee24b84951296079c4a34377891629c415c43759296189c2ca842a86df122c15c86fd0ead0ad640088e284d3243c50c421d938e1d5a0fdc41907f5060e0f08a408017002c0e7413d827a060c2a341f98c4e0ae20cfc2b7056a0e2a0a5c5711ae9051e120823d1551034637886ec8017253c56789190016296445a894b145603420a2c1730246151a068c94b115e0cd41928a8b128e063c24f80d10b95002e4a78acf14b2246419a8325128e002c4cb81c105ee252c4578a8b093e176c3c080d10b95002e00588f31299033626e8528819735746b8407381d20e6c25f400b929e2b3c48c83250016296417d81f9129e2b3c48c83230636002c52c833505f601cc2b08a91019a032c0398561019a217c548890f0842253c567894d12320c944a38a59066a067c0a5849f03821dbc0a2814715b9032e44c8257112e032a0fcc94b115e2a2c4a3894b093e22bc3bf877d03f2252c2ca81a1156e18742ed85c30ba6176427186330c5e06e414983e3130a19dc000801f0a4e203455c41f9891613742d441d782822612066c0730ac22a444878421129e2b3c17d894d047e08f41208919064a0c8c18d800b14b20cd412a825704d2032c0fd88a507be0334482890b129a135412e86810cfa19943b281d705721bec3dd87dd03f2149a066cad7043a191c19d80cc83f7032c4a681050aea07040ee836f099e1324244848b0b9e14b43bc81fb0eb10dbe4a6825d0ec21de4237840908950db65328407084d033653281dd019a0704054811915490cee204844a843b0e2c1c782b500ae2a942c541f9924211120ebc947092a14a2065c90f08420bdc08281dd01960f7c10e4073929a253c039889705ee0774082800b11322b3c48c8325128e0c8c18d833514b20bec13481d703f2217c1ef83ef07e20874225801f14ca1c020fcc1dd01962a440a783ef07e21de4225823114ca0e2a065c1dd020a108431280cb026a038c57282f309161de4118846f03f20e2a19cccbb066f333c672425d929a194c4ef8654843b261409d838f14ca0f2409781f986d6112a0a7c48b0ec21802065c13b0282270c1c382f30462122c3bc4073929e2b3c48c8a59129a09a40eb8325128e002c40381f9029e22b41ef821d129e2b3c52c814f129a07e42c48807123209a40eb832500160cd40658072843b2a4447483f1124221a412e86ff15ae25342c486fd043a2b8c250425d8b12292441c848313720e2c1c7823101e617cc271867080e72444663894f14b2225463d8c6717b62fbc5d8894d117a2e6c5c583eb15d224641928ad9156607544b1839f086a25ac4bb83f3115e2bc45ca8ba9177a2f4c5f384430fb626245b08b690c2634146988cf1194a32cc2e28a9b0b82) (ReplayFast.packedGroup 6 0x2f06201844a977716643a64b31915e2cc25dbcb6f041e06ec15c403585a200d41634bb5882e10844734bb391ea1e6c4714bad928e014c53f4ba38a0a1abc3544ba18136025c4a5849f0c352e7e4058694958f2f4c44d88bd158d2c460e085e71621121e245883d090e27c25ccc3a707520aaa348c69112992e464a5849f0d9e06823c7cc8f0f1e324258dc3a9163510ae4a581ef0b3210aa5c7c6c1037d2c6e1d38b1a971b1b040f781c48b7f024c04b85bf0b0216645424b89824213f25c3c59d0aed2e1657d88de970719a420288e6896f252c0f0811f096d15a62b484850a5d2df6341867293672fc43608bee873f26cc1cf899516d10e7e1cf8b82932b2dd45bb8b61132a2d7a5bdcca515f6328a5bcc94d11e619425b9c50914212a164078a8496e3253447a84d50b1a1abc3284565850a031a2afc55f0aca0ae21f4c505128d089633483e911cd035e27480d6841708941054b6f906227cc41a450b8a161434149415f82c6057c4ac4b6d8996130a4dbc11f039109764a688f504b90f964a3832507c910fe21f83dd045e26dc1c44b53929a23d435c8b528beb17d42fc865095c7253c13c832115c52dae5a687f716fe2e045698b5f0f9d2d9e0e785e78bce07025b2c94f06522aac17e4ae3929e08ec5714b5583620ae230dc94b04ce186a345c94b093e1a2a5a3c6cd0a0a152a5a0c1ef03c219d24fcc92b0d9a14144fc4b2d925611ec3668b038a0a1aa257ec9470d9215542a74afb8522253a3fec0950ff92b8e184830294631bdc518468b92961b44345499b89a2154429b4171928e1fcc213416982d205c425547fd8b9e1ff24bcc8f111c123e647c891a92df25e44b78bc5178e2ef44cd8bb095bb23cc41749af929a23cc0c041738a6605cc298477195b22acc0ea446588ca1dc2229c465135d10e621c8452889311245c149b3873e2e123b8cafb136516e657d8d4e88c316e46708cfa88b7118454d83730bc61dc222cc4591536116c63c4abf88b231d2556c45918e516e62dc8afc88c733fc23148b7916e2ab2360c6c1129921860558b408e0f1a245a346ed81321bb2141c09916050476282811c842b090c14182148c4f1fac5aa429b851a253a08dc72515c5018e08d8adc80c3018c030829b05a10536383894c829305240a688610c4d128635784a0951f1cb455f4a8b86422a2a515c321151d250e2eb8a2a8d8f141436385550a9125063d28940899b13344a149c9868208b44e444998e5e126207bc04d01ed0a3e6b48d6b0dbe2cb2145c17d051e1f7a109c341051608b410947f792c61fda5b1c1ef0d9a07025aec27913712d6e37f888f0e9d2d6619a8918887710ec4a648e5922223921a6c34d069e09ca5aac4d516a92d5e242875496ab1bfc47f87ba96a715fc3284b51929a13545a7c6b90f692d2e67e846280a3127c30d402d80a200b25a4c3cd08952d1e14982670b321a525a2c79b11ea25aa4a8c79b12a12d0e10682b8968327dc2c388308d2b160c2bb449989321a52579c49915e526a60f7898e92a30f8c4a841fb82fe07ea4a8c8f516410d1e4a88349068e09ca182c329060925ce37f8a308177251c05c89730175041e4d489ae81ef041c07b4b3f86e211343018ad316bd29066a089391aee25842b68a410b62257c3d48d711ae618f46aa8936967b339459dcafd19f216e242ac8551ad505d65ba817516ed02de4a38053016d07e631581f8818b2bbc57680c50ab2251a59ccd411a92358c4df89c10ada29042d8895f151b2a344ab46ed8d121be437649ab991e26ac6484935926a118259bc49f0ee52cd63938899110511e6388847892e304dc4b8813493cb19d44f28672948f139c5234b33821a04441394b3184ce21e2597c589112220ba591cbb1117a2ee45e749a387b20e344d18b228f631ec44a5489b97aa226c5d88bb8965b0e944ac4b2b839e04c2594c08312052c9e6ba8cfd1ac2118c592cafb1a992c8e1ec838e905b16344164b21922223a210cc21905552c7e04382cc963b1abc26a85309637217400182aa93c320c44f08836897b022404384bc8e1f1c3c3764b1991e623a258bc94b02ae25cc0ac4b15912e2212589c88f12f9271e149880f138d2c460f7867680bf017c16a4b0f83e20542586c58d02651ac635686b102610fd61fa803301652c2e44a8c988847106421188e68513253c186828914b105e63f78279060505de5ba8b7702ee05e415546498aa2192202ec12f00ba04c2584c9470a9227542a6406b80d60aaa583c111025d0a9e15389ad05512c164a580e902ba055a581c80f13f52c063f387ed12b50e8e2f18b6112962d3456983a316d22dfa4aec43d12b91ee65248a5106e62a6c2f187b8935329244d4446194a22924230493b887a24ea4aac43d12a91ede2f18a5114920dcc54d87b71abd16e652485b892c7178c4b147d795361f5a229ca9b08a5116654d845893032a6c4c044498bc6112257fc5e3074509de1b985e304ed0e7e2f1839e8b4f0dcc54d85e30b4e332a228c5e315360dcc228443786e6178c54d84369163178c1b988b08b47178c1b985a28d770dcc54d85e30d75117e1b985e31536117c65447e986e6178c3f445a58bc60dcc2d2444d8bc60dcc22643718bc60dcc1b844418bc60dcc22041d58bc60dcc0ea44578bc60dcc22b8bba938310f44e045ed887a17b24b0c43d12c1)))) (q (q (ReplayFast.packedGroup 6 0x301c40d4c798396072263bca7d0fe21c7a628cc51129d1476314851c8f1f1b043284789991e32443c7878898eb099c172c70d05c92c2624a8b0881cf039c2984c7384620b2262fcb4d12962d845698c5e9853073c4844b0b961630a2636cc8318c531ae49588b7100e1c9c4b44ba18b322e8262cc32518b12426020890898d3165430e4c6584f20b541684209842208225f3c4cb07c507de5f3844283eb07dc0fa4b7f96fe2e4a4e8cacf13a12fd62148bf492f3201c4bc4477845e10a423b8bf489cb13945bb4c63993230a2630c04116550cc60f8833098bf1f3c3014c5d808601043a74c5b9976333a62cc083058d193e3f5864e93df1c9c4f745bd8b2e213c2c3867f0b79315e61a894698ab180c5d34c538c062282361c27909561b0a628c325103520f626e883c989f2554626c8cd0b61312e6388c828dcf252c13386e6989309e41804c478112153a30dc7311296128c2cd861a80ef228413f407580ea01dc09a4c458dfe2fca5f1cd5d197635246678b3c8d870b4416682270d8510e65f1843880d70b4401a806a98872b144a38ad90ab222c2620c95714051f5e3ff89688b4b16943eb4c3f810602ca61ec7ff0dd5193e245864e987712143a849ef8ffe30ec45489ef12d130ee45486ea8a4314844a748319ad220c46b54c39997a333c2e28ce48d2b167434a4c3780fa02ea61ac50b0526126c1d7492f8dfe223c497468f8d1e129a4f5c8f513d530ce37f888f11fe20ba618c5830e5924be2c38838922b24544974c2f91ea2382616c4a3183d26c65e28685178d13be5cb89b109dd152e4a387f309d2152a475c8eb1521034638280d0962b1c9c58a4c2b8b3215da612c28d129d30462c48650927f2d7c49f894a8e030cd44a3894b04ce127c36885a90db21374251870081cf039c29a4baf929a13541c0437f91fe0dfa0c7c94b031e29525cbc7ef05f52db62e98599173d139e2738b6c9673122c3ac465f866a0c9432f493f8fd22ce2277c7ef09dd1be637c893e97171fac37f874e96f71ea449d8a338bda23345194b3f911e1c9c4424b398c0628d43dc46f18fd6122c544465f8de2197a4f8c0ad0cbd132e265860093671b040e2420984122a9a319c6330c760ae241ec0b1015e19242a789cb0de119be25189b28c9f27c4242883c837309e423441a98cde193c0dc81a8959b309415c4437886e24ba559c58d02692a9e3ba89cb0ef107760e581dd0389284624d8a108f131e2415c4a9b839629460ee81c09493072c5534a418b8a24d23c3c6810cfe29f43c382b8946715b42d88acc93671274508495f92be16c23e1ca33129d1ee65c58ab3167d1dae6088a4088b72dec5598b8b08b5178e6088b38887b2e2c5598b7b13661ee21b9cb7b17162acc4d9843d0bc629445248a9b06e61f0c3b547b796f62e2c55989b30f6d24be5bd892e93232dec4c845c196f6170213bcab304ed169e5bd8ab3171626cc2d3443795662e2c21b48b195662e2c45845a395662e2c2d146bb96f62e2c55989b30d751fa655987e88b4b2acc5c585a4889b2acc5c5844c86e32acc1b841d595660752301cb8b0c05115e5c58ab308ad10d65c58435172e2eba2b6cc110ad916c660885b098532dec6564b9597162e525c9cb8b1725309e5bd8cae8b6f175c447892b100e1c9c2db4c258e1228344e587749847251c36686490bff17fc2a54c21891627d260fc7f309361dba346c71f0e12272c3f887750f0e29f2253c68d094e13ca5ccc32909e9179633f85e494e71fcc2ad4a33864a16d222fc9470a0a1fcc519865e88a32e2c5bd8ab308a224bc4d5845e940730444b08a7290632e64179885c905b16344188a0310592e1613e8b84983b22640984c1b8b062b7260cc49f0c7e172a30fc94b093e22bc30f4c17914222e645c843881c3010407048f7902623da60ac8f311c1304e02a815081c30384484c3cb025d00a6447880710f5008e01180290bf50cbe197844e81cb201c4b440df81ca037c48449ab935631ea608cdbb084236f244dcbbf1135303e4a6877b0f02122c606c4cf09ee14e20b4c92b1026239a0b3c16702d20b5229cc535138a14e20dbc1bb036d302e044807d0a9d2a862ed810b129511fe23f8aa089ef194427b865481d703840754c09929e0c4417d4bfd812612745fe4c07864a251a47ecb251ac1045e35a86e0821f045c087427f91fa1f5a034c08504fe01a2602c9311269300e384877492ff0b3c4bf82d09803078c4c74bff83c6044c0e781c897fb128c4fa4bfb9566251c56c855906e11106559844097f32ab46434bf7929e0c3448c472d8e5a1cbc1494bf584e602141634bf3911e20da5f8c29d05a1110622081d50ab22b6a5f7c8ab0ffe21fa2a0c3510a812c1e2ee8576847300dc5834219843212ac11c82aa97db0b6c03e891c8473191c11c4beb88722f3c5f149ad87f206fa164c2c7135a0b225f2c33916752f8625589e9059a01f41554b55917e2d525efc2a900720ac2077c0ef01b910e64d9843888b726cc22d47d793661f5a221c9b3088525ee4d9897a87e726cc1f944519366114221bc9b3086d117e4d9845e97bb09e416382cb06460b525ecc2ab0956085c1574bd78b0e19225eac41f00fe0b2a5e6c8af04ce2212441c8131152220a5e5c2310ef12d4e4a684d516a52f260f081bc95f30ac4156821715f12f0e1ff840302bd) (q (ReplayFast.packedGroup 6 0x2c7e3f58b1e9a9f251c3ed8b469a9b251c1928811010602ea3b5cafb0ed52d5e3c08b56824f049c0b64c3784f230fa060c947018230da3c3cc670f0d280e079815889b724ac50144c389b6130a6a3c70d13f535164a7830d04f20bea69ec727115234f26a1c5cf110934fe5548bc89a7b1c443f9876e9a770f2419d4d39921e137433d4d37929a23cc3294d3583c62aa44c74d2f907634ba3b5c94f064a2462065cd551a9635743b58d770195178e6aa85e28ddb1cb437682928f2729f43c983e68a5f1fac244852e998323c440788e0891f123c5c34b0383ce33020f9c1f3089d27760af815892e729f433b454d8fd625ca2a3c54d13ba151a359c6b3160534ce08f83be9a632244403882e87430e941d089588197280c3d48d550ae2032a697c91b12b534b65698b7e90ab21546b44415882a0cba4fec8ff13f91fee36687fa8e1f123c3874d2b900e2c82515c781145533665cd8ba519b2253208dc81902352f3e5e7844293a327441394d2986362992666c6810e6d2a165568ccc8afb16442be8a848cb702ac2c3865a9a4f1e845964d25928e079c3cc4d238d461a9c43c4533890a154c2994b1d8a122c7205fc9470d9a02fa4b6c08912d93486274867492a324ac4a84169921e05a268fc1cf1621347646e88db10f1346e46e88db1101005600a8d1a9a03092c6804d1b8026005c5684d1799362642466c8db11992ce66218a4093371c9c4664193900e1e7c4ff8ab5198a1bfc3f5819315c21c4c064899b1671290613f88bd1299169e2d38a40916325344588d169a331b043144d17917a09fa68ac6c109aa1942689c6ff0eb134462b08814922b061c4c7478798f6225448a47858f0a1e1a687c0050bc934363e28cde9a17253c40887c29a131fac240856e9a0f07bc4c74b23974a2c8a682c49917420a4a681c7270c9d11762eb892b154a1abc57a8cca80ef2ec403b43b588ba0ed264ac80d192934061248cfc93af275c4a64ce18916338267fc6cb0b29106e146841a99fb203440a4cfb852633e62c187348a8b138c2a24cf7893a2dca3e0c2310f820b4220dc325083533d65268cde99e72ca44084cef8916283424a84a488c733942314ced9872118a355c6ab0a69338e55f8c8699c3125c3ba49d789aa1abc0d845958b2a19fc4eb4cdf891629dc24b89f4963f13443e887ba8837106c58f49fd852627f42c1882e99b31fe45fa465b8bca196a22ac45512c930d6586865093af19e44eb8a3e8c632c8c21c462f8c5e18c44ad40bf928e13a43f980bf18692c763f5848116390c1611d83048df3202437c4c95839e041464a4cd783aa1f3a666cc870c37326c5c9429786120bea14ac295052e186a4aacd4b1aba35dc4ab85ed08aa25544b24a99820a2a62660c80d0391157e4a3855f0bca12542a34cbf928e127c368817080ef25345cd88bd00ed31066a58d5d1aee255c2f6845d076a255662689551ae235cc2b88d41126d309e63389f895f309f416a82cc9423335467449f98fca225463145b19ae216c2273c50709cd13962728b7493ab35a458d8d6a8bc716e42f18d610ae235d44df8c408b6b253c19085b4862f0c5c57c483d929e27522a0c83d128d00460c280110a8125ee35989f882f305e44a747298e52140c50845bf813616fa22cc97b08b10fce1f98458930325ec4c04be987e6260222ec56d08b911562b684549323309c4c84b95984e33025c9cc27197d11262248b94873f0e7c5ca444397d2110a5c0cb81172531f61468c7c97ef2fdc4a74c81999a253a216c42d129d30fe640894e8f3330fc4a341b98372253a37cc7990df12ffe0bf8bfe97fb02445fe45658aca253a5a3cb47128d1ff604887fc90c302bc43046ed812a1bb2141c095050532be19e8109078a1a1a126c72b04990d564108354900b32bc4a74695900a1a52300c4c90c0108561a0821480c7018c4a54a8f8f3e2a3a363c6c7128d272613d89c895cb1634572463f8c7e122a5fbc28517ed33463c9879114f93336142830d14b10dfe1bf894c88bf251c366845e99971b2c35448b9979e22e2216c285085933260bf81e30391331644786ff105d30b63888c2c9987034c1494cb989be245a2cdc59b0e99180e30187f8996f078c0bf898e996b2c946a48d611aba35d4658cd711467255c4aa8a3292db1794339433782fe300209ac33708c504ce09a896d02650e8e1d18b9296d72dac5c94caf851a3142647c3e3191d32b60e7810d01c12fd645e8bce88ef107c117832108ee090c5fa4cab97ce2382654c94b16c22b4c2284893929e09e418483008d7f248444986bf1201329e3128ad0994b192438985368e03138c38047718ee2110451e8ac499472a8464547e38fc6129a5d0c94b0da22e82650c9470da216a2503c8c105a2281c19a852892d3124c2a748cd900e25a22d8c5ed12aa15b4466845d0b620ed264fc58d1069326618d8958992f04144a5478f82622c343c74c93879210046494c9583ce0722649c31303b2112a075c10301d5133627184cc99231bec3bd8754955f177423d872d155d323e4958c2e894f2534253855d0ca932364f38a19057127561908a5b0b69075e4ea82d8834b04140d281d699172c44360865486630cc44a34bef911e2fba63ac985026e1634417461b966606fa257c61b18ea12ba642c33514fd3206192891898ff16e46b04c7d8a0a) (ReplayFast.packedGroup 6 0x139e47786be80231e74273400f801e004217fc7ef05fd1ba63748cda8e37326463246ab802e004c0bb4261803a00640bb425f8b861c6a113c94b04c2097c11389c302ad15562aa86aa80b3201c3ec402180ca008402c44c5900e3052261c4c50985218e40088f3144520be453831e8f8b22bc58a474d929a25f42c189ae872324ac08e438d8722262c1c645659022159239fc9cf1a6d1cee3c084b88e5f065c661472386160c1c0af41738e7e122c39d81728dd333741738a6a8d0b35cc5bd467b91e6239a33ac94d11e60532306c8bf129916b64a688f30e9a160c32e87348b2316841f3457d9296079c3d6455f8cfe157a040c7c9010115ee38187528af308141038752896b1c0c306419d8f4e1e942be84f882570ab42c582af0cd21c0c447882e817f35f41d880c6815b22bc61040818102252c05f84f916da2532040c94d0102253c6be80ad048a02fc27c872b023e0f64500812b01e616440c8819d096a1d842458b410942133c32c44b59afa0f6408f80ad0e56253c1228081025603cc05f84f90b2206740c88a01096a1a045a0815100aa27d4250873711961ba225ac0bf09f204ac2c8894f1afa02b411f82450e562bec25a8d7d07b2047c056872b129e0914040812b01e602fc27c8591033a06442ce83b70f4e0f8c500805502a2079c5a083bb128e1794553886313461efc37e8add073a1c8a25ac77713ea2d6443187ef07cd108e186806f0551067627484e10f8a251c24581e718261dda095c94f1afa02b412280bf09f20bc4408824b04921cac3d383e314021f2c5cc85831afa047c583857710da06f469f802f0ce61d844fa8aa70ef201546424081929e35f40568245017e13e4178881104960924395811f0f4e0f8c3d28a0104ce166453988af1856251c4a6857b025602043658617185a27d43b089e48103079c25a867b01e234d455480810d0a192c4958423033904ae2708d0c815b1e9c05f87a5015a1c1c4a640ad95f635f43d380bf09f21e9423482fd05f61fbc0958a0103ce251c2748b4103de07845498335015a11bc2f2894c825735f417d87ef066a047c1f1812b064a253a095c94709d204ac23d8b470aa2154c2be8a4e897716442bc43e789161c9c61d8a4e877b27143a940ad815a02c4527412b9afa0f640e086c1195e25344a384e91afa223c47985830d7e20d41078735036e12140958b9f10ee1d441f386d314c504ae079865d02a2015421340bf9afa1e9c5008afb0f4a02fc234812b1afa2bec4a780bf08d21cbc15f8a01048a0ecc1de86750902359c02a849d01a6124425b894b03ce018c0a8881101e635bc40384bb12562cfa25dcd7d03ce25342508a79005e02cc19a87790ec219cc2708d7914ed04ae06382fb05460bf43f78335183e252c0f3811f1afa307c4a583d91af6120439781c1129a1b042d680550eee13b46b6878110d6219c43184bb129a35f409544bb962e29d425d45ad929a12043978d7f1afa0f644a6886710c622bc3a885ad096e05443c08761097535fe3b780cf092205cc6bc8a76917f133c45f412b87b204ac1df834b0ed912ee079867309c212ec65788f30db535ee240872f125611ec5b98807111e16b44424d7991e6163a6b7cd7d10c616b43f387ed129a35f445688a503ce092457d84a114fa19cc04486e91196203432a83ab1205359e6be80bf1ace28044a7872f048a252c3d287a716e6253415f824914f220346b78d7d10d6219c3b64d6f8f8e1dba5b9c72f08f62dca6b6cd7d0ec219f434189f510c622944568b010ea1359e6be894f017e09141de82490e5e0afc3d38a010f4a22bc1338bfd19ee1dbc3e28c2d13ca1d844a64c2d83c62aa40de4c1f893a22bc27646e99afa21ac433876c8ceb253c6be82450e5e307c4368728817f0afc049894f1afa1e9c50087a5128e13a4616872b048a09241de8c1f14e6126c3f988a5115a21b4435886712961ddc05f877b0efa1e0437481bd129a203455485e511ce19d4364883a985b16cc4a38d7d185a21b439446e9928e1fcc0f781e10dd22af425d4c2d928e30b4190894e985b1ccc60f4bcd915230b25ccc1ef03c212d24c6c4cf122d00960ac802502a1054e4c68152940b0b6c15648e591ca281455d4b4f855e0eac5a7894c93f723cc47144c78b1223cc41a42a39732253a06fc113129e251c3e1824904962034210828d064a24643f788051186235446888d706960fec1518299029a2ca4679823101be27ec001888f0b6e2f3452781bf0d82131a3ecc88f0d311f563ea87d912b5032e6aa85b91ac2032a6b2c3150812086c158493b926e24ea22bc4570871339e6738b3a9abf252c08483d913d21eb46adc94b13860aac0748b169ab3270c0ac4cd18b122b7218bc353062d0d46479880f11d106de0c081b70571037e13e841706a2037c5f04793863234ea3c8c7930f220f9a023c94d0caa33445aa40398d82073c2984031807200c41664033808e00cc16649dd929604144ee4bbf92c6252c5b08b691a592b1e5d28bbf158d304600c801300fa12ac1664bf1929a1ae4608429985322fc26abc72b05f909ee13d822d11811eee26a87eb0f75354e19a891885a7107c1694035864208bc01a4bf580d6201c5da44578882258c5b48b7f174e115c5fa894c8983226426044db92ae136a6a8c489113e181a43dc89110f52eb64a383291759))) (q (q (ReplayFast.packedGroup 6 0x251c0298330850f24ec626407980da01e4143817d12051a2e345894a82a7252c1ee80f1161e07c40298152837706ac0dd86789253253c19088288e1f026c27c870e88eb0a3423a47d191e6200443182b913e6218206dc0db0edd134e26986810fa2245a31dcb7516ee1aac418863b124b2b4c4a5446d88da2c7a05dc929124a1a3a03ec421082e238a019c94700fa00cc05d43fb86960fea587c94b00a60f745874d8b98361cb2472c7a711c90c7e424831e941b227c1bb4497891612944598497141911f611f83be86030cd418043af88fa0eba4e4c2491391362655480ef04e502e64a383250171361e5a9864285a312ac155822905a11a4605a86908e43253435c87209b0b0c244a74d8382a605426c0c72b0fb134864888d209af30c3451748eb920a23aa460c1130bcd0b3e16788c1011210843384c8792962d7c3168d468c0b223c37b860498f31fbc52c4bf783be31e24f0c85f13c124fe49f88a0882b0f8420a4bc1890232924c3c72b11320ec434c47d58faa336a1e6c1d1079a2f024c1c983130e26ac6434a01929a2fdc56c81d516d6280462f8b230722251a345c8b30d151f3e22087ce97ef35e42208ac51ada2fda6bfc6af09aa23fc32d40a5814a02f26bdc8c30b1d357e33f87611abd35e66bc8b6b1646280462f894f030a061c4a6828d09ea1c9c408845c9af30c944a74cdf8e4e337a6b7c72714ed35b6192894e9acf122c6afcc3b06dd2c3e4a580f1161d301e37e884d10651e065ab8781090a301a591cbdb164610e26a3cb6916fd15164a3850b0a8a0a4a699c94f159e0c4417d4a01929a2e6c66c817f140134ae0bf8a98940f2304503894697a7076c0f28958977b2ef45e94d0d943a1802636cc7b112a31b2622c57d1ab50146457805097e711ec396802893e3029c05589f0908b192467b4179848a05e210bc8f1188900763ff89f705721bf45f94017800a007400b82790612085c5ec8845129a0eac33486af0362192429c4b158e4e33ba4f0c8630aa233da098c495162900fe01f8161026120b641689e1106e22640964cf78d5e30b2670c2110779334637e83bc81b7036c3bc4cb5936a32d2661c7a5198324ac6954cb98d5e2cb264cc6af162d2af636684e9157932164a58053129603b41ee815098c324ac0144c218fe629b24f1c16514e913462688c20906720dc4f18832988316243034c3782be25c23eac7d519b91b0e19086c2844b108411246b38b9a1aca617c3cb139a0d4c255803f13090146028894a985b133c29c4c2b880a11d20bcc32102f130862a887d11971307e2408b5a8bc72d2c59d84650bc517561498a6f0ba9305e0f786cd05ed304e2028a12940b01c4502403d8556270c01e8b2a980f27cc3a84317862e04c25e6c9bf18812e7e3c8875084431dbc1108776871b0f441ca838c97330cd448c47fb928e1fcc3fd4475882e11d2566c947093e05aa517cc37129d1536393854c943303b425f452f945e1ae426a89d90a5d20be3cb8639105d25d64f38a19029e2b320adc94b02b225d40ad4b87901a0fea591c17f089725345cd8b2283a7074c225491b82222d9a452c8071149215e0828c608fc323fc34187e110ae246a374c61100061ba25bdc94f064a224a16bc94d11ea135432a42cb84520b5c1654b7383de1b2c0e04b4789f22c82518c4cf113928065d888bd182d240620b827d13d123ee06f85b7129522ee3cf8cc0913b25341c1868f11f6227448043e5928e020c1f2480f901e229647987928eab25343448b3f07061a9e45288ad14f91a5e02480bc87d308a443440f7849603da140c23f1a6503fe44f8cd081bf037c07f8505128d03fe4a78281064a24643f783e90e5606e4125824916e61a5c08980ff035a253458b867511e6122c5a3850915ee13e437b8a31182227a41de88bb0eaa270c44c850f0f1d03fe28480ff101e079c34b86a30d4e044c581894d162e19d43b6848b140230444f48d5f13862eec57b86f714620ef445d889902612d1e1788b4707012dce07f86a70842105c284880f0eda25321a8c9f30ea9037e283850916e6253c14286a7101e14144a381e7129a23cc1a88b2108421f0c192872b1822037c6af4b738d4e1424283880f182a25321f4c94f05fa0c941f44b47875633ca18ec31d060e246258bc94d099e2baa58ac78109492b762ce8b870c9619da559c15d01c604e2551c57709662aca25ac781154504ae447804305e601c409582af0b0e12d22b2c565129d12462c48891041d0ebe24883ae9527204c454887882e305c40de4479847611e2538c813115229c20b8c1ef02e129ae245859793ee165c4234a639676171467249d3877a133c24549d1900e1db237cc7310df126be07980f10ce1264e55085d7130a0d4c4a5498b903a0f8c24d88668eaf132429c43bd877a1d5a497c505180e2462227c323089d04ce071815d026519be5708c2e89db04243434265866a099427646138d821abc0df444988922dd41cf8aff169a264c5bb41938e4e064a048c0910cdd12ee21489d0843b0874309448f812e12ea22bc093091d11362268456917f02ac670465b816a196a387c0990e1d229e47f892e90ef02445e6486781222dca260c3c50981200e4018d468ff71fec4a345d58baa33da3cec6cd17451e4e4738a0111c107660ec87928a8f151c4a346bf848e274a08dc79f0235) (ReplayFast.packedGroup 6 0x253a166cbdb16c211240648bab07e607dc5cd8ac68543201c15042a58f4e291a150c92b12a50116403804514be16ea022c04514be09663938aa4808b011456c81d512c60e7c5b58bab01922f6c1f981f717362b1a116c1cf1181070e0fb83f2808b011452f85ba808b2d3457f839f0b6e2f6c02285b7129e070c0a38b7a8387073c0e14045808a0fcc0fb813717362ea20f1c8af0dd504fe399813e80a301444a541b583aa258a0c9cbab174e226a0a4c92b100e214209fc49b0ff904de5d888bd1779049634084d0819310d45d5896e80ef0f2c559406b89f22aea022cbb1086a25dc4b788bd173a2ea200fc01f128e10bc03580771296007c022879b129e251c19287a10f3e2bec124824b01921754178876b04e60a9415082cc81932454092881080ef007c4a3804500d601dc4a7832515f610bc48c82490496253464a880d163a2b8417882a519e501de48a8a79030a342a035c01f129e251c19288dd11b61e843cf8afb00d6237446d879f0f4211ec447874080d720143e189190e561fbc4a68b31129618a436082d70ec22a22022c8db0f3e1e8400f894703ce252c4a787c30e5623745988249008a092c089880513fe2c0c36088c9101a2bec19289190fde17dc20b8344808b1e8400f89470f3e253c57d8325123220143e188d711ba236c4ff894703ce252c39585d1034e06d43f781e303de22bc4c38ac1129a1abc35488c909162bdc5b8859908562a8c10e86fb0c65007e00f879f0f4211ec46d879d129900ee09d84be807316bc47c401f803e16d401d894d003e011403581050072235c57d88a91a36065c454894f09fa13d453380c880772f6c1ba8b4d15fe0e7c21a806b0ee22dac5d5896f0076319c5f4894d003e01146be81050072235c46e88db19e21e6c66389ff0f421e7c6aa84fd0b6a14843938bb1089631ec5cd87ef166210e444a8ac716c2317c637898903ee01dc556878713f21e2c65e8c39172a26446678b3b19a633ac4d08b4b08ca16e46b0858300522a244df8955032e1d8468f822c8077253400f806b00720dd446e89ff15f600ec4a7806b003e2bec4a681050072235c45484fd0b6a13d42ce8a67019100ee4a78105153613d4290831b06460c3c12c84d5020a0bc45d786c10c2612840c383f7097600ec222813f02921e3c4c2813707420f3c64f401f929a0dd45a68aff073e253c035877116d62eac5cd8ac7086a25bc5ed81f708b21cac0228d7d020a00e417888dd19e21e6c66389ff09fa2ec42258439157e260c2c18b6d03262d8462f818707e20fdc41e8077159e31ec63889db0f0e319c44a878b172a30e446686ff111e33144c88cd3167622dc4548839134224f46aa839d169615c4541838f08ca16e44dd880d1ac2007c4aa822d039e0bdc15fc13b130908b645e8b9b15a62f6c562855909aa169c3288d1915b1064e68a81be808b01ac0828039129e01141258249101a06fc3608bae808b01ac01c88dd129a064c02284ec8327160c26040c98e4e1b74515809183ae25d2035c0390f421e7c4a5849f04ce22bc36c4045929a044c1fb8613175d00e657087a10946171c57d879b0f3e27fc46d88dd11ae0dd4570848301221e842518b311296253c01c8105082e0afc604806b067e0f2c109894d101a2e1c26a83fd080213d45cb861306360c8c32884f102be0114586406b95f61e6c3cf89ff11b6237446b837515c2120c04887a109462cc44a5803918121ca44478192807300e40828417057e253c40a8d11039e33f417b8a29182e0fdc4a6822d03d21f7423f80c9192600541cd8a65063601aa01cc94f020a1c4c4a684d5007213ea2e3c7eb09022d6a27dc94d09aa06fc5b18187030a10cc56787eb0902324465240c9956a1bfc4478029091603243a9447f9506071e45487d681bb03b406e409189062b8446b89ff0f421e7c4a780910696044c15f81ef0da2252c4a6871309aa11fc124880d0072071a23fc687078e226423f4091929e171c3e1849b0e261d940488caf0932252a048c713069613ec1e384ed1296099c04844fb94de13ea2e3c1130e5608fc68087eb090232444a684d50866329227dc7eb0bed00e63f584810071120e57084fb0932120a27dc8dd11b61e843cf84a31662252c08284fc890705fc0c1894a88ff1bfc684437596a6237446d894f13fe1e843cf8ae1057e0dd42fc88dd0bde236c3cf87a115c2290462b874086eb31f43958375039e120c5348113049234042e38a2d09f6252a1bac72b129e29a439582bf047e092440687eb06ea0afc3214375928e11fc06a8af7131e29e44a688c903de0dd426a85f488ff1fac23f4c7d8f86251c57087a10f3e31f22fac5f5090d31f615f864298af1b0415f81131606251c15f86429607253c3e181bf04922032520c6ad129913ee25188af09f5168e2d18a40945b20345818c57116911fe4a686b909aa28b423f865093b731ec6418b0a927722dc1d98574877f0a340fd410f878a043c1df450f8a1e14144a3492f929e0c2c48c46158fde2462287c27d1276253c3e1892f0e561fbc2878af70f86253c49d872b04fa24bc3f7880311961852287c9db07022c5c33a850f15d7122c1a88d668c2b1bdc5ab89db029a2c5c575850f0c292bae37b8b5713b62bac0a68a4e859b020c59483f105992c3e3db843d1ae527ce4a78325105124ee63e894e8663)) (q (ReplayFast.packedGroup 6 0x16dc0a844b7829a359a0a8c0f103c212dc635815083f70cfc0fd47f7847e0a5a298c3210a611afe48789748a63091417e41278d02049c67b44d78c061b620bcc179129d00b619082c104e6003455586bf005a132424684d70a611eb64e283768f3324ac45247718162211239bc8a91a451b5e1788aaa8c2f179430b469f917a2f3a34dc7ef055102ee357868f01761cd42678587091502ce4a3832901662aaa344c72718c107ee142840503f51976381821b0779185e39b82b88aef318c2d345098fce1df43a840b3805e02ca23fc6ff13f9104e32e8576865708fc36b426d87c601aa0f9c413065607ca052cce304d9028e6378770814300145aa409d814a028c050809d08fe0ab21c1c50911ed018e366861700aa1c9c403892b111e253c0f78947064a1e6403183df0df603a40768383021604243a0438391e624ac4038bb50e4e253c192827903de1abc3d68be1114a1fdc152869d1a162fcc2d6892b0d5223ec393802881771abc1c180bb11391426495801f13d5018e4a781ef128e0c943cc85090a0e1a7c34d86890e8209e4031881109e91dc6276877090a3253c13c80c7129201a40bd8810852f253c13c8296909b08fc18489669033159c67b48038b123542400cd0f138519ee400867a8cb32c3432c47d1843610141544779815602bc05a87d08eaf252c08283530bf51b5e39588a910f11a5e39287f68b9b2d7c4a585cd0fd21a5a335c5cd0cd51a1e352801f11d119ae5af894b15b22b142ac87e90fad0c161428309060916be3438d4884db186c13685ae8c3b1abc3ab43d5860e0c2c391895907aa05521dfc137173a2b1a0d7cc99129900062028417051a0d2c00081af04962e1a0d7c3bf0ef21b5c392894d115e1f0c4a3849f0da224b459b8761143e242c4618905129a1d844a385290aba19ac26e87350c3a06bc24543bf86960efa3bcccaf04960d2c20b828d000210145c346d7880a00044a58475195e092c4064393902232ba14ec8a9103206e40fc88db167e045457d820303fa232c487894f0e1a21341c987790ede29ac057829d115220640dc81f911b62cfc38682030726243c4a781fd15f621343bc8a6b022a232c36b429d90060a744a3869316c614fc36081870aca303a1c9c70d1032243c0dc894f03f207f41018afb1152213417f839314d60cd417e824b11b62cfc08a800110060a744a3880d0d25213606d82ff16ad0a760fc82031006251c14e811f109a13f4454890f12ea2532426c94709ba02c4057850f1845211e0378810900706e40fc82031196253c14e8325107e1fbc0a68803111e359a401c94d0c1a1b0435786288daf253430681850c251a4e0f786cd0379106e4d9860c874322c43c3429d92960a744a3894f082e106c0c28187102224b41d0441b929622cc14e894710321c340fc88db119607f410188d715f61b5c5538345129a218424587f9099e044c349861307050e8639882e4853b1bdc14e83a10e561f0a14ec94b0b3e2064459870d121e211c4a7834b00021f0c192828d082e1cac125891902062e1c14e894d123a106c426896c8ffb16e46b08bcc8ff325342ae8a3081af1b3406b446b8976314c06284e4841709cc235820a8fef1bdc4a047d7928e2b6448f86968f7335a442c8d6a88fb0f1c23e478f998e30e23c5c7a51575166668b876b0b311e162208c87169908ee11d894e8b9b2d7c2e647718c3616bc3b5c9ab19051d4e246805c8e6707bc36781bc8d2f315451a848e8187251c0618696888311045bf8b81132a1f3a387c1e703791bee6c1894a8db31b644a646e98b1a095409646d9917a2faa358c6b118691b0e19a89188d2309fc0bb8c528d0f2cec3748ce48c67251c56c85590fd108ee190823b11250ac60b382b08c0f314c56945ff82c2057436142e384f2284a16fc9c305be0b8c0af45f98f0a17922fac94b02b205540748049095517564a684d511fe2fc22e8cbb9179d15be413882b0add07560ea8b7f1702265466b45cd836a2da45c08c87169a335a0e1c48f18aa2d34316892480371314265896f026e070a00bc01b002d171e3408d5e84ef06d413b45af993a2e4a2d3cc9d1729166664e89908b0b326c5ca44fb957e260a276cabf1911134e556898288732f4421c444988922ea2268c449175510d62248434873f0e7c5d444cb873e2eaa262c39f086913063dc87f889771ee4450448f8f722e9a220c4410fed120e220896283ab07543fb40c9815e0322167c97f059d00f6082803c88ff17344c9444b8f3e349a222cb331b11110e1228d80885709f46154099813222ea1fec3250b51026e04d848e8207029c45f40dd820603721e7c72b12750f362ff894687430254387437589c2134a18ac7a109950b3618a83cc8127024c43b42a1812a219a132c8b704c907e63928802832702ac34840c983f21614303404594be011415080c9059a24ac1ba804505420324166892b03250dd63ce8946832700a43958b7a819301145b0844905420e8c5d580c907420114150894b02160b340c9894f039e33241ba43a1826e11642258442873b24ac262439b884609ca1bac92b11e6201c452867b11c2108457d832513d231ac6088c44832701141508b6108920e8c0648ad903aa317c0c9845919b2110a166cb6108920e8c5d580c917b60fcc0fb8b9b158d0a861508045059a2efc0ea8ad91af2) (ReplayFast.packedGroup 6 0x1f6c3c88b2d0e5a1bbc44483bc818723cc4478bb514a6022457e854f0aa6155c505887703760e2432480f310a60942019c22f07ba014c0f3803280ef041413c8321128e079c12c8076817b175c66540338df61d5c07982ce802f005c495867b12560a6c00b850f1152003c4a7872715261a7413480bd04d224ac39388830536143c35788a9064a27cc48c812702e61fbc3ba87090e1a0ae40198a70817b251c2a08b150d7e1b7417f8a4510bd00ce26480e6802f052400b4023928e012401180bc802f201c00780170542030c49586cd17461774678894f0ab200cc2e28cc7196631ec44a88bd17622d3457f84c512ee319c12c83a3099604dc4c089890b8226645b0872709ce2b4c6be88f3111e266c45680e315b2335c62a8bb9179e2fe430d8cd319d22d2c2328121066a151437b80bb0779048656c8cf104f2225463385c51966355463d88bd1762331c5228ac5188622e46378c8318c60ce459d85b91ac226fc4aa893512621e1c5cd85a481c7253c13c81051ada079c03b40c384b2251c4a78279064a04140f3807797da31ac2be8076802f00cc2e28cb3117a2ec45a68aff098a25dc5698c7b125635f466380c3072215645b083a3129e132c09b80e31b52005c0e78ac517361f3c5d2860318a62f3c45c845909f6338c44e85c119a62664674812104f23142090cad90b4a01d419c8cf10bc5005e07180c312561b345d1894f0bbe177428280331b0a003c090801711e60e744e88129066a1b1c2a28549040607f40ff85570eee223441b8a430422197a094c94f01c636141ce883e802f09e408283cb002e2b5c17082250afd04864a78d85064a0e7441f40e3818624ac3668ba3129e09e42ef85dd0a0a36140078805065a1b9419a85450cea197c382877b0eed030e4958947020a253c13c832517da1c9c22e88f3176a27a46358c4480671abc007892b11ea253c5da80cf00661b345d1844b062a2cb455786f50f760b741188a06806724ac47a86871216253c0678bb509aa1abc4a383250186038c27387270fd62854082803313ae0b5c3068a7d0c9e15a444c8b55000a32444e1848d0d61038e4a78947064a24ac47a80cf1035030e4a78947064a24ac47a80cf018204140f380c300ed038616d812a81bb0054186827918260cfc09988b300e5033e146829111c1028660e8c7480ef1c9c49588f3100e01646358bb50f620b4203acc7119062c2a036c1cf008201da02fc895086d003e02f83e9001e1d9c071405f8476003e4f783e9001e1c9c071403184f20c945f0400f929e003c1848520801f0fa4007872b01c5003e49583e900c62e8c090800f00aa0542007c80707d20e445b0892b00c61acc1d184d115a62d3402f8ac50f9e315444d843512de2ec45dc869f08b222f44a780cf04f217146598d55092a31ec5d186af0242015466380311a8202840d381ad173619d458b85fb18a60ae43c48a87025222e4002898919c622744e185c119a626646748453136a01d40078acf00f601b448140a192560fa403186b30d5e2e8c090894f134a09e4129825504ae00fc02e812f095616344918b788063269413c86af0436005c0d381ad0bf61d5c06e816102ba1c642c58843159e19a403680a10555005e10d83cb04f214143578017185e00fc4e687191aca162c42182ab0cd2101c112865100621634191831b186d033e3578063125614144a78ba30bba033c26a8ae101c21abc495850509aa23d439584e70fd614e42aa85570a761c5c4c58687142a149a070c4ef0a6a14ec38b8769191d017e4a7805f061a148202fc3e90e56038c495805507d20e4403186b317461abc2828121129e073c10e805f100e1cac51088f300820c3413c89cb001228bc48c80e111ce139c12a89051a9e04b4332858d0e69038e24a892b00c62e8c35788f3111e266c3b183bd0dfa1bdc2f2847b09921952070c31b0646201c1868279059a19d432f8005055a25c442b858d01c5017e070805f00de2b3a10ec94f07920fa40e7872b043a1cac18b43c9861a148210ec7eb0d5e24ac03180cf07d22e8c2ee8ae1024213345f3847b155e1bd43af8b7104390c5e357892b00c6033c5d185dd15c223d4282894f099a2f9c655847b184a206c6bf86f30cbd0b86020831682030b8416f40e39132083a03acd7d1b52136c6788b2680bf0054186827915aa162c0ae80e302662c1408085fb00ea0f241ed805e8aff0f2c0998ad112120d7c312439984520e641c4443195c21a942bf84ad0cc610c21f4c8a315f6251c4a7832517da22ec02a892b00c61abc0f381050d5229fc57a8089110222dc30c88610afa356c3ab83e9135d22ee45185d700aa253c4a3892b02162bec1928bed11e6201c5da89e91386079c2fd48b3916e2cd2451c94700aa24ac4a78325020a09e44798807182a2b24019890113861c9c50781e70bf5064e5e38193178922861b283610845227644a861a91270cf456b8ca6901f2394407467b921e19ea3f2cc67184e1f942d348878f0e24c23c7c78f16750bbe65985c518090ab60af8bc3138601c417782ac90f335a46b58855150e21641f54769803e266c26687690dd90c7e4518887063d11f62c18b0681af035c4a343a187b20d2c23e40d3969a0e82067c0d3019e1aa243bc85d1415219e5b7820f036d11f6084847c90c3015445b86190df521161bd871a82a3))))) (q (q (q (ReplayFast.packedGroup 6 0x15b46e940238046253a046c08d06d9003e4fa800e816b02d4064415187ae0542036c10500d90126024894e82e714c44a7412b8d72200a07bc5c30f8903ae33589468133039c2604095812a026204bc09708ad0296052801681cf110424740e3959e082a06fc33d07b204aa06bc27716fd0306521897c8177158c25c409d91e602740028689017333042ee85df09f102de63380e2813f12d453b409d800a1e6450b892b000a27cc4a3809f13e6253c1d08727111e23ec00289470fe61b3406b854b0aa21494357809d06ed027e407849b0a1a1fea04ecd7b1579020e4838b7c80e72ec445e85d080470c24142842d1aa611e2002c00500e6008c1db8d4480e7008c002833d129e06e4039809d04f21abc4798821111e1b6c1db859080e7008c002833d00e61624356894711e620844a7832504f202dc17e80490e561fbc44f878110cd01ce4a7800500460d3c4a381e707b20c940a8807301ee03041a684290106247405c8325023e0be402483ad0626027c16f8b2a80e7251c192800501be008c1a781e7023e09e442682fd00921cac1d688110fde35341f2808310322474255829f05ea2ca457581ad0ea5008e00283d900460f1c140894e8047253c13c800500e6008c4f9407381be251c3668541111e253c479872700e5008e00280e7111e23cc06f802301d602ec4a34073928e1b3433a8073138a0bfc0b4c9f106ed02ee04e86af100e24ac39380bb0f3a2cb443684c90c3a196c2a986490412282a075c88f129e23cc19282fd04f21cac02487ef00e5039e4a78245064209e427a40cb89022e7a039c1af096d008e002807300462142039c92b004627cc4a386cd0d66032c002894f004609e4063872b13e6251c52f830d07b201cc479811f039e201c4478bb501ce224a065c0cb1152243c0118727129e27cc414894714561b344ba40cb9252008e4a7800501be008c0028cae804709e4011800511e61abc11f824904962aa439580eb10221f7c1d581b116f2303c413882b0779008e0028caf02d233c40028249049605241ec807311e622f45d88ac509061abc08f8cc7073a16dc495880716c22ed45b48d2d099604dc0118559089605b44bd8ad919660f640958245112a31ec5628483098a25dc633898113122da46968ad30492092c0a48da90b8a15c46aa8b4d0f9e31545dc8bcf17f2345c4cc810b19a633a45a58465136a310c45c8c6f18da0ce459d80cb126a24c43c38b9b0b4905b62be80308047047c4a381e7004505a60b48005195d05a6002823f048a1cac13c890f115205a413c80490fde1cac11f8781035e19d45274169928e0274366826912ea33bc17f878082b30f04204831903a5054620e88ec82932034215412b87860a02094ca650039049e384877b081d04862f28d38823b21543dc842510f1008e4a380230061042e6338c7b112a2a12073c6cd0a0a35fc2a0864e8187030c49a40e398de31b2061c27f110d02ee37b89df0e4a122c1de40b78fee253a04ec505015e1dc2047ccc7127a01fc6694087998e17144cc407f8b0a1dac2d3407b90aa1ee44ad40778916300c15c4049864a2462019cd691ad6215456f89d5150e216c42c87db05b6125432f8c0b1239009663d8895086d006602485fa802f31ec671889c800b005c20f8019129e00140828391002e07842ff80f102b500660028331002d004e1468291128900164f78004801f12943ba833518e500163938033002e107c078800f12560e444a784e7020a078413c80050e4e00cc4a78279002e0784357810509ce0e4420f80f1001e0094009801905e601fc16d8bd500622474118833506460994363876f04421ddc0ac88ad0efa122c279883b064e01ec0d84025802e00cc08281e1072201da002c8f3100e223c635899b02b200943d888ad06a600c4002807f17aa2474118833501761dda002c2d113860cd4002822905960e2404483a70a8e2f5c41a407b8e461c6203bc0f1083e31ac1cc8d588067005c4a3808703e203c4495894f04f20c9448e83530e4e00a463585b702160562016c1470a4100761a18a18802f005c495802d1026243c5c2801d128e141403b8017006600b4487892b10262e14131407796320a2463c888f13c100ce019892b0cf600b2019c02d121e24ac4098b83003a251c1c886cd020a005c4a78321170a24bc27a8919048e00cc0d98474806720f420a81c903960f54047840d15f231941a3807b10fa03cc113401d802e253c190802d1256014c00e811d097a29fa00ec017129e0c84495802d1026243c5c2801d0d9a00ca00ec017129e24ac0168813121e2e143578bad01120b6400e802d121e204c03b85070a1e1a8435181690e6e2b743964077805a24ac4098017129e2eb404481e70642014c1fa80b7020a01dc0f3832100a63494082892b1026243c5c28415107a29645b28bf7069210341ea407782d201dc34e88a9110101de487892b0706204c5c18b850d5e1aa40b68671013a1934079853902b615ac400401d91e619ec58c850f060a2c5c00e888f0e4e31e41448a4a805b201c4a78279001e005c190822f07ba24ac27380770d9a0e4428280330eca030c0078017129e08ec03b8391064209e43668033125604140168421082e2742016c21512561b345d185dd0a0a139c11786af14a610fc04480f301da26bc2a78679088e00b4482890b0c92) (q (ReplayFast.packedGroup 6 0x31ec0548b4d03aa2e943188ce3008a0a241748a5f1afa0c44020872b01ba2d14663809d039e253c26a88f517b628f456c81b517360e7c09b81f718f62d340ea8ba50c62338c6aa82f703d207bc0828a9b128e33c45048921124e22f45d88ad30b8a09e417688291332002c18d879f119e1ecc3ee84330142050c0a0813b16c212fc66b8c5304fe31c44ed808f169611940ac8d41105a23f442d885d05560eec01987150a360dfa05dc8f506660b7a02ecd5d1aed00fe04e894f01520c441208041020a20540e7827900ba0d8c037803e80bb02a404e8105129e02ec40a403f84aa094c01f805d00e22f6205dc2790622090402081cf020a0954129803f00ba04b40388bd9007a013c03780e2815302ec04e80dd129e073c188804109aa097447a824105ee07bc0828815147a251c504872b04f20bb4054894f013a090451e89470f421e7c6c340a991c6002c332866306c612b4160806f0c8602a4068855e8177253c04e824105ee07bc0828815141209e4414821b0176016c1b182b70cd20e2205dc09d129e09e439582f703de002c46788c5024628f44a382ed1412248449388970b121c8433f867d0d061d84102809d129e09e439582f703de002c46285890e42233c414831b04360c440f48105153628f44a38a09017603f433084ad01b2162444b8159027e271a06cc19f169d02ee45b8897129e0274414831b147a251c176831105ee07a40f78105153628244908b41135e1d8435384bf02b203fc5db87470776036405d42058e8a12d43a58839040a17921c4c279114219d45f884910a2a197a038c07105b60aba04fc7f3013d0da647a890f0d0d0cee0638279129d0b4667182e8858b31ec6338bf9016e0b8215bc94f084634ca139c8bd17622e94318801714f62d2c47e89bd055606c431d845518a606b413f895718e2276c5f18d7684971ea40d68454839b225c3d787b30da904a6659889518f6319c04e8bdb15fe2ec445e81bb17d226242e085c5073e04dc0fb810b133a35542b88cf10e4e09e418680dd0a4207344f98829128e2b6419a831b064607545d28631016e32ec5088b4b08ca04a40ac838b04e608c4161824b0ab6331c6be8b6105a109ce19a8cb3112a31ec633809d17b62bfc5d888bd03762fa44c485c10b8a0e7c09b81f7021626746aa85710e4e0374541838b033e08c4161858b0ab6331c0378b6104e60b4407689a31af905661ca839714ca2a541b4833a82530c8c18d8d550ae209e418685c501ba0b1415b8cc70b16333c0378b3d18fe0aac6be881102b20f6409443838d7218321b9c14717910db60f38c8486d735d46a481af1aba11546b887a9035907360e68a5085c331bc043808f04c5086e381821b0b1223cc698429b98fe0aaa140c999053503a607483a9097d05d66338cc7016e31bc1758599011e07c4140416f96ea2ddc0ba817702de0b82168ccb315fe0e7c09b81f702162ec40ea8cd7174a18c405b8cbb199e080c1688b4b18fe119415540dd813a037408283f710290cce1b3835d02590c9e17f813085bf1ba466240dd8e4e02740e780dd020a0b7c00f894f051a2d8c005403b8082073c0828c29130a06941b5803a81bb09f406e872b018d0376640809d039e34ac06e810505be2d8c176813111521afa176c3351051037613e80dd0e56031a06ec09d020a205404e810505da03740c281870ac90bb61fb881481bb320404e82df064e32cc2e281cf1a5622f41b68bdb06662d345308ad903aa132c09b81f70216006c14485c106e635f45d88d5504fa0414569894f19e2002c40a830d11ae236c46e8b9b14020fbc50287dd01ba02dc6a08cbb0fb227545088b611696335c1a68c5305d90dce0f782f686db09f404e81051a210bb613f82ec86a726f44aa434f82620244677434d91fa35d44ab899d167a041c6a482151aba16c21a4c6c90dc10d1e58780c8865f0f84197409981322faa197c1e9065d0ce63408720866706d45308ad8836f1ae40db4327864e027445a81ce866335f44ab4327929e0a342b08727112e15344a7828d013a15840c3818505be0c342b283f707de04140e78b630016232c46d88dd0e8217c42f785eb0ca21cd41d587610af60aa218cc6fd0eb10c5e36486d312b50c4e2108386860b21543dc811d12b61b241e642f99682280a061cc53018506ae0d5867285db1e1c49942eb912a1612174c8951a2d0b9e19987cc85c30ba4175895885bf251c4a78285061a30fa16ccd551aea35dc6b48d6b15be35741d485ae85a332cc59e8ce719b63374173893105da1a443c3429b820e0a6a140c453050109de0d88276859f2b4c6a342ad95a6035a155c9bd0491089e0d882268453041c08589b514f606c45a588fd04510a6e53d8280852306b422a42099a920822144cc7b112a2622140c9b5169606c447e8277876a35d41124263820e2d2c12bc9b511fa09260d882299aea089e22a822592ae06b2110cce508c1087649b8d72842b16e44dd42118b72358a105cb25137508265928d628407335467541f199a6267a0ddc4c512ed06ce262896e836336a44e041af9b5225820d6cda912bd069e3f7891881930dcc2248aff16d21f3c5c08ba5113607dc5fc861b19a633a45a58b251ac22ee45f58c6f1906318c65d8ccf19ca2cec6a48d5d1aee1ea4626843512de260426985c11332041c4de85ed12ca) (ReplayFast.packedGroup 6 0x2c220ecc4950e75075639584f483a71fbc02441cd9aaa00ea0dbc72d0ae902a612282fc814b029405441b5861231220adc5ff02b5064e4a782790545010e0ea8ba5158a2ee45f584390326010a0d2c7d50699062e1cf81b2815331bc53d8c831696318c62d80a88313253c122817586520bf20a1cac5028503865af894b158a2d343e780e081c72b144a38ad901c502a64ce8b3d020e02a20b6cac50c65056622d87fc8277355409d415189322a3c14940e198a628d40704143928e2b642ac893e828301d465d413b998e023c0f882628273251c15c84df135214a2099c32302a104b66a4804f127218f46b840a99a9202a2094cd49042201bc0d88455151a06b2091c213088903f64a5868b0bfa099a076cd5504c5038656280e118a5038e2ac845081c32a7c25d846b01621e8a06ecc53146a12ea06ccd4b0422013c31e82150491034659e80bb18fe35042b882aa817f352c10840bb9a92084403782271aea18f416c40a98422028610a8276813b251c4a588af0e02328204dcd55051e0a6a02fcc7b00bd01c64a58c19128d01be10589bd0c7a3552036cd55051e095a027cd5506a501164a782790091010e3d184ba808306bc6b8824a807f0854658403d929e08fc216403b99e2098a01bc4830f0900ce4888bb2805722446a1400d813a00340f082f6803b35741da8d7704490036006894f061a09e452c400d801a0cea00cc1610031006e08281e70f6205b200cc1e70031003606e800d0066204c487876c802b331c2e28280801b253c04e80dd039e041440a801d003601941db805b001a007400d8821002a073c02080ba801b00ac00683548037037400a8033003600dc04e8105039e007400a88f505ee07a40f78a9b00661cac13c882903b2002c18d8a650f661ebc403888f176a0f7c62e82bf071d00de4038979111e1bfc60d8d0915c1006e00a88f5013a007417b8105153620540e780410482006c188804103d2073c08283cb195a00ec0d2898503a610a409d89191a5212fa00dc80705bd005600a801b076e028200dc09d17b628f456c81b5003a2d340ea801b099604dc0fb82891966170400a810b01ba1cac0198cf10b8a267413c830d1aaa00dc0828b9b025100de6a088a5111e041c6638a7b169623f44de803707622e6c5d28631016e32ec6678b3d1a9235746bb81af076a06b43d48d711ad235ac1d483a7007a0bcc04d403781ba02745ed8a3d15b206d45a681d50036132c09b81f7051232cc2e085c5133a041c6aa8d7d00b22d8466b8b9b04e50056678830d1966027400e82f703d2041454d88151aaa073c11f8d7d173617144148043002a01b4614803f006d010e04e8bdb147a2b640da8b4d03aa006c265813703ee0a242e08ba50c62005c4ce803301ba350440388a5020e331c1398cd716c2050c4c38856807f0d7c171401d803a010c2a6401d808600741db80a0803b027451e8279061a22f45d88ad9036a06ec5ed804318ce2fa463d88951312225c6aa80330e5603745698cf11052011404e88290636225c17b81e9020a2a6c01981d9007e29941d5806f003901166a0858911e6201c4528d31106a03dc1ef870316c201c46a38b9b0672132c5638ba513aa2c6c0fb8631033e12fc5fc8175055e03b44238d7c803b1cac40387b507be17bc00e881110f5010e04e82f703de041440a8a3d128e00cc06e82410086208402d8363085223cc09f88e1086220841c4881a8087027451e804305ee07bc4a382410e5609e400587a10f3e361a021c033013a28f41768279047e0bdc0f481ef020a2a6c40a872b039e20a400580370b1223cc403889110f6083c69888350e4217240db81fd0cfe0eec38a4037863601041e581d9007e29940378acf009e00740a081388067027451e894705ee07bc01989e71152243c39582ed069d00ce04e80dd020a2054019804300ca0edc02d8037013a253c0228043020a20540e7802a806f00341aa402b861a0054199836506ba0d8401b813306c600ac15940438e5602744a782f703de02fc3958033008a027417b81ef147a251c46787dd00861ebc50480a8817f09e400540a9911e28dc5278a3b114d010e5cd809d01ba253c17b81ef147a251c13c800b119e1f744628895117a2ec456c81b503762f6c6338be918f626245a681d5099604dc0fb8bf91a2e1714659810b133a0bb41868d5519e228240828ba5025218c46a080b7111e041c65d8a11169623f4054804301c227541558d7d10d612d45058a3b06ed02a6447809d01ba28f44a3894f05da0c3413c8d5505ee2824082809b055635f405f886b07b22cac25a813b10ee12fa04dcadf13aa2a1c2458071090a15ea022c033129e01141db854d01410116019809d05ee07bc51e89470e56026c02240a1813a0c3413c8105102a016c03282f703d2073c06e800d06aa2284050803706c502861b0836706ba0d940ec82b1027100361ac835b049e062c126800d0311026e44b894f141209e400588cf0f5e07343ee848701362b82022c09d147a253c17b81ef128e1cac13c800b119e1f7404e894f05ee07bc13c800b118a225c02283ab17e1011604e894f10520c3413c82f703d2041454d8a09007e2cbc263870300e20abc58d819e807f0c6c13c81d9153a29940cf40339412073c02080a9007e02ec01f809d17b628f456c81b5129e2e6c1cf813703ee))) (q (q (ReplayFast.packedGroup 6 0x7140f787dd141628ec5274251929a217c02788db0c02223c46c88c7144a19d44338c3112f905a602788d902d2041455081e3129505a64a68613129a013c46384e7124e223c4a38251129e1c9c1518285138a251c33a860d0d260bfc0b442a393b2144c28c82a30caa1bdc3c883bc84a3013c49388d111b2231c4a681f310be09445128b8d0fb9094633a8727162507ce44784e70c261a4c39387dd0cea25f424286050ea21c4c3c88cf882bf138c38686e682ab22a4447872707ce1b740d341098616074469d409989ae18b44d88b4d0131013e4a7804f0b6e19d44a682e11296223c393804f000a0424357894708be141416f8cd08213252c1ec81f3050a0944084800511f6079c15289b7063a07440af89dd02aa03cc02a82a107c623cc23e8b4685c32534027894b000a1c9c05cc8f3017200a2008cb1d00222542151c2a30a7106663c3825c81ef119c393849914e61c2c295404f85c20a3407b8337128e013c0cc8419129a0fec1a28669115e161c05780ab111e201c59f84990ba62edc4e384c91a6d0b863938059009d0a0639f886683331c9c07b8337009e0a0465f828d128e253424f841900b2044c1fd866901ca122c4c78199115e1dd45458c728273029c09c42d9928e1fcc24f80ad14ae04e6058813885330a3420c83fb066e251c245849f115e1dd459b8a8b04620a645cc41d98fde011208fc4e10d02279207bc42b0cea07644a6811311e60b640ec811f050203dc6aa829d01f903de027894d1a0e0a0439388af01ee24443f98cf481ef0a04027880701ee2d3408f8cf1111e1c9c2ac894d050a076408988f31a822b1401b8b5f17622f6c66385c51736020c5d28cb30c6202dc5f28d4905c2012430987ef0c1a1e0452742e1973622f45ed889518f6319c5628ad901ca0d1c6b38acb0f590b664a386130c1a1c9c14281d284a30ffc20583fa83a7223c0e98d6683b3013c3938058823f013c16c894d11e629e433a89470da2047c393888f01ca122c6b383bd0fda27143f386fd0dee0ddc32481d90c6a182c30786390e522eec573825085b31c9c02c404f92960b640c1804e85bf1dec245864918590b66027872712962e240144269890a08120ebc90f03ae09a215fc9471ace27141bb849502e106960588616825b352449a8211127204b40378d771465013e33a804e812302ac393890f11520242027c04f0855056634989e6809f25344a5804f14f20a0408f872711e6223c40381591642251c3f987c901ca122c6b38777138a12541bb415998ce25345ed894b158a120c5b082cf009e29e456c89470ab205b40e1863118de0a0463d84cb026e07dc5fc80b700fe22540d98be91312345c12a8d41011e114c2e28cc7050a223c479811f0e4e22f45d88b9b049a09fc3c38cbd19da333c0418cb3126208846a480e50916359c1de8cf10fde2714381893506ee05646aa8b990261065e6338bdb12962b142418b61059e2b644a3855902da070c3188c6f016e31ec265813703ee2fe40478cb3197604d403f889503662fa44c48d1704aa114c2e28cc7111e23cc39388bd17622e6c072824d0916359c13f83bd19e21fbc3c387030f1e24c46a4893502b332cc2e289470ab22b6456288fd00de35746bb821d0f5217b41da82870c7627541a382db169e2d32072c6130c19020e40388f30e4e1fac2fb86871512154426e84ff12161fe2027c675085635f41408727129a139c44a8c7b17b6319c562848312962d8416784cb03662fa44c4813703ee2fe468b8bb11a82071c4478807005203946aa8a15143622b4387894715b205b42ac81c30c6231bc05b807f009e1204281849b027e2e2c2848b4d19662b4c59c8cbb0f0e095c499808309d233c457e83050349020e140894b111e1c9c4038a1b0e1e2ec45ed8b6116721e1c6598c67129a2b1424182cf15b2251c2ac816d038618c46378c7b099604dc0fb8bf9016e01fc44a81b317d2262468b82551aaa22f466385c502b1013e4a5888f0e4e201c50d870f128e22b46a0894d009e201c44787eb0dfe2a2400f831518361d74376404f809e2444233869709d20a4c0cb881714ce020a027c281129a2f6c4a58ac509062d84167888f0e4e201c50d870f15b2251c2ac816d038618c405b8cb31976319c6378d55112a31ec26581b317d2262409b81f717f2345c45e8bb1198e021c04784530b8a04d466788fd1736093413f8787126208840278cf1126905665cd81588107020c3648b011acd0ade2c184cf1a6d0ace5cd86028033041400c4135998e171409a41c78e4e071a158c6ff11fe160c2c3846d0571058637f8807111e362c3f588ff0dfe223c51c8161163e0302062caef15da03142b384e48243167c3688120855f0c8405442a387021c4a14dc4851496289c1a8428182e60a0444788070e4e1a62140c94b04fa2534479888f020a31e4309860d0b1e0f9a13bc681131906965a581a484e715c46a0425d9266298a12bc5c5142109562e2899c84071fac37f888f14721d241de404b8096252a0acccbb199e080c2318465126208840ac41618fd62024405829302af1cb460f404b82c2012c0ab4253928e156456c8ac5174a0ab4075412f891a04ba127c4f90985025e2c08096849b05b4303424b91fa0daa04bc5c9012d09263d388de844f0c8455582fc844b09fc4fc82e0840b154c0ec41fd8aa6) (ReplayFast.packedGroup 6 0x238457d888f1afa33c44a78bdb16ba00d4190822f07ba05bc16e81670592022400a81e70e8204542fa401598ce22f45628483176206ec5f4894b16c20b3c265813703ee134c4e8890f1aaa242c2738d41128e2b640b6855918aa18c463784ed0b320c4400a89d5023a09da188c48312962d8416784cb026e07dc6338c6f09da2ec405187e5196622c42a68b4c85e723cc447849913be14aa06bc0d718aa2f6c36c82b2809723cc0a6804a85672b4c159428381620482025c04b076e0ee44a78279111e23cc07285a107cd04e624c87068097013c02581391802251c233828309320a7a16cc72705b10a7e479896b0f4a1c1a141c139129607844c7420f911e28942998b1305721cb42c1820e8273012c0278821111e139c479891112d6229457d87a50f4e249c09c8b6d023e1c1c39682e10902295c63c87510f221f2c4f2413980962444447894b020a1c3c4a387270fe60afc052c139149a14fc2678551149a2e3429c4073809e2d146598bdb18ce22f45628483176206ec5f4894b16c20b3c265813715a60414387816d18aa01cc26985c10c62028c12a8c6f114a02944fc8cbb04ae01b2052c16d117a2f6c13f8b9b18a5012e6be8821129e012c052828318020bcc1418d7d00960294393894f045e107c529808904f226e463c8c01128e208416e88f3053d0bce0f18aa10ba6107c06642d397ca04a2066c8f31a0e03340728947093e1c9c457888f05c2122c08185530be608c40ff82c90e26311a157c94f03f61b5c27a429f96da07ec5898299899e154452e42839afa012c052894f104209e447981e30e4e2a84111894703a60896309860c84472a843938b6d1a0e249c44784e711e603044e287e703b2033446787dd05c20814304863912e50306393888f11e60f9c0608b8f1449085e63388bd158a120c5d881bb17d200dc265813703ee134c5d2863118de13b42cc80b10d021e8c55b893f1aaa08920fdc48510be181438941cd94960b820e2c4cf0aa2137434087dd122e0b7443440c18e26184c06040f5820a1c4c30980c18dee03d430680c0814b02944a581e1131d02965ed8c67158a120c4a58b61059e132c0d98be9026e07dc269804f1762249c41085c5198e223c2738cf111e6350456981050e1e251c56c816d0ab2070c3188c6f09da16644cc8107008e32cc0518a7b169602944a788210b8a331c5ed8ac50906252c5b082cf099604dc0fb8c67020a1c3c4a3855915b205b40e18631008e32cc0518a7b03662fa42698c6f09da16644cc827918f201b2052c0b70e4e2f946a480d9042224d4037893103621e1c22a88b1035a2d344ab86b9091216242488d750a12185c3dc8621040901b6117894f064233c45a58d41020e04143878947009e249c13c888f11e602944a781050e1e251c0ee888f09ce23cc6a085030a02263c30988b514b2355c0f481d1060e01b430681bf090a288a052c85f014a288c54381cc814b133c2a884dd0d02289448b86c105ba07144348b40808f251c493888f09ce23cc26a87eb18661bfc10b83150b061cb451b83bd0406088c3c8855109ba245c46986b5008d012e6be804b0e4e0162025c821030632cc025894b03c22f6c6338ac509062d8416784cb03662fa44478d41009e2b4c0828a99180207740e8894715b205b45cd855903862b1c26b81f718de134c276859912961714663882119e2253c633841f02b631ec44a8727014a0f7c6b48d6b0dbe113c0fd404b99e23504663804f104217140c18cb317b6319c562848312962d8416784cb03662fa409b81f709a617044cc810713a2243c6aa894f04f223cc56981050e1e05b462a8631014629ec00a8b4b1ad235ac47e837d07520dec1bc806f03620ed40d689571aee35746a48be5016e0c840258bf483f70e94422415b929603c420f815a8307252c02788f31866160c082870f128e055e3f588e1062a02a60ab8ae0809f02a4495804e82d3029c0588c0c827b011c1de40a9929a013c46388d902d202a44a781fb015e02ac2c3888f176e0a02054c94f027a05a40278c0101520a0c43982d9030504f615782828153060c0b48283009e044c4a680a9129e21cc4638613027a160c0c0829883070a0c0b48183129502a64a7832101510a2e1458085053e0b4a141c04f11b20a0c0828aa103c6252a141c94d009e2364141816917910a0e4a581e30ba6184c09ec169009e253c6008947093e1c9c447828d11b6231c4a682f3099e154429c87130e661bdc1418655077a1d6c09e42f38e4e223c4a783e709161fbc2f98918819b251c24f84990e4e223c68386010e0e1bdc14183bd0eb6033424541f384ce078a0b4c67502d106fe3a8874f0f221bdc67d416982d2013c439804f03e605a40ec88c7022606fc360860d111e359a0f9c947009e253c146816910d621cc432894d11a2231c08982f303e627140bc848b154e15e415c82ff096907ce0b48113085607ca182cc79064d0bde63c82ff115e337a174c88f05d105a6215816884671e4453e823309710bce3ee81ef08350ba607a875110560b8e3c8873485c3282c15c86fd19c10a8e4478c3b1625094644782be82d3013c46c8169131e079c4a582511542078a128c94d02d2013c4a7898f03ce07bc468894b147e0a1402487ef111e231c309860d07cd07ce4a6804f111e249c46888d9118e07cc42f82510d82)) (q (ReplayFast.packedGroup 6 0x1fac4a7801500e604243f78045128e127c39389c515e622bc13c88f319e2168463c898f12320bfc0f781e107fa17cc18d855b0a3e02243bd823108222f4c0258113076e184c0d4838d01820b9426c86e68097331c2e28cb317b62b14241898f03c200dc2658ad901d6226c0fb810b14f631ec44a8c67036626044c485c104aa2d2c2328b5f02da251c393855b03b607940f7849f115e156402788f31afa078c55085d30c262e6c0d480990e2a02dc386804a822303343f78045128e01cc683809b8e4e253c13c87e70fda1fbc48c82ff07fa17cc00484dd0efe1d8450f848b120a149c317855d0fb612a2039c94b020a2f244a58105019a1fbc022894f04f223cc0398d7d02f21c9c44789470fce27143f687ef0c262e64072814d06ee011c25a85030a02144c436886b0ea901ce066894b020a077456987eb129e00540848cc70b8a2f6c3f78045128e15645628ad9055a2d840b681c30906132c44d81f718ce32cc31880a314f606cc5f484d30b8226646788b4b08ca013c393888f04f227144798c79037a246405b81e9063601cc072814d01360c141bb40f58ba6166a066c0cd0222044c479888f0c2603d2088c8f303c6223c550861301eb18340a683e6819b252c479888f0e4e02be3c081050c26163c072836e80fb223c1748b4280c312644798ae102a2189c03e82dd0f81012e5f2809a802b0054600804b00c202bc4a38467100e0bcc16c40af82e6018402580151802251c233806d900e1a5c0f94061802a252c0828bc88097201c44788f3009602ac0578587176e0a02025c94f002a3004025841f00c201b4089880716da0332060c8af0e4e223c24583e705fe2cda036c94b020a2f22030cd7d0096225463d804f100e171466380151802251c2ac8ad919e235045ed8c67158a120c20f806103c616ec55085d3169a110407384cb113606cc4c081f713122fe468b899900da1de456f8a971aaa32cc114406d900e012c4a7801518020332030c015129604145e4404b929e0c8413c80150096107c1178a53010a01b4088810d16662aac030847680db0054117894f083e294c042832104f2201c447894f002a30044a3804b11e631e430982fd055e2aac572886680c301841814015900e01b402780151a0e1654488811f11e6238c3d287a70182013c036891111e6238c3d387a515f61e4c00a811f129e341c2ca8139128e05d43958c7909ce249c15187910f962792060c48b0e0e22bc5fe406d91e605344a7801500da013c08a81d901822b6c44a8bdb18ce22f45628483176206ec5f48c7b1312263c0f38037099604dc0fb8bf91a2e077c0f6804506160c1c683888f0e4e171c55b828f1aaa0c9417e827919e223cc6a081d301621e8c2e68631058a2bc411240c19a0e2db4403849901ea00d408980c0822b1c9c683880704f22db444788f3128e126401a80f50226030406684210fba053c17082ff14a903d66838499006a22bc40381e30446266a036c015129e341c027827916da2f6c6788d41064208bc03681890e4e29640ec8d7d131e0c2c18381df03da079c5cd8675051e030c56d821703a5030e403888f11e607ec0e282e0814b251c5438c7903f501b600a894f1a0e251c190822f04f2126401a81c518f2223c1f34035900e223c47989df0a56138c5584015900e00544a581050e1e251c3f984e9122223cc4478727006a0294128404783fa251a00ac80719e235046638015112a2f6c63388bd158a120c5d881bb17d2252c5b082cf099604dc0fb84d318f62fe468b804f0b8a266408381050e1e251c56c816d0ab2070c3188c6f016e023c5a580d3008e35f46788c6717b6252c562848316c20b3c4a781050e1e251c2ac8ad902da070c3188c6f099604dc0fb801518f62fe405b808f1696171413c8cc71a822b4c036892710ea01cc6a480c31aaa05640aa406d809e253c4a581050e1e251c00a82791a8227444878d5500da065a069ccc71a821de456f8a971aaa26d45f2824a8187013c56985591a8222545ed8c67117a2b142418bb103762fa416784cb026e07dc2698c7b17f2345c4cc81070e4e223c27388f311fa01bc6ae8d77035e11540d687a91ae208746b48d6b0f7224d442d80c30e4e223c47987eb18662a242c1855d01ea0b7a061ccb312621e1c4588b4d0d7212242c4812b0a12188430b4073998e2ec45f2878f0a9a034a036c8f31866160c0ab4047802a22546338bdb158a120c4a58b61059e132c09b81f718f62fe4082870f128e156456c816d038618c405b858518de22f45d881bb17d2134c68b8cf11a82013c023877915be04ea023ccf118ce2f6c4a58ac509062d8416781050e1e251c2ac8ad902da070c3188c6f099604dc0fb801518f62fe405b808f169635046638895117a2ec40dd8be909a6345c02785c51332041c569806d008e32cc5f280d91736030a036c94b129e041438780151a82013c13c89d10306243c6aa8196802b013c403801511e625ac0408afb18f201ca01ac0ab015e19fc0d58a0a802b253c13c8321002a091427a4015809e253c4a588070b8a331c5628bdb020a1c3c4a38ad315b215642418b61059e05b40e18631062229ec63388bd176206ec5f484cb026e07dc2698c6f09da166412a8d7d04f2005463c806c802b253c4038279129623cc5da832f002a0c2c52c40159296274447987930842) (ReplayFast.packedGroup 6 0x2aa433a8cf100ae079c250860d03a50296190827909e9015e4a58ac509062d8416784cb077e07dc6338cb3129a2e6c5d28631014603ec0d98be909a617040438b4b08ca31bc33a88bd176223cc40384e71afa251c56c80a10ab209fc613803301b2038404b8d551952243c5a689d10d721c84493860d0d0619f43c88043160203ac4454043911e0f9a00ec94d11e6201c2738015129e007402188a5124e015c395824704862aa44b589110cea2bec08f8c7905461e443e589e480af253c19082fc8087015c00e894f129a23cc0b98807111e35042738bdb1afa32cc00a8c67158a120c66385c504f20c8463c84f51aae091c12184431552249c5d88b9b117a19d4117839f03162ef45f481f709a617044cc80a515b602cc35c85170a222d343a7820d0ea2010c3c880a31a6e03ec4118d6b007635545f7859f121e328a059c675129a23cc447860d07cd015e00e894f129a23cc403888f00ae02cc0ba872b048e090c69a896b122219d457d811f18f20732059c173129a015c00e894708ce01b202bc01d19e2253c4a688f302e6201c4478d4117b635f4659801518ce2b142418cc70b8a09e419080b30e56091c121844315522ec45cd8675117a08bc1cf818b177a2fa40fb84d30b822664083805703b2292c17080b1099e1e8c5f88b4d08822e943188c6f014603ec5a580a515b612ec13f8c2705a502ce4a7832105f902964a68b6d0da2030a02bc5c5198e32cc6338ac50906062c5f48bb1073e253445e8bbd03ee134c2e0899902e6201c1178b6d124e23cc4478d4109ce35f44a382530da218c40e280c301460b8405289c50fce03ec2a984930076355455b8233105e29f200ec94f129a23cc403888f09ce00544a5801d114a249c08a872b134e25ac57d87a50f4e044430a805711e6140c38985830166145c28887510f22194a059c67511e606fc242874c80af251c0f3805301660bc402b84f90df603541e74111929a0074479811512d62bec33a872b1296201c447811114b2079c3f784a1053605a4170411199e232cc5ed8c67158a120c4a58b61059e132c0d98be9129e0454123801504862aa41df81f709a617044a68b9b174a18c4051825518de05cc00e88f312d62bec33a8bb115a635f463c8110822b253c19082fc8223251c274894d11e625ac2338807111e217c10786b9139e2d3459c8c271976095c07685510d021efc48b401d929604144a78015003a265c0ad401d929e0c8413c85c5198e2f6c6338ac50906252c5b082cf099606cc5f48ad319e225344798173111e35046be8cb317620efc0fb84d30b82266408381110c2a355c5cd8675174a18c463780a301f62d2c00e81e7094218346b3401d9736253445e8cc716c223cc4478d4109ce319c4a380a10a06140413f8c2717ca036400e8097124e038c5a684890d7206fa088ccf11a8217146638cb317b6319c562848312962d8416784cb03662fa41df81f709a617044cc8107129a2ec44a7827915a605cc4478d7d022a1cac5cd8ba50c6231bc05180fb169604440768c79149504564a7832105f904465cd894d117a331c67888f317b6319c56284cf02d22fc45a687cf18a609fc6138be501b2025c071810d83ce1282076cd41150e218c07640fb998e171453d40f9932e14b455440bb958a251c56c8559097502865b0894b0499025e66382ee80d735746bb81af08aa06b43d4821d0b8a24d2031cb4b08ca1e6c6598bb100c61e9c4a38727111e1a5c244813f012e173c28484f91aaa160413187b910aa01ec18b86b71a4207ac6a84063969a2ce43c380ba809f252c357892b009e251c19480530142252c0278947122224ac3c982490f1611ec0f38a7f1102022445b86fb01e6066c33986710c96018c150841300d5028657a881f103a0a94149847b0542018c354404f92561e7423385dd0bbe09b200ac04f002a253400285b7129500766a48211014201bc31e81b11aaa0072027c015009e1e644a640f782ee168a00ac0151299025e4a3813f0e4e201c34b87f3122212244548711012e1c4c07b80470b2e283207bc24f052503365a58be5019902ee12e8933017503be16e8b5c81d717a418f40e19696033623280c598fe0aaa057cac50132031426b4015900e005203bc6d100ed02460828bc880ef127c457872709ce02442a18ab713ce125c03b87610fea14f424284b90c7231da025cc2704fe16ec07040338ab222f45d88cc718ce2b145f2878f0a5e2d3465440158066012c4a78015009e02bc600894701d6013c025894f002a00cc05780ef021a0332077c04f009600cc4a78015015e03bc06640eb81ee0b62066c94f04f20c84117822705162962057c88f09ce23cc4888b6d12d62744683811f15f61e9c27c89270b2a1cb424082f7041a1d3c3a882b9104a1e543cb879101f203ec4f287bd022e34ba019c94b020a2f2401940738fe61c9c34b890d012622a40988293013e27dc2c985728067012c02788f31222238c2e2803319662f6c6338ac50906252c5b082cf099606cc5f4813703ee134c2e081050e1e251c2ac816d15b2070c31880a304aa02045d88cf1111e01cc027804b11e62444471894b129e2bec190888f11e61c9c0d380ae80e702dc3938cbb04ae2d2c23280cd1aaa034449980730f0d03364a3810503ae056415f4073929622f45ed827f1736181a025c111019a)))) (q (q (ReplayFast.packedGroup 6 0x2b14241802b169a110426589470ab22b645fd81c3113607dc0858a7b112a31ec63381b317d226242e08999009e223c6788b4b08ca09e44a68015006a05ec0be8b9b102202bc05b80d300c2359a01acd410226251c4478cf109321c9c273849f17b618c403b8b6d0da2171c05b8d55006a2f9463f8d671a92133c2a884dd0a821f746ae85a9053214a438982711aee007427a821f0c0a01ec1d8848d0a2e015c1a4408b9afa01742b88b9b015e02dc5f280e11aaa1b442e3859f0cea34e46b3407d8c6201dc05b8d55019901762e28cc7002232cc5ed8ac50906110426589470ab22b645fd81c3113607dc0858a7b112a31ec63381b317d226242e08999111e33c45a58465129a350407680b1173602bc05b8be51a92084403781b108aa06b409089571aaa0172035c02b0ae21714663801119662f6c5628483169a110426589470ab22b645fd81c3113607dc0858a7b112a31ec63381b317d226242e08999009e33c45a58465129a2ec43188077117a02dc6aa8be518fe35d400e8d5d1a96025c3c3827f173602ea030c9470da213742d484f480af18dc32c405392962b4c5b089470ab22b645a68bdb158a2e6c2d1404f998e32cc0088ac5128e15640158b4d15b2252c5698bdb16c2113405b8cbb199e17145cd85a30f0e24c411084830882132c5fd81c3113607dc0858a7b112a31ec63381b317d226242e08999026a119402b8011198e32cc56289470ab200ac5a68ad912962b4c5ed8b61089a02dc65d8ccf0b8a00540298b9b0b461e1c498822102fa05ec241844109962fec0e1889b03ee042c53d889518f6319c0d98be9131217044cc813508ca33c404b804f0726350202bcd7d01b233c404b40538022331c6598ac5128e15640158b4d15b2252c5698bdb16c2113405b8cbb199e17145d88b390f0e24c4110894d117a120c22084cb17f6070c44d81f7021629ec44a8c7b18ce06cc5f489890b82266409a846519e2025c6a58211009e35042b8814b003a2e6c3db404f9a960844037893900d635dc6aa863d0039010626e82988057253401584890d72225c2e180b50e4e16244798c410c560694506402b929a12244a58105112e1c9c01581d903ce1d440e087610cad00ae008894d0026251a00ec2150081004e2448727112e142427386b90b12201c47987b50b1e060439084c913a6283434186a70dee081425a862104de00aa008c01d009e25340088012809f00744a68013163a005441e894f000a252c1c88947125623d435780bd0a0e2bd45da822f191e19bc0678c590dae10ba009c013129a00745a28015129e296c2da4013929e00744a6801311ea2db40218ac901de189a017c31509320f8c5b6827900c1004e00e894d002a252c009817f11ea00bc3cd8a910842243407c815307ba03c41158947070e119c1a08160805f004c4a5810507ba107c53a85ff129d004e4a780150026296c2da4013929e005400e894d168a004c0178947141223d437f888f009e355415a890f03ae010c2c1859d0d2a20e453388710405013e0098927003a253427388f5129613543f586ff111e013c0f38727094228e409e404f97b6252c562848316c20b3c26583bf03ee05cc00e894d168a2b4c2a68b4d0f9e31543188c6718de13b40d98be909a61664043804f0ae233c45d88d7d128e2b6459c8c27011e03845cd8032805f08bc190894b020a079c1b6805304f2064c52c8a9b038217ec555808b02c600bc62c891d083a0402009c015129a00745a2822f064223d4403894500262ed402182c705e200bc55584f4809f00544a6801d107a223c37f88ff168a201c4a78c1b00862a44313842101dd010e3f587a1015100760218173003a24ac4a685d70d5e332c57a8258809724ac05c4043808620f400a4043803a05cc4a6894b000a013c4a7401d803a20f400a401d929e005400e817d02f62aac19082fc803b253400e894f0086015c1948d5703b22444273888f11e622945b6896b124e1f2c27c80cb13c9010e00e8cbf00ad00764a78cc717b6319c5d88ac50906253445e8057003a05cc659807d03b21c9c6788b9b073e04dc0fb804300fa09e439381d90642015c4a686d1111e19d411781c51acd010e56d80a5006e2e943188c6f0146012c07d8be50b8a331c6598bdb18ce2ec45628483129a22f40dd8be917360e7c09b81f709a617044cc8d7d0ae223cc33a80e11aaa167c4878bef1542010c2678681191502ce562844117f61f5a052c72703b2079c250888f11e619d43068d6680fb09e463c8279128e253402b822f06421b445b681fb038a19d45274057802a253c02b817b02fa2aac19082fc80af253402b894f11e625ac57d80c3134e069c4a68057018619d439588f312d61e9c3d288a5124e252c00e84e700fa04344a6817300ae33c45ed894b158a120c5b082cf09960efc0fb8c671966253c5cd8ba50c62028c63788bd1762028413f8c271976095c0d98be909a6170412a8b4b08ca35f456988f30cea034449980a51aaa25ac3e387a70f4a2bec44780b303de1284306815480fb223c306807d090a120415c82930dfa160c17183bc81a32e6c4a688bd18ce038c02183831699030e4a68057129e23cc4b583210b6502ce4a38817084e1674420872f036d029606886110e4e1e0202bc94f129a23cc00e857117b6252c0b9801504f2029439582470486) (q (ReplayFast.packedGroup 6 0x2e6c0c381851a16094c31880b717ca006c4a38ac509060e7c09b81f71966042c07d889518f6319c0c58be913122fe468b85c513322d2c232894f15b20a7445e8bb100ee03f40508ad304fe1e1c04b8d4b04220e4c018c015001e05fc008894d00ee2d842ac88bd17622e6c5ed889518f6319c5628d410c7a004c03789391aea2d3421e8684805723cc01a401b929a003c015801b003e23d426a87eb09ce266c4038a890c4e22b43438237094d006e0158d7d1aaa003c00a8cc70022225463d8bdb18ce2b142418b9b03162fa44c4894d02fe0e7c09b81f717f2345c45e8bb119661714085899901f633c45a5846500361c9c02c401b92962d841678b23016e2f9463f8353012e1e1c13f80a1002a003c1f8894f0033252c0f382e7020a006400d8031149218a41e9815d03a217ec16a804d04f62032015c015001e06140c3802b1a16251a015c015001e06140c38011129a253c0158083062a00041c9894b115e3412015c015001e061c0c28011129e20441fc802b0f860184013402b802a003c0c381850022253c4088d55198e25340bf88bd17622e6c5ed8ac50906252c5b082cf164602dc67887c317ca2b64050827f0f0e025c6a583930b8a32cc2ac8cc7129a0054007817f117a2ec45cd8bdb0022225463d8c67158a35040098b4d15a60d1a013c94f0cea030200ecb4b08ca0072007c00f129a23d426a87eb09ce1c9c51c8a89100e1dec3b08b550dc61ad42c184eb0086238a007c00f129d0076094827301c1003e007894d11e600ac0278015004e05f40bd801d10220c9417e404f80da1e9c4b5402b8cea00544a6801d004e265c4a584a10056223c0ec83e6805723cc3064027801e2534479896b0f4e00443938911004e0a7c08f849d0cea02b2013c00f129a23cc4b58afb0e4e00744a581e7094200d200ec947001e007467880110e4e35f44a684670ab22b646598bdb112a31ec6338ac5090601b434b88a5100e252c5b08927055a2b4c0b684cb038606cc44d8be903ee262408585c104aa013c06b80b71976095c02b85710056355401380e100a6066202bc01119662f6c562848315b2251c2ac801d129a003c233806d12960ab42658b6102da070c44d81f70216095c44a8c7b18ce06cc5f489890b8209546788b4b08ca22944938807111e23cc34b872709ce35f46a0812904ba1e1c02984890d7216242e78721098e1424433812b04b61882027ccb30022225463d8bdb18ce2b142418ad9128e156400e894d001e119c036894b055a132c0d98be9131217045b0816d0386226c0fb810b04aa2b4c4528927100e23cc34b8cf109ce35f4318891109d225ac05b8cbb04ae018c5a58d4108ca15c4027894b020a201c447872709ce122409f85cf0a120a4c43f86bd025612cc53e88b702ca0be2027c0530f0e09740628d551a7a22a461e80730e5e299a015c8070d2e1c9c27384670fe6024c536807305261a3c15b40279296041444785cf10fe04ac45b89e2803b003c4a68011128e1c9c27487f3114a23cc43a886b12d61ca425a87bf033a0a646b7400f802a00740078325009e05f40bd8997115e253413c81d511e6201c17e88110dd62a840e086c100690076027800f04f20c940ea81d900562d34663894d11e6223c40385c719e20bf400e8571004e076444785c711e6044c1e280350d82273c69b858d025e15ba013cd7d03c62a84013859f121e2c443608034804f1714663801119662f6c56284410906132c1df81f7021629ec44a8c7b18ce06cc5f489890b8226644a68d5501c22f9405b863117362e9200ec5c5002232cc5ed8ac5169a110424184cb077e07dc0858a7b129a33c45a5889518f6319c0d98be9131217044cc8d4108a6015c6a08cf103b2223c2e388070f0223cc5ed811307622e6c01a8281174a1b042c6863116e6009c05b8ab710622f946aa8d4911fa357400e40579afa04a45f280b70c622e6c5d2404f9296003c0f3894d094209e419281d511e600d633a860d03a5003e02785c5198e00446598bdb158a120c0158b4d0882132c4a3855915b22fec0e1889b03ee042c53d889518f6319c0d98be9131217044cc894d0e4e22bc4038cf11696119401a89c500ae35f40f1805d0ae201f45cd80af016e2f9407080d91aaa025c20f8787001e2b2c10285a30c162d7a02ec011009e015c6be894700562d3413c805d0156029c060400f8022251c24f894d002a065433a800f09161dec0904057806a013c13c894d002a015c0bd817d1022168202bc9470da2026a00ecd77003900d62e28cc7002232cc5ed8ac5090600ac5a684410996251c2ac8ad917f6070c44d81f7021629ec44a8c7b18ce06cc5f489890b822664027888f19e21c9c4a68781011600442e28cc719662f6c562848300562d3422084cb128e156456c8bfb0386226c0fb810b14f6225463d8c6703662fa44c485c11332013c6788b4b08ca253400a8113006a15c4084806b132e05ec0be8b9b102202bc05b8be500ae00540bd817d10222e6c4cb81090226251c393849f0ab22b645ed8ac5083e272419e81330726043c5af85e70a420bf41e882650b46072c18385f304621aac130871b05aa1e0c10c81a30119015e3c380971a9608440a5801d1aba355420f89c9067a04cc08785e70a420f441c281cb060e2f7438d82d5031a023201ac0110e4e17146638cb317b6) (ReplayFast.packedGroup 6 0x744a78309008900764a3801d00260e444a6401d929a201c5628483004e00dc2658ad9128e15642e6889b03662f6c0fb845916be17146598013198e35540008ae3129e33c463d8289061209e445785c1133200ac6be802d04be2d3401882410066107c00e816d17b6251c2ac8ad9158a2e6c04c401d802e00d407d8d41003a048c5f28079010a01d45cd82cb01ed00d6000894f0026009c6aa8bdb15c633c41848279128e22bc0158d7d100e00b412f8b4d0b8a331c6598ac5090600dc2658ad90ab2173444d81b303ee116414485c1133231ec5af801701f6007401d8be50c7601d45cd85a2806717146638cb3158a120c01b84cb15b2251c2ac85cd113606cc0fb8459051217044cc8c7b117a2ec4318801701f600745f2807504fe2e6c0a1402d929e00043958731013a06d2015c001047e0bea013c94d0002004c013802b037235f42e28cc719662f6c5628483128e156456c82ad09962d34059889b03ee06cc22c82890b8226641b8894f061233c463d8d55117a004400b80fb003a2f9403a827f173603745d8802d012100c64a7827900020c2417d401197b60042015c8af128e127c36885c30b7e25344a7827900020c244a3802b03720002015c71d0e56128c1808d0c804f2b8c00040138026252c002894c80370c3c5a440138026253200acc7b05a1004e0008ae317b62b14241894b16c20b3c26581b3129e0c240228ad902da251c2ac81c3113607dc1f98289002635f463d801519e2331c6aa88bd0baa2d340298ad3020a113403a8c7119c6023c03f859903e200743c78b9b00be2ec45e4894f04f20c240a382fa802b005400d894b0121006e000894f061209e40a382fa802b004c6be85c5198e32cc0008ae317b62b14241894b16c20b3c26581b3129e0c240228ad902da251c2ac81c3113607dc1f982890b82266463d8cf11aaa2ec431888bd002e03ec00e8be500ea09fc5cd80a0802706e4000401185661b62007cbb1117a10da000c94d00221c9c000804b001d0046000894f002a004c13e894d111e1c9c3578187030a19d400c88110021004e4a6800f0f320002008c5a11acd003e000894d000a252c393892b0d5e02f447d845c800319d4000894d111e003c37f8d031a1223fc26a80a701621a041588652801f004400a800f129a0004009840502fe0fc41fc83f71222009c00d811f192d009e273888f0e4e122c1f3865d077a1fbc4e287e717be20ac5ac82a906ee29b41d5800314ae191c69b894b07161a9c5e5401b9222006452686c103de0702009c001129a1c9c447801311fe2e2c681860d0a460dd200cc4cf15d1004e008894d002a003c1f783f900262d346598a01016e32ec00a894d0022003c0bf8187030a00041fc801919e223cc48887270b8a006c01a81d30d82047c018401b80222f6c4a68015001e05fc562848317360e7c09b81f70216000412b8b4b112a31ec633818b17d226245fc8d1704aa350408388bd1762251c56c8cbf0ab2252c5b08ca915a61aec12e812c8033201c47987271afa0204590886b10ea006434b891108ce027c39484cf0d02299c14981911a6d006668589468027201c479888f0e4e1ae407f87b50e421c0c1d5869b0b8d000600d80190002003c46388d1002a0fe44a6801300921fbc393802b004e1b0428e40318c52252a013c8a90e4e223c01585c7187a273c6514013803633c44938001001e236c4638011112a31ec5ed8c67158a120c00a8b9b03162fa44c4894d02fe0e7c09b81f717f2345c45e8bb1128e2b6412980770c62252c0508c6f016e021c569827f011e00cc3c38b4b08ca009c00a800f02fe00640088001129a01dc5b08cf11afa331c65980970b8a352c10880310296010c2ac894d002a003c0bf88bd17622e6c5ed8011112a31ec6338ac50f6e004c5a640438ae200fa00cc00f0022000414e801b002a253446d8185030e21d468589470c021ca434a82928003003c00d88db118e25344938027003600044a78043064a003c00a83f919e200443938d7d1aaa231c1f88cc7112a31ec5ed8c67158a120c5cd818b17d226244a6817f073e04dc0fb8bf91a2e22f45d88cb30b8a27a400c8c11021626642dd817701f62d345008b4b016e11945f28c7f06a6025c3c3827f18a61f3c5af81e7094200d2021c01b000233c44938d55001e236c463894d004e00445ed894d002a003c0bf8ac509062e6c1cf813703ee32cc08580fb198e225463d8c6703162fa44c48bf91a2e17144cc8b4b08ca35f445e8bb104a618c405b8be518fe0d4c04b878704fe028405d85bb1699009e26a87eb09ce19d40214001801e006c46d88c7129a139c493867500021fac26a80428003319c0088c7b17b6253400a800f02fe2b142418b9b073e04dc0fb8bf9030e061400d8d0b04a618c463780b7011e22540c58be91312345c0438cf1169611946aa8cc717ca31fc4de8875128e1ca446d8601129e204445e8bb100262d3405d827f0f0e025c6a58d5d1aee009c0008caf0876252a013ccf10022253400a800f02fe22f45ed8bb1030e06146858b9b128e004c5a680bb04fe1e1c04b85c51966156456c894f102235541fc8cc7112a31ec6338ac51a8208743d485ed08aa0a1c31d80c916c2018401340438de22a243f186268037006c0e3801b129a010c4098368808733c46638011129a0054007817f17b6))) (q (q (ReplayFast.packedGroup 6 0x49c008858f024e22a458a82b90fe21914320862114fa00e2008c0030b7a09a415c400f8002253c13c8309008e00c40018019121e204c562848315b2251c2ac8027099606cc5a6801504762f6c0fb802f0e4e225463d85c5198e33c431e888f13f6003c000894f04f20c240238003128e08ec021804d0055003e4a58b6100a62b4c226802d1896005c007804901f6075c5a58465002232cc01f8025012e097400e401180061fac3d58041024e122c00882b88063000c00c8813158a120c56c89470ab2009c26581b3169a0054000823b17b607dc0178895115231ec2e28cc719e235043bc888f187a301c018800104761c9c4a380031152126424f86d1006a010c15c803704d2040c01d860b02bd00c64a58b6100a62b4c018844d005a312c6598017001e00fc08380fb199e04d401e403180061de408d8315009d0066000894f04f20c24023804b0006000411d88a9187a18f46a08ac509062b644a38559004e132c0d98b4d002a2f6c0fb802f0e4e225463d85c5198e33c43bc88cd0c0207e409c894b16c2014c569844d005a312c00b800f020e03ec5a5820b009e32cc01f8ccf167a082401980191ae200c404b8ad3169a251c2ac8ad917b600945c4404f80061ffc4478c0709aa30cc3f5847f0b062f02026c105042634fa021c6d1121e167c33b85fd102622a43b680f5124e2484251868d18ee010c646404b84260522024c001129e00ac13c83090092051c17d404983c2263a015c003129e251c000823b115209e4184894b0d162e842ec812305821b0c0154037929e09e4000823b0612000c0248521065a251c0a383350a02140c01b403d967a00f2023c94f04820bea01ecd410c7a00f200ec0bf042a0072021c6390f1a0c7a01fcc7b028100f61058209003b007401982908077154c4b4402b80560a4a01bc49f1156007c4c781e1095d00ae25182e4803f07bc367898e801f22542bb4003929e0004007803d00022b8c01589470002000c368832d0e4e0ff42f984dd0cea122a00cc019003e115201ac0a7050500ce6ba83308063352449c402d98e213b200fcd7d189d00766be81b0803335f44ae40179a2e266200ac0e71135004e0da894e800700ac4a68003001e252c00a8001129e0c24142801304362d3c15d832c80272b14241802b15b2251c2ac8027099606cc5b087e90386226c4a688bd1296000c5cd802d179e00bc00780151966170400d894f17b62fac00b825519e2000400c8d41020e041456988f306120a146be8c7b1aaa2d3402980751976095c5a582fb09fa08f41208025101a09740b884950025006e4798467198632e200ac675128e13a43f98911003e1be4092801508e100661468417067e041454d881b06460c6c161838b14ca0744200801a802b11bc02381ef0039000e4a7800f051a253420b894b000a000440388f3061200cc00a86b9043622445f8872100322d3c1d582db0fa20a9c24884c707de100c1f685e51636000c1c5819f150612ac15e8a8101d2240c1e9811905aa077200ac033129a35f4015894b000a2f6c45e8ac515b2251c2ac8b9b005a2fac00b80fb0b8a331c241802709962d843f481c3113607dc0d9802f002a26646598c7b00a601d465d813508ca2d34018401398fe10ac0728d41150e35d46a48012806700ac4a6894b000a2f6c45e8ac515b2251c2ac8b9b005a2fac00b80fb0b8a331c241802709962d843f481c3113607dc0d9802f002a26646be8c7b16a233c45a68053169601d42328031801e0004166894b020a2b4c678800517b62d8401589470ab22b646aa832d085a2a6c27e8323063608f41208025051e05243c78d41196900b60138b610fd2070c016894a802f31ec562848315b2251c2ac802709962d843f481c311362f6c0fb8ce3002e0bac65980750baa014a017c459051100b63018ad28057003c40280008027357401f400f929a003c3cc8012801f003c4a7800106120112007c94d00262d14007401d89aa1c4c250837e80231214689400f929a253c0098cbf17b62b142418ad9128e156401384cb005e2d34073889b03ee00b46598bfb1296004400b800118f6014c03a8cbb04ae06cc22c82890b8209546788ad3020a2d841848d55001e15c406f8d7d01c20974012802b0a41003e4798bdb158a120c56c89470ab2009c265802f169a039c44d81f7005a32cc5fd894b0022005c0008c7b00a601d465d82570366116414485c104aa33c45a5846515a604145b08309002635546a08b9b003a35f401d81291ad235ac56f825d075209d4007896b15f60dcc17d402b847a090469f402597362b145d888bd00490076015800114120074009402f802600ac4a686b90cea162447987350f6a251c27487f31242249c09f889112d613e42e485ad08de16ac30b85f909121c9c18c401d922200744fd402d84760002015c94d114a004a00ecafb08d1004e4a78013064a000419640138026251c00e83911299009e1568036803b253400e8013004e00ac4a383150f3e04e2015c8f11522199c16b86c1006600c2013c027002600744a3831516da128c01589271242135436888f10bc200b447589050f3e2b843ee87e10e26099c017403383c21282018c9470da223c4548866d00a2176c2f3402f875e0ae2016c8f109aa2db418a84a3115e00bc2538a8a8057201c04a8b30804f00040dc401d8002) (ReplayFast.packedGroup 5 0x22bc004400593e600344a580030d961c9c4578004801700344a580030bae22bc0058b9113e6251a005c727001a252c00185d70016001c0bf8727000600344a588af039e044c5ff81c903de0012005c92b00510026009855b0a160804691400393e6253c00381cf001e1c9c004800d1296251c368800312860fdc00588d7147e053c2f988288007000c0068009128e252c24f86d1000e22bc3938ac30fba0bb42e5400f87f20a52001c00d0012251c4a5849f0da2001c45781cf129e0d2c08989ad1a021c9c496876f0006005c00540039296251c24f88af0ede1dcc10386d10c3e063c2e582350bca05140b580030fba137448b892111de235427b826b110900264a7800702fe2ae448d84730e4e00344a58cb7128e007c4a18b67045a22bc68e800b00d200840634007801a252c00385d7129e0c34022800e800f27cc006894b115e1c9c4a3800f129e073c2ed85e7093e1b44176827900122cdc2ad87610efe1df400b8a1f120a001c47a800b104223844908003091618bc6344007801a252c3938947001e253c0e780070b861b44176849f0ab6005c13c800b06820d0c1b3836106ba0d9411c839a801f251c006894b0e4e22bc1768b370ef60052003c00d1296251c40388f3115e003c0e7894f0bb607044a18011093e1b44393830d04f20bb4414852100122cdc2ad83230ec21dfc3be8a1f120a005c43789ed00162484032805b06aa256c1ab800703e9005e0ff8a1d04cd003e447800d129600444a3849f0da21c9c457857500a21a2c0d080f30e4e253c006894b061a148417683b3076e003a00ac94b128e127c36888af031e1b12009c94b128e1b3c038400591f60012008c5b70022176c5b34011900e22bc2db822d0dd5003e457855b166e08c4189814e800b251c24f82ed0c7e2cda001c947093e1b443408acd028a13743ee8917121624141f540018002000c4a7823f052d000e4a6800f000a1e6400140058006003c00088050036251a001c00f129e00144a58391128e0c9400188130bae0004495832b0025003e000894f06120114000823b001e00444a387f300061c4445480931026244c3b689fb124e248427c86950b3a21c42b9871f01b6212442589f71a720c5c3e9804080230004008894f050a0c24023804b00010046000823b0006223c3ff8c070002253c1428309008e003c4a384e9012634f445480110e4e30f46108aa10e721d0c39e8833109e27dc32484cf0a6e13c4280853f0962184a008c9470006000424a8022801f00044a78309008a253c000823b128e003c0018727112e220c4938003121e000410d84e70a5e1ae413c83090b1223cc5a78ccd05ba)) (q (ReplayFast.packedGroup 1 0xc2eb88af129e002c365800505ea2e4467f81a1147e188c4a3805508420224033400593e60014006894b00061c9c457894717420bb44a3894b0bae) (ReplayFast.packedGroup 0 0x2534000894f00060c844144003929e001c146800d1296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808200400a00000840000200000000400008000a000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808200400a00000840000200000000400008000a000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808200400a00000840000200000000400008000a000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 85, 87, 103, 122, 157, 178, 183, 205, 207, 218, 229, 235, 243] 0x808200400a00000840000200000000400008000a000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

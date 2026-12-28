import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1546a128e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xb615c29843) (leaf 0x85))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1822f45689d)) (.fork (leaf 0x101163) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1776e75cc)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d84b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11518d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d636c6584b)) (.fork (leaf 0x10a16f) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x164ec2298)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d857) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 56 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15deb4566)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xea1742a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1121bf)) (.fork (leaf 0x1d21a432829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1857032aa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc39853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16ced229c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xb215c2a849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0x122814))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f85d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x10813d) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635c69853)) (.fork (leaf 0x10c175) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1498e2)) (leaf 0x1da2b45582d)) (.fork (leaf 0xe616c29813) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17e6f52a6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xb614c2581b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11018f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12589a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e899) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x168eca29a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6985b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e2644b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1616bb574)) (leaf 0x1e22c456891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b899)) (.fork (leaf 0x10c17b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c631461883)) (.fork (leaf 0xde1ac3184b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x18bf102ae)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x172ede2a0)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21642b819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b235469855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 55 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x156ea6290)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xe615c29843) (leaf 0x5602c))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17aeee2a4)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x165ec4586)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x20220438841) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15eeb656a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a899)) (.fork (leaf 0x102a03) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023045f8a1)) (.fork (leaf 0xda1ac3184b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2744d895) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1887092ac)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15629451883) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21642b849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e27c4781f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e821) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc39857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x102151) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15b6af292)) (leaf 0x1da2b44682d)) (.fork (leaf 0xea1642a845) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21c434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x14e86c)) (leaf 0x1722d4598a5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc5089f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10d1a7) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1626bd578)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe1642b847) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2b5)) (leaf 0x1822e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1518f2)) (leaf 0x17e2e45b897)) (.fork (leaf 0xf21642a819) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc70881)) (.fork (leaf 0x1762b45582b) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1488e0)) (leaf 0x1161ab)) (.fork (leaf 0xb615c29813) (leaf 0x87))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10c163) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1528f4)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b61742d81b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c437831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1656c3584)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf61ac2582b) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x63e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(finish h)⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15e6b5568)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xea15422815) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf61bc3686b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15687c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1141a1) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14f8ee)) (leaf 0x1722d452895)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 49 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15a6ad292)) (leaf 0x15a2944682d)) (.fork (leaf 0xea1742c855) (leaf 0x79072))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1548f8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x102139) (leaf 0x2023846f8d1)) (.fork (leaf 0x11318f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61d439833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744c821) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1696cb29a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x161ebc576)) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43d83d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c634c61883)) (.fork (leaf 0xf61bc3584b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x18ff1862e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742681d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c64851)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x173ee02a0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 55 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x157ea8290)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x5a034))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca19431825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1538f6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba13425845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1686c929a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec598ab)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x160eba296)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x10617b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61b43582b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15787e)) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x150870)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21642b849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x10d1d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15d6b3294)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xea1642a815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21e434865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1558fa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1cc29833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x16bed029c)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43284d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 49 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14c8e8)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2b9)) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x176ee65ca)) (leaf 0x17e2e45b837)) (.fork (leaf 0xba16c2981b) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e18d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d636c658c3)) (.fork (leaf 0x10716f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f460881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x148860)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0xe616c2b853) (leaf 0x7))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x103163) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x152874)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c437851) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1656c3298)) (leaf 0x1762d459893)) (.fork (leaf 0xee1642b817) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2bf)) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10e1d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 47 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15e6b5294)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1aa1d42e855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1141bf)) (.fork (leaf 0xde1b435863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x185703604)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10e1a1) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14f86e)) (leaf 0x17a2e45a895)) (.fork (leaf 0xf21642b855) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x159eac292)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1aa15429845) (leaf 0x6a054))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x154878)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x116a2b)) (.fork (leaf 0x11218f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e899) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x168eca592)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1111f7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x161ebc296)) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d875) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x18c7112ae)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1736df2a0)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea354698c5)) (.fork (leaf 0x106a0b) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 55 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1576a7290)) (leaf 0x1622b45582d)) (.fork (leaf 0xe615c29813) (leaf 0x5702e))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19431845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x153876)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14d86a)) (leaf 0x1e62d459893)) (.fork (leaf 0x1ae15c29817) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4d897) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744a815) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14b866)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x104a07) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3b47586b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x188f0a2ac)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1706d929e)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642b819) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15626c45883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfe1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109151) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14a864)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb215422815) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b616c2581b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023846c8a1)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x14e8ec)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825))) (.fork (.fork (leaf 0x103133) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1131a7) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14c868)) (leaf 0x16e2d459893)) (.fork (leaf 0xee17c2c857) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2b7)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x176ee62a2)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b617c2e85b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c6584b)) (.fork (leaf 0x10616f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62b45588b) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 56 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1566a5290)) (leaf 0x1622b45588d)) (.fork (leaf 0x1a616c2b853) (leaf 0x4f01e))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1b432863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436851) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x165ec4298)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b817) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438861) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 47 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15eeb6294)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10117b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1568fc)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16f6d729e)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623445883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842e851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x110197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15aeae292)) (leaf 0x1da2f45688d)) (.fork (leaf 0xba1642a815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1816fb2a8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x10a139) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e891) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1696cb594)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4781f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc5589b)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1626bd296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3582b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2b3)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x151872)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21642a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744888d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba35462895)) (.fork (leaf 0x1021e43b869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc78881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x149862)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe616c29843) (leaf 0x5b036))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17def42a6)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be33c6588f)) (.fork (leaf 0xee1d439833) (leaf 0x12581a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1686c9590)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c23817) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6989b)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3a472865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1616bb296)) (leaf 0x1822c456831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x10817b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1422744a88d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1578fe)) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15deb4294)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1aa1d42c855) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d21a432849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x16c6d129c)) (leaf 0x1ea2d459895)) (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b635c69893)) (.fork (leaf 0x105175) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1646c1298)) (leaf 0x16e2d459833)) (.fork (leaf 0xee1642b847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca31461845)) (.fork (leaf 0x1d61ec35863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x102145) (leaf 0x1d632c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2bb)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1776e72a2)) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61742d853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d636c6588b)) (.fork (leaf 0x108a0f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 56 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4312191c3231e190f361918f0a87930c8c78443c586463c1a1dfc3231e090b7616e8e1c876b0b7470d43b385ba38621d8c2dd1c2d0ebe16e8e1485f30be470743ad85f238321d5c2f91c150ea617c8e08874f0be47034309861237c21d2c3091bdd0e5e1848dec872b0c246f54393861237a21c8c00b1bc10e3e18b8d8a871b0c5c6c44385862e361a1c1c3171b090df617e8d68861b0c346ac4379861a355a187c30f1a950c661878d4885eb34ec18c82f51a590d8618c8d2886bf3014346435d980219ea1a6cc0306990cf65ff833c830b2ffc0c24059980601621adca5b199e297a1accba50d9221d21abcbc106ab25645814351980e02bc1a5c4d5026d0d0e4ee834194fe296219ac40505350cae00388fd117224b203fc07f05350ca615686c113a61ad209dc13b180d0c9e78f895b1e410c8e78080011e050c8610b8c0a804f301c09b802702790c7e55f8ac1053900e61cd803907450c766048823193a2082188cd611ac60c2e3658c0c861337941578de685f3380c702819998160662179cdf318ba37d2176ce1f1c420b7e0ea8c0a85bb38441648e1281df1c440778c1082cb37446e78c571b49002e0058dcb1b75002e18e8165062e36341898d7f062235bc1868d5f05da0b7c17982f906120b7400590c3218233ba005c00b19f90b7616e8d0a86130c2468a42f985f2348a179c2f31a650b7e16f8d4285db0c2c6a84165862e0c4c17e830d061e36846d18d8f1b22362c6bd8d7d1ae235ac6ac8d4b063e0bd41768d2b1a5a349c68d81651a310c7e69d8d350252301a18ec31706260bf46da8db71b4a0c6c6ce8d8b1afa35a46b08c431ac50c6e6d28d8f189e364218cc3191a2e0aa468c431985da346a18bcd810566360a189c2fd062235b217ec313062e0bf417a82ed1a7a34fc69b8d2b1a5a349c68d81631a310c5e1878d4c86270c346ad431186220c3c1858d4e86230c346ae430f9a8a000c6a3430d9aa60ab46aa430b85be0bf46a042df85e60b7c69842f385f20bcc69042f986120be4689430986120c2c86090bf19d90c2e0058cfa86130b7468442fd85be0bd469742df85e60b7c68f42f385f20bcc68842f985f20bf485f90bd19d50bf60058cf885f30b7468342f585be0bb468e42df85e60b7c68742f385e60bd485e90bb19d10bd60058cf685e70b7468242ed85be343417682f3217242dc67242f3801633ca176c2dd1a010b7e16f82ed217642e467342ed801633d216fcd0305bb300c67f400b97fe33c2004c0091936002a16cc0091932002a16bc009192e002a168c009192a002a167c0091916002a003c00918ea002a002c0051862001a164c005185e001a159c005185a001a001c0051856001a000c0011852000a157c001184e000a156c001184a000a154c0011846000a153cc0518023072150cc0317fe306a14ecc01180a306214dcbff1806305a14bc00b17f60022148c00b17f20022139c00b17ee0022138c00b17ea0022137cbf1001509ae5f7800a84cf2fb4005426597d2002a131cbe1001509865ef800a84bf2f74005425b97b6002a12ccbd90015095e5eb800a84932de4005424796ee002a11ecb75001508ee54e800a842b2a6c005420d952e002a104ca95001507e64b5800683ef25a400341f592ce001a0f7c965000d07a64b1800683cf258400341e5926a000a0f1c93300050776497800283b724ac00541b7924e002a0dac925001506ce3f6800683631fac00341af8fce001a0d6c7e5000d06ae3f1800683531f8400341a78f5e000a0d2c7ad0005068e3d4800283431bdc003419f8dea001a0cec6f3000d066e375800683271aa4003418f8d4e001a0c6c6a5000d0626351800682f71a8400341758d3e001a0b9c69d000d05c634d800682df1a64003416d8d2e001a0b5c66d000505a6334800282cf199c00141658cca000a0b1c6630005058600386610009057e003865f00090576003865d0009056e003865b0009056600386590009053e0018655000104d60018653000104ce0018651000104c6001864f000104be001864d000104ae001864b0001049e3218008824b18fc004411f8c7a002208bc6350011042e2fd8008820f17e400441058bee002207dc5f5001103e62c1800881ef139c00440f589c60022071c3610009036e1af800481af0d7400240cb86b60012064c3590009031e1ab8004818b0d5400240c386460002060c321000102fe18e8000817b0c6c00040bb8632000205cc317000102de1888008816b0c3400440b18616002204fc309001102660da8004812f06cc0024095835e0012049c1ad0009023e0d58004811706a40024085834e0012040c1a5000901fe0b9800080fb05c4000407b82d6000203cc169000101de0b2800080eb032c002407381920012038c0c7000901be062800480db030c002406b81820012034c0bd0009019e05d800480cb02e4002406381020002030c07f0001017603e800080b701ec000405780f20002023c077000101160398004808301c4002403b80de001201cc06d000900b603480048057019c002402980ca0012013c063000900960308004804700b400040218056000200fc027000100760028023000d006e0028021000d0066002801f000d005e002801d000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x30344398ca510e1033615980cc8cc321bc606465f90da303232ec8731819196e4128c08885f10bc609463b800224da16cc2d90c7519664728c108caf23846084655940a304a329ca011825105e54284168ca3066460287d68c9f0004192464d81663014372464b9406304a324c0030d5513b61578176885b10b460944318862304a219c433182510de21b8c12859f0b3c2764435886a304a323c2c90fdd191615680828b130aa4017421d843a302a1b1c00506c50b461688588843308646054205840a30220ffc1ff181107ee0fd8c0884030804604420384063022321c2af0f650c5600383148c83206c604463f9046302231ec81d181118e616c8bea8c6f00245f9463590d6303209cc139180d04de09b8c06857f0afc60842c185823042319c2ad0d6918b64718c10872f237c608438580121912187c397070a37640b28ddb180e36ec6df8da9061e363c0778d90870b0e146dd462b85e20b12313cc0d0d922e943e4886a83fb07f4604438194da1c3c1ad437b86f60e0414d462581d6039c14d461991e21b243a146179816065411282208c1f301c17f804d026d183600486170c8904f609e8c068b3b167469c4385870a370a2c0c5812111182e2c0908686230c446b2456d8ada35d2301c03d008a0e72300c0af05fe09d22ffcc0d0d8e17f660688a510dd17ee5b08b4b047a26a22fcd06316d241922fbcf7107ae3dca2facea911523aaa2f9cea9115a3aaa2efc30509b204e22eec0270541035e1cd80d70739176600282a08baf3b9c1828ee48bab3adc75c8ea91d563a746398e948b770e8c61a839e8b6b0ce4217405580aa301a2d6cb550ab516a653d8a588b4b03b430f82c4843f087c60545a18ae206fc2a443918fe61fec14e438d97ca19f2182cc07060a302a1bec25504a60a6a18dc7fd0ffe0a7218bc2a90cdd0c4e6068873196e21ba184cc0d17460bf63df886a85f3274c4e7829c8283301c09d8c4502810bce231845f183d0b7652e8cd314b1002e17985a105ba0be41868e0106120e341be800b05fa0c4c18b8de11bc60c6c1c88d911ba21c9c6b143919ad235f41c88d8f1b9e35c40908c068723362c6bc8d891b3e36c46dd8dc686fb0df46cc839102ca36b21c6c39102ca0e346d88dc90016378a2d0c2ed1c550bce71f8e3d0b4238b41798e2e8b430c346fe83ad076a0e961768e28861b0e942d083851b920c341c68db28b43377c1c28dc31b750e161868daf1b5a0c6c187c2f51b290c3617a837d1b350bd61c285a10b4a0c34187859d05e916961888d668b4315b46bb459d980e34d402a8d368b333bcc0038ef48b2b3cb40028f2e8b0f3cec4c08f3c8b0b301c7fc84d91fed160e2c1905916ba416a2c1cc0920b2159c82d4581a10a144c841457da14a0b64853438fa15a0024857438d86fa367c1c7856d062635ea1bec38d0afa0c441be457d8ada35e2176ce1f05da30444008e208af710fc14e897114b115e66068ba30aef1f1c4354573981608a402484208adb35c40598d728ac7373c6e8879b0f2a0a9a2afcf6b1efe3e047b88f731eca320c7ae421b98260fbc1968436842f302c10b80850435157615382b30541156e5a48cd11685154e4388c0c8a9b1f1c438454583f207a4575453f93b21afc35a452f833202cc44882748a532bb46648aee8a4721a4606452187ca0f7415042898ace00e2141c27d04ea029c15082890506307a28fc03d07ca0e72200c0a705410cd620083348a3b114406484568a3730240e4855703fd14665558aad0539145e40f8c0885bf0b7c3fc8c108a272ed4606450f818e0a82285c54b0aa6307a06ec97312f20a7202ac0551815036606c80dd0535142627d84f90535141e6098a0319922812282c9ff1825140e2e984ef0b9113f63cb8799184113ce58b8b1316222c5415387910f263082278d03b163240f2275ca3d14860a9a274cab9168110ee60882f7037610ea22ec3f108b9139e53d8a85184113964f4872314b1138e2dd85a904e910fe4f4843e89c3422c2f8908c89bf23dc47044dd9816108c2b984db98be0872268cab7156a0a72265ce5b1ce104fe09f8c068987281c60942bb85763042260cb0719962c2a25fcc0705ee050225ac7bd0f6512ce83682d120dd12be60382f10281129e60882ef088d119e7e184671f8912860a08c06892f0fc42e144959f2a3eaa248d003059e4012240d08f0901123e64385c4891313bc2df448398221c3c47242d785ae4262240c2d7212d113e2278c1288ff2c4c5888c2088ef2efc5dc8c2088db2c146718b0888d31fdc5a4445d8ba6170222cc7c3054d113e2198c7b08691136605857108410b5e84982d7212911263fb8b4886af2acc1ab44479822092c15c42218442302a222c19f035a0a9a221c1a1054d0af615e8c10880f101c60942b98572304221fc9e705390b0e1618c1086d70dac1b2829a880b0dd4202443d855e1eec3f987b288770b0c63882bc8873119423082a088472dbc210c21b1815105e0048b6d177e2fca209c9a7199626aa208cabb157a0a72207c97b16ce268a204c40f08220a6a203c1ef140628a4153440586de0a6a1fec145028e0a821fdc5ed015a09d21fbc5ed0b790fce2de83eb8816102414d41ef982627fc0f78a0287d3175443543e787fe0ff414d4341938a0d021f0c4cf09ba271452f43db879e0f5415043d9a16a) (ReplayFast.packedGroup 6 0x1dd67dd8fd08ee73c3c19d8f108ee3304417b876f83a60ae23b6c05101bd0d261a4864e8ed70bc4223417b8c7a05ec31f476987222d0a3b3c6d5202e1d7c3b2d0230ec740cc821476192b22d9c4d6475f8dba161416b8697074a12041da475b8eb630423aec7c70c811d6e165843a8eb32294153475785e2301a3aace871d391d4e41986408ea31af431942bf98220ae463182be8e9f1b24481873e8e9b18040cc8b028e97063c0c48740833b18d40ce85528e7b26f44dc8c208e77155c60487c716ba2bba39cc5bd0bd90cee4a1833b18251cde5348a7108fd1cd65b08b4f16951cce49f867a831b2bbc38d8175031a1902398c557007e0e6a13cc27918be09ea070c24b01c1096612c8c208e5f30240ff8c5b04091cb601c84388e5713cc38d86770cc91ca626680d5093d1c9e3fa87f105391c860dc84ec8e3f029c13c46f58c4a1bd225ac7f1096907d657781f515d11c763e2865e8e272a94553829c846b2a9438940e181c21bb2117c22f046a10e238dcb150e332c5c1534717860a0bbc32c427f84fa312413f44db9816136c21047158fee2d545a64713927a19ea180c2eb0602307a388c32d0c9d037e01980df037a1622382c183040501e603d80790b791c0e2f685bd0e030944127829a8dff00dc37943318662193a37ec225045210e237dc19709d907ee0fd8c6103f91be6112822905411bde07686f5899a127a379c3390ac20e6a378c4f70ddf174c2e446ed85de0b2c0dd82c48dd7065414582788dd3302401e8229040116b63fb85ac8dcf05e415041d7806a075c2c446e5955e2ac414e46e392a218ea370ca6f0976304a0f2c1e503c62c0a34ecfd11fa6119c7db8f991f450f168098fef07891a667e48fda8d173e7c7dc46899f3e3eca343cf771f191a0e7a68f608b333d347b345878b32161a340ceaf1d8919f67578eca8baf3a0c74c45959d063a7a176c2ed1ce1003e0078e4c877f38cc72643a99c66391a1bcc3270bae3de2193c3270b2a3d8a193c32706f20ea41df8f16864f0c9c7a743798cfa0de43458edc8cfb0ebc3448ec6875f0e9c3438eb0874f0e4c3418e9a87270e4c3408e8487270bb433e8e7285db00bc1d78e5c805f003c1d38e48801f0e4c1768e34801b003c00682a9009e0dac017455d87ca26d44df83dd0ab91a565b887da8d232dc434a468d97aa2f4a314cbe70dcd160e5f386908aff2f944a3457d97ca1e8a183cbe513850b8e18382e281370c1c04d405f860e017a0c5c57f03150cfe314833e852b18a414a41878c52061a17ac2f50d390c6617a8dbf0632160c6eb439385ea0e4c2be8dc08b031a342c044b389661a6236ec68d0d311b6e81c90488db340dc82446d7a072411a36ad037208d1b4680c90288d9f406481346cd9fce0f32365cfc11fad1b1e7df8fd68d773f047ea46b99f7e3f5235acf951f591ace7cb8faa8d633db47c146af9ede3e0a356cf6f1f091aae1d98f5886473b4419146a99da60c8a353cea71d751a967538ebc8d4739e474746a19cf63a42005c00b1cd11a7e0058e668d3b36fc1c942f58d3a0bd46cb469d9b2636aa1c7d09d071d0ed684d838e875b427485043a5a1364282186c30d1ca10d861868e4e80170c340058e52861f0d8471b430d8d3a0e941da83ad061e0c346ff469d86c238ea34dc3611c710e3e84f838e85af424416b4581a102160234cd07f0b01182e83e860a8d2f41ec30544b3a0ae12ca346d05509651676829859c8b0b41442ce456da09a15b21e6cff507990f267f983c889233fc424885851ff9124624890088baf3d7c2cac3271e950ece78e83b287633c6c1d843ab9e320eaa2c3cf1507510c9e1df85870b2a3c4c1938f228b2b165479845878b0e3cfa191cee306450e56770839487073b7c1c145999db60de21dfc68b077e166476c85d71dd116662cc8ef68d173b0c344cead0d0f3a5c341ce810d0339bc33ece59075f39141d3c2ed1c610e4e6ea831885db160c17683af074e37dc6e9839285db0bb471145839b7a15f66c98da68623349c18843d99a4a0c421c7c3d9071e15f4855438f871e42ca1ecc3d90b0615f48544583871e42c2259c4b320d6160c83044b3896641d22cec59d20d2160c82f459d896641ca2b6c56d20ce160c82e456d896641c21e6c3cd0b0a40021e6c49120190f261e485851ffd0f26248900a878b0f142c28ffa878b124480343b387660f141938f2a878b165479c43b38b0e3d1a1d8c3b107660c9c79443b38b2a3cda1d8c5871e890eae1d583b1064e3c9a1d8c5951e690eae2c38f4287530ea41d583271e490eae2ca8f328753161c7a0432386460ea42eb8ef08753166477f4395879a0e542eb8eee872b166477e438387920e0c2eb8eec8707166477d4379878a0de42eb8eea86f3166477c436186c20ecc1878dfb07550d861768e2686330c641d883a9072a37e218cc2ed1c490c461c1856d06220de418c83610b39143e3e58c0c89b31364603432580020e8c01c850f0649051e01681470082055c1ce8a6f0e850fce2f683f282ef0abc0e7819702ed19ee000897112a624da337c2ad0d761ad2336c87b10ee2c0a041c2ad019e02a4041453f855a14fa25ac2af096913f615680ad010513ce5888b1309fa13ca1bbc37106ee0d0a335c305123d103620683f68cd31c8c42183288ccf116c62284548ccb1d0465187468cc7))) (q (ReplayFast.packedGroup 6 0x301a392cb971782199c6034627861620ba19bcc13066e213a26fc137189604e2227cc110e4a218a0c0c50f15cd05ae559861d18221c3c0b5417f92b6199a0b5c241055e186c30e8c110b2e16c40b5843f02fe0cec44a417f855e186c0b5843f0482187460885970b622254120861d0b5e16cc2d8885302fe06045d18c0c8303304443c88570302303442286270c6a304c63b844e82ff302426f817e912b0d6c1c086e1086d224e22b8c7d08a905fe0be817f15d5213e6098437188210c229bc19704e905ae0b58ba31819137e5d18c0c838b304439384de82d7090430d861d1822165c2d785b30b6230344228863181223c40e288950cae05ac0e2813113a2213c52d853702fe224c4174895909e05f40bf882f15d60c2c19d8430912727dc5754863826204ac4318c10909f13b44278c0a9123301c444c0af08ad090630d82411826274430e83811821073e0e78c0a8f831f04153488780ee304404a827d15462152442c0af180d21e64788c0c8a6f304429b817d181a1b044318c0890e723c4364873e904730242ab882290d3213c605486391de1c9c32b485f908a2e945cb485795d632d4578485590a22f0c5cb4823807e07f229bc18102fa302460688ef108a0a0e5d2863484831874608870f0482187430286110b5e168c2d98283048214dc3028611180e302c17f80490ad20bcc42f88628507304443482af10ae196460583050ad2118422f8439181a208c0c88c0905061fd45e18ba310a921c64ab863a90df2e8c5cb486d982223bc3fa4869908a303242bc85718210d0e1a18a7f12ee15ea431c22f0441217e60581968483187430286110b5e16cc120485b9816087461d821e90af23c4606483f90560672121c4b90e61090612081cf1815090642d885f182213b41208c11048623bc606424398221fdc32b884518190906604883f181a211442b824104860bca42bcc1110ae23c432c485f80ee05dc605485b8e1e304242bc305043d21565518b968feb30445c4843f0fea195a429c1771815213e03b8176904b2094606483f82f210e241acaa317822e5a418c659060a0882417cc0d02fe2e8c31a482d8a1e0802415c8ef11ea07fa414c0af0271209e2418305084120964228578904707140bc84ed0322302a410c32d05351ef63de80270a3a0a8240fcf5d1efa3d2434147bd980e0514052813c848b092c1fb423f9caa395c11f824505411eee26a80af08a11d9e0fe809303fd052e19983a2829305240a58c1e8c7b30243e38b550c7912262e98488885b304c2168c85085d11ee37084d908f6298a3afc2c9054d194e6098ba50f5d17e660984c30ca50f662fc87bb0f7a3e047c98f7b0ecd0c3e1ec8e4318163024717822d061e392c72f46cd8bf21d7a2c0c5f90b011a6e3dd86cc878b1ef43dd83c48adb17e42b644918f7612422c3c3d90d350ebe3b9858687571dcc1d5431187b20c441d78eca87631dcc1d846ab8ee61aaa1b0c3d906c120761ec830e801f0c441ec800e861b0f64186432787b21dcc1888326874f0f6418883a686f30c441ec877306f23e3240dc31107b20ebc76242ed87b20c44176402f87b20c44017416587b20c440b2439387b20c441c98e9e8d47002c35146a180161a8236ec5f90db912ce2fc84b28b3b17e42ce45858bf21612368c7bd0da11b3e3de86ce87931eec1e443cd8f763fa41e648178f7a4052409c7bd202d202e383870b053907360e681d1053520266098339094a0fb421742c3908a304417782c318aa0b02403c5d51cfa3a1a402cb4f16a63082401c8c1117a0a9a400cc0d106e1fe645283128fdf0a9c38d894d16111fb660482cb039207f23f5c9d713b20a7232dcc0701aa04f228bcc090cb632d428b47e98432319c11047e79ee215747b947e5967a195a3d6ca6d0f591f8e1b6837305350c666098f9b08ce0c623f0c71b154613023efcaa30e362bba3eecc1103a61f6e17782c08faf13c482147d586220f6472182ec8f9f29b43868a5a8f9b0f441e98c1e8f9729fc53247c9807e158410342c3908a093417782c28f6f0b5c34b84810f711a7e18d8b4080170f6434f87c91c821f0c3db800a8f930d8400547c3845a38b23ded00f157240421eccdf30a1e37d2188c7bd062219e41ec47bd98120f6402183108f773fb425d8fea8f73428c1c747b7861e0c32382c2250e091d6e60880d30eb51ed65e18ab3172d10f6230866683cf079c585404f853a13443e9843c8067013c01947b395522e5a019c0330b111ec618586c908691ebe60989430f5b1b2428244c39946130a3d5cab316ce2f0c4a68b0d03f226b2227c30b0d92113a3d4c1f703d2194a38ec7a919423034451871c8f53303445187c50aa51e9e4ac8b0e835b18d40d68660897712ec53b8c128f4700dc2c441e783ce2c0a3ccc5e30b9617223cbc2f7180d1d9e7c88fa91f761d9a3b7cc1105de1dba1f2c3e507311e4e72a82391cad1e3e72183a886333e8c7db8fcc85eb303432f8cb30cc1059617a8165063109261248c208f1b023437c478b800610e23c4cf511ec908b672a822d1cad1e1e7e184711f891e1680f902e8f07301c05781368f030e941da477f9cfe3a1a275cfc309d63f123bec0a3019906a60d481b308d91d9e365869d0d9a3f8c36783c90ecd1dde45087768ef7254c58441af835e154a3bccc0705ee04da3bbc8a71841) (q (ReplayFast.packedGroup 6 0x10c48581fc8947128c255475f88de28f43af49e59ee214847b949e387063acc76449e19ee21fa47b9403b981200f40ff803b005204e24ecc9110dc212141ad4097812e0a82229c451190a114a1caca6d07290ee602a83b91345259e25286f28f5b1eb460945f98bfa17e249bc42f00de10da1cac6c914110e0e4b383828647259c3528ea306463adc3558ecd0d620e5424a892f0d723da447a8f7f0daa3e4c49b86cc875f259c1d749d792ce0e52354c9670d5127364b38322864f259c193437992ce0de24e5cc13054210e419984349393029c22a475f8ebe0a824e1c9c31006228c13f49c3854e200c452827e937b2acc4dccb67169526de22b845509b2256c4d64085810a0204101458998220bbc15c40eb81d601342c4478d886e10cc199878c935717342e8894e85b3174416c406187ea2754609405d80ba018413a4765894a0fb424f46b39ea23dac2af86ad1f261acc7d386b91f7623d47e886d512361d9436647ed981200fc3f6477f9d6e17542fa877e934f2e8c6064999900630324c9cf71137e3dca31fceb51cfa175a0d8c17b036218fa4c2cb0319b62c124bdcc0712161da2203c4071825189e178827b011609d2203c627080d25be48586348b3b304c512859c895f0bc413a4071980e028c17884af00e209ea0eacc1103aa129a250c0a3094125b6424884b05391d5e3ab82be8f6b20f43da434192ea0d024b5c56716aa30224b4c0af099a11424b3ced712163b52186c30d1c86392a4b2cf891f0e0fd44ea8c1292c730345d1863492c330344228ba50d92143c478863492bf1c24194495d95ce336c5744033839600ca4aacc0b037e0c82423c8471819253e1158227183d251e35f8632928b2d2c65e8b409287301c2668026927f129419c803892730df437884ec926f3e9c8218fbb20663f4448d87f4926b38bc1df8c091cbe39841168e41075124ce6098a6f0c95226617c889891b70fc446d88991825204e5e486368f032f0c41e8ba30f651dae3b58c108bff17fc2fcc1ad054d145e60486770a2d16764a085f88a2f05c428b44ab8956307a11bd0410b3908c6118823708711dce60984671f3616647c08f931f4e3eec7e8891b0fea40cc82184b305ae1e0424086970b3a4104817901f09220c647c88f7b0bee207a3b4cc110576314416046a796aa1da2352c6a70d4a3aa47558ea11d2a31ca368c61d0a1216f2367cba315d1099e6068ba3033909661338258866b00440098335068e132422845dd980e0cd4266851d0bb91a6e34d86d0879b0f3436843ab879a1b3a1c1c38307550d861b08e62861b0c3473246d190261b421d9c81320490ec61d8877307663d6a498c3b11ead24be1d88f5487933f941e4491381e2244a496c0ef180d24460778c069217242c60648e181de301a458c15912211df609a88e08037006c3be485f93a2217a44fc40311611c163828c0880670344019471d8e3a3032399caa50e65038630f80e08e77153c39d4739908a211c39c41d786ea075a2edc5130bb5013e0a7804e8fd326d429089bf0ebd1ea644f8c1089871fa460541f783d2304c0fb84c30f5108d64e78234867b0cec19e409186162ffc048492b867630044a243bf8b0e0efa494c2af05351b7e41d86de91ff11fc27988ff0e85249e4bf897d0539249607c8c1e923f14242df491d920615e248dcfe3079124664208642922f2ae455985be83a30744028c0510b110cc6198829a922703cc14d49118e361f14575490f981219d431e46438f7e190a484cbb10c71241e30f88ac9203013c14e46f189ea13dc14d46ef8dde1bc427a829a91673034459863491fb19c418b46df8d821b7a47dc4cf093d013e099812f1072013a09fc0e501d20a6a09ecc07027a30ec09f48f58d361b3a479ca6d14bd1286603813d187a1282476caa116ce1c5240bcfcd0923205c7ef849082a7054c60348e78e8632743a241b183620a9a3ebcdd11b9e054c60347b9a036407c81a86db0dba0b5c3dc84810d2e1f5c2c248e58c5a331432b48e392ea22b2470c51911bf24f431d46999ee2320c7b943c58d320f1246dc9d507e2304a426cc1112fa25fc46a829d109a195a46ac97d0635230e0298c0a917f16fc64485c4839f302c0e981ce917b1ff455b8b40881f256420742059812081461c820286ab2d9c1aa48b98e121af441d86de916f1f1c5aa8ae8916732fc29148b187e2304c4ea838081c7038c15048af9d3a3aca3b2c8130ec922b65318cad14b11eb65d287ac91571eb4609431f863e25f431d477d87fa1df2454c9db13be0a7236fc9df0dbe18ca2f9cea91d5617cc4598c208a070fc42f68502913f0b0462682b8913b1c6c585489b93a222665368a5a912f039443c48959d52200c755488798120b2c0ff452d873e31dc1ce45258a5a149421045b58dc229b42da8c1290f302ac322486d819e034414d460381ae180a434c601180d180e30182a090c73f4482188539fc640cc1e487f59026408a120c0af1125073e2b8832082d705ac120861b0c3a30442cb85af0b4616cc2d881cf108a3032392cc770865189e36282a6839f073c31384ed10d1189e3138ba31819189e608870f10f219641828aa3055e189c3928c110006143c43c819d0e351c961508179181a302443688868c4f1c9460888790e1e031444a82af13a21fd4218862718111c9639289dd0cce) (ReplayFast.packedGroup 6 0x303436480fb176623c431a83130476092c4788bb30d92149c29d8a6d151e1f5211dc5330a7216f42f640fb81f6302a0f8c93d0dc503ee2018c0d0a4e14cc29d853d0a72093404f85bf0b7a03ec39c856f0ad2304415d823b059a07c207fc19f054d027e2018379125a027c60686c9176603fc5548c0701da035460888f112c60c4c32b8b350b9e2902080c28f054103fe6068bb306f22a8407f810101da301a080cc0d0d9224b45b38c110f5223c44a686590cda0c4a07fc3790f92149c299853b0a7a2a846068bb30d9224b45b3824b18de093c60888f10cb20c4c0d686350a1e1f1c07f8127180e1894327895b02022c3458a8a4082031efc0da88f104d6096c335892312421a54346865117a21d1458a84f314ea28da07fc10101fd1f2629985390b7a17b23d4cc0d0d92304447888b30626301c06a8a4088df3f0c2378fc48f3327143e546b382b6057c23e40ff81fe07f234bc4e714c908de821902f046e1eda33cc15902ba1f143ef45cf9282283a2cec93d12a618ea203c59d080d0de61bc86c91819172e4a989a88b8b1a1418d88fd053911f638d8b0d098225343e882a686f30de40768c0686f3304429d8379181a29b429d8527125a23c429985390e7e282c1cd847d0e710a7e5e58354824f199450580f994ce1d0a04fc29f013e14f429c84a71815027e07c809f125a29b44e8835a813f0a7c608824b08060a7c29985270a7614f429c85c50f32304415d82cd057e027c09381f10ad2302a2e2c29f182203b460342e785ce3042172cc11058e0b9416044a3951a0a7224fc50f04050b9e16382e705810af649e88aa849326d4153423b98220b1c17382bc840f271453f8a6083e3128c60f83a301ea127a092c23b0491041645288a30eee26cc15340f9853e3044125829f0a7203e46038771181503e649680f9053e3044299853d0a7229b40928105058e0b041738c0a824b049c09287a9058227d42e28c0d1216275428985d30d921d0c39f831303de28d431a4105853e304429985270a7614e408281f1053e14f429c8769180d0416536892d053e304429985270a7614e4082820712160b341658c0d0d921cfc50580f6840f14e42938a6d125a0a7c29e82c1181a081c1078c0a8a231a5c24040f981f2093429985390a2222fa0f8c1f1059a1acc07bc39b073e03dc49240f98a72093414f85cb14da14e41268533117e173c2938105053e30343648c110a7624b433c890b058e0b2c39f8a0b07360e7c07b80f9183e15bc6054679925a29b429c824d0a4e0a7c606853d0582081c1078c0a8b97301c3b88c0a840f1f2410182070cf21d3a082c5cb0a2a04142e246b38b9617942e2429f8e1e1acc60686c911e2293c4228ba512c2149c29d8a6d13a20c4c31a87d511362cfc32b829f12ca0b2c503496593a229b436488f1174a149c29c87ed12c9281e40a873e92cb140c53e47d586f21cfc53e8a0b094a0e6a359cc0d149e258436488f10a4e14f4536882503fa208c50344e192ca1384359477389c225943b9432392ca138419147b989c21ee21ecc96509c20f62077ca2b01de1f52366c4e10d991a1e4b28686862303bc51583108d6b259435a449592ca1252007c0ef001d0e9e0778a2b074d206e0778a2b10350bb60778a2b05d900be077802e82cb03bc0b244cb9456132a1c9ca2b01de0e4a351ca2b0d45002e515800b1cf23a4216bc4e105ad12062708480953325947c84a97945639da54aca2b1ce92a4e4b28f9295032a041d147cb92ea1f2a527ca4f13aa14cc29c8c0d0e7223c41228a8e952305d439f4a8f93a61c3c4e7831b0cad2a3626887d31605293e2998539181a23c436483810806122439c8a870a2618d433085390702100c2998a870a2614ec3648a6d03de293a545cbcb15422a264ac8b0c950f171c63785be950707bc5174a818976281a53ec1ef146d1d66451875894f329b453bc70f14b529be01b800c8147028c09c4a6789760e6a276c17d09d9295e49680ed0cb103ae01b80ea949f29041bc83808f9729b438787ca94931c3c4744a4191e229b43878a3686f312b439843279456259407783270d0e1a841bc47b789c212cc3db41818a1e2bac66e8180947f2d543fb8b42947b25d452e467d8cfa0e0a51dcc7f073128e6039804101c5134e26983848d431a647ae45d5945639dc35042319d461752117c22f04620bca0d7c1b3035d28de43286190e7e28d60ba84449467187c32b4a318382302a517c635088a1982516c17d0df528ae735824d1cd9201e74a8ea1100d28a62e983f90b7d289e20185ed13eb27d42de4a2582ae04e21eac03d07aa14b2511c3390de2007c1cd4a1d8fea40ca50dc97112ee0a72509c4ef142317b422e4a0f962a2bc2340c681075d00c6018852c941719e40218c0894133044178813f057d281e021873e8d130ce41d143c58d120f12502cb1510ad1c7e2f6871e8edf3044310876e94073aa41458eaa9403304417880ed057d27fe17881c90596034c30e82c493fb0a74454863a93e317b4300476f982203b43b7484793e203be6c78d9101de301a31fce891d3a18fa126c24d108e304224bc5ed092d12be05784ae93f724bc7b444898ba613bc2448c6f0b8d27e6056845093eb323c2e149f39082210c14e49f182ca36ea4f7c97d0e29231e48588c70ed11d165848ccd161512ae3a2874311ce)))) (q (q (ReplayFast.packedGroup 6 0x43660382ff015e276423d810d024e084c271453789be301a093c921180d010e0ba8ab30c5230345d288450b3a30245b3838111e21b2433086350086049c4c08ae31695049e36488f10e1e29b44914043981a2e9455988450d9223c43308b97177e2ee42f68ab70fbe302c15687070a7e1c5c059896700861f8c1278536808725ac60686c911e2010c0938a7315b1259e4ba89bc92471cfc4b38a7c8c533024491862892f3066458549339d523aac145c28b0201248e608824b0c3e2804603462982ea16746058c11049617b44ba889b115a301c48884d9015e12bc109877884c72c544a68b0c82eb2a84561862918122afc2ce8c0d16ce2af451887df18160ab4604803f080617b45b389750cd22d2c059896b151e0dcc1b684990fc61c0c03c824f00fa05d4100420f8372248a0bac20f04e9010e6068bb30d9223c43a1873f008605d44bc896b073612944998505042a2b7c29181db04c620124bccc0d17662a845a585cf12f225cc4f98a2e95b3076c402462996ce18a455b49678086259a326c2ff026d18a62ce8abf181a1ffc36488f118121c3c53687430e7e010c0ba835d0cfe18a43268669046a0c6a326c19b0c992b16125861f13e92b0e1c08abe89bf02bc17f84de958305840ad815f0fdd2afe608824b18122afc30f8a01180d2afe2ce8c11049617b455f8911180e12bc05782f112ea22b426c81370426302a55fca6d06b525be7548eab112a0a3c14585d88db740cc36d84f112dd2af64ba8a66956f25d45334ab1876640ca557ca0b0e7d0d7e02a835e8d2f0b1c162459d981a1b242ce88f1106e0c4c45388a115422d9c536870f12ea2d2c39a8b530d2d28a63788a28955b092c24b492592221c24386823a907320e449242499ee23dcc4c982488b3b30442ce824a954b059c39f40fb81f61cfa54fc95b08a516766048c110b3a187c60380ed057e0bdc605459d980e30345d98aa118121b2453689750f9e296c48887090b3a08ea521cc0b1c8608b41d3481f9c5e30246058e43045a290a34cca990d32207a54ec3ed05e6116a54dc2c905412a4676689d688e320dc478865888df11c42374a8f807e14f2022c04501c52a3672f8a9494cf2d1466e8b4082970f3c0a549f9881627e2530cf7b1531221e01f8886949f0bfc1a84a438752132a51ac06900ea224a41dc70911310ca641d8328945b0d143334363879e0d8a1c5c1970c010e266048f710fce0e241c58225040128ae2658e88869b1474228895b06991f7e3fe87df06351e1e26585d68ebf0fb4305c439080115b67e18fc50f0e11ba240c56d0c1612022eacf531ec911be521875e87b33dec54c8fa286471c6c584423f9c5e20741868a97108e24d454a8e8d04623b344eb892f1ed2175435289cd0d561ac424a8faf18120c8c1ec878708de3d9411f8f510726278a200c45b08ae0d142004a079d920e0a4f7c0af0c4d26ce48d86d50fea40cc4b7d0430b0a1eda307c0af0c1d028605086448ec72a8465c8bc90ec51216242839a92cb0e8c61c83a092c325ac5a5476396a6201423f8bbd1615039e07380ab026d1b3636a87f50ec61b3247ec95b08a11d9e37088fc82232aa438a410d980e02bc17f85ed027a1ef4088810d0ecd24963e9864283af013406881d6893f198432f890b093d248e1278a2c8f6b160c33f4035974a1ed2006c0350019248605784de91fb29fc4ba8a628d0f1a0c34348db82da0a9a29ec4ad0735027e04f870f0a7922ae1fc84888aef30345d98576904b3aa41478eaa8a7b027c49685390a7a302c25347df81ba167204fca6d013d16fe60887f7108a195a04fc09f181216fc4818c0c8fab2f0c25147c9924e226a235c15108d603322dfc5bf013e302460686c90f9209342bc47c98b7e30343648c0b0f9214e404f8c09180e20943d447cb880612b439447c993a20d6a3d4cc1101da1dc21fbc40307ed1b8e60887f70cad1a5620188da8cd71f1c45945ff81da1daa2dfc5390a6616fc608824b081a25d45368a5b18161dbc60345bf813e302447b87f716ce30343648bb30f8e243c31a89f3155627ba07bc24d0496195a04fc53d0a72027c4968526813f027c07b89d114da0d6a11dcc0d053a302c41c87bf12de10ea07bc5330a72303407b89d5081a09142df40f78a7214f404f80f7070208ea293c70f04771dac60340f7981614e429d85330d2a2754496866b13a6273c6038c0d0dc6304406985270a7a15bc11d8c110d922754536824d118e1da42de82e701ed08ee11d890b0ed2092a11dcaa1181a2ecc53685270a762d9c11d85ff0d6732e435940f78e7e0b342f180f68dc730343648a6d0a6614e418d873911e20c4c474865710ee08ea34ac09f14da24b41ad45ff981a1b24093873f02ea17fa335c5330a7219ac4ea8245081a16fc606466b813e14cc29c8c0707023044074824b0bda12bc1f98197181516fe608824d11e22a3a07bc04301ed03ee0ba8742813f027c07d85390a7a301c3b544ab842604da07dc70f095603ec5368c0d0d9223c44b1831313a2303447886c901f62e84293853b0fa912ae07d8845181903ee20180fa86f31b2417ecbb305f903ee07d85330a721c3c1228c1081f7100c07d423b954230345d9871d0d92149c29e8b670c6a17f428787c70fde1fb454884aa81f703ec11d425b94da1cfa11dcc110a6614e412240fb8806) (q (ReplayFast.packedGroup 6 0x6e00d8285051a307a41ac9dd1069209e608884511e2209a5c5cc1111d6243432c4b89922a105a025cc0b037e15c40254b858c36274430e8381182106be0ce81af054d2d0e2f687ba859733845a141cd92160b2c39f406f80de019422b406780e6019c22b405185360dac0e680508e4b304c392843096bf161c6058e431c962d7a3bfce87100e3a8c3bf4b8180320054052843908ad19ae60689030cd52dfe3648a6d0e852de653f897512b2268a0a2c465014a05140664b77908e161c7258a8d1d120e4c1c18c0c9037410c3dbc5850f6d198e18d88e48c9b1294471410d874e04320fece95103502a660380a90c99044e3318c08821f043c08981fc8cdf066c33746d38da618ca3c9c45512b62d9c58442339caa395c6058793046502660598136811f0264047827696eb065430046f587da1bd25b9c439109d2dc61c88b4c96df115c26c89a2809708a402584da906730345d1865e8c9320cc3244b6b946a09ea59cc8f716712da61828b6895bb274456e49b3892a1ae247dc9d108191026256840911f50c0e18183848e4706fc37c8222806700cc14d46cb8d9215da22cc71b15de173c22c44d38bde134a119c2330541157e7a8855f1ed6275c3568fbb0d6a1b2c4d946df8e461b7a5b4c19906412d860ca828096bf1e3c5aec7c315192d1e603805305fe2d1a395c99d132e2cb2362c72b09e61b1447347af97661eba5acc97511d917a62f48c1e961f11fc5874b5191de27cc32b48af915e281a2d0c5570b411e3e1df878f136d1286603814509412d1e60384d5024d2a2673e8e87151230323decc0701aa301c17f80af099a1ef259dc8f116731c3c32b4b339d66271a598c96b15422d2a597c1651b752cb65868cb916111ed63da835e9197232c5a04b2b95421aca46ec8dd1681274e4e789d3063613a2594c9cf13a62c9e18d8ab68fa72a9c3e98b0a898b13144a74b259efe1ad2591c6810bea3032590c09f12412c7e1128204910f221c6044aa599a62a9417c4b1d959a2c224d8cc1104aa039415f410593620412405c3710f950e3e40588b085af0b5c1c74b1b91e22922583c5ed07d6172254cc37d1531149e5368527040d2c1660384c711112bf62018afc821b19f40868310960323c41894aff92b625644b44afd899a222254cc0d315312bee6088913094d2be626c888891f7035447d4af792623da2041c25101050b5616a82d895e713ec284887987d621e2573c62511f51b361d586cc95cb1c6c3898b0a95bb2e8453e48898bda222256dc513174222fa56cc13f180d2b1e04f892095870df416582c4871717b4127838a951316541c144438f8a110a1dacbc115110e961d283b4957f20b431a46b38d662b02366c3c90d9927e62f689f8957b04fc3154351827e0d42555c36711f50de6606884111e20de20f8caab03e12a6616581bb06a12a5e0b283a8952b3dfc4eb47db982206ec3ed4a9394c217844c98683112a1a02540c3f105e6115a53ecaa310a928de5e5895913091ece7de8fd08f1b02bc09e470b978a1eca2e2c70b02561712354cc1309721e3218fc131026a0c7a099c12b02650ec635483b0939b27341d846ab8d521aaa1d6c9cd0d550b5e16b83ac874b0b5c1d246b595261ad24ffca931f51275e5498fa686c30d8454b430d861a2a5a4e3cecf13ad26de7308a948087010c3b5486190c228da24fc2f5093d231e44989b688e311c460840e781ce301a458c471182107c64e381f08a4f2444293483b849627fa41cc15d11611df6098877c8037006400d42c3849a0b0a16dc90b05b513fe55c84fe841f13dc10740d1954e20e2006c0d100190ee612688c680b3015402c41858a1e06120e3c1c707710ebe41d83ae8cb71bc44b34149980e052432d4a7392160b2c32b492192421e6401540eb86e603aa17ec2fd18190a7e3e9829e94df093c12887e28957301c17f80af095627c21f2c03d07c914be3a28b0d179a14ba527c1bd03720a6a40dc81b075d28662f6827a81d706f407549b391ea3f444d940a3980e054c0514a1792ea2d024fbc27500d209f231fca81073d138e759867c8707138c31f431186220e0a4b3c5d307ce2a1a49cca7f0ec1121624d84849243248460487df180d24d6384870d0539248e0b4829c9243238c01548fd8ba622fa471ca7f11c51b36815901b09e21b32265c4cb0b290e565d9839491933044178824b057d20ee73e881a8fbf304430f824b14011c1e50c8a171309198e1018c3304010c3e1878a948c5324d454a45e19efa2a622cec6f9040114fe5718ac71695138e0868eb28137026c2f041579ba2055c6e74133826620ea1dcc0e914dd0d4617b82c4842723f458442118eb221ec43b81e682eb293c60340439822092c5048197008504362fa8e9482032a845a4404381ca03a409f817d127100ae080802b099a301a015cc0d0b3a18a40ba8845156617b402181011812043401f8975095a0e645b38b41181623c4518802a821b05d44b58975137904066048043007e05d4559859d181a18a442285ed174a2d9c4ba8c0718162d2c45e8b4105fe25ac51887ff02020f041e583b712ca27641a84101821a0e6429f802b09b21394531829d0cf6254c4fb83b9135a06b430b855c8057301c17f80af024e00ac1088213040220b427182770cc6147404a81008a7f301c17f88c910560b7410884d9024d) (ReplayFast.packedGroup 6 0x1c0c55c81d506e61264249836d14021c0c55c8371130208740118137140212642498b950bda170c1b9836d0e062ae41b88c0b0916126c215841f181a13f43f1819716ce08d450b831b0cd202cc22b86df10d1008e4c08b9509322804513837309260db43818ab906e228fc09b85ed06ce302c245849b12d6008c3cc81368047008c55c82ad13f2256c0c08b67142d008e3f1802300f21ba45b38235142e274c18d8059016619a460640599816065c60484570a3a0d341a78353067e017c19e892100b21be4039878c843b2d9c5a541d596ce075202cc85b00b208720c0c7ff06361ff417c88de826f0dcc24c849306da28043818ab906e2302c24d898116ce07545a5896b06ce0dc45b38499092628046098c0d172a17b42e1851306e60db43818ab9144e41e47ae8f492096302c245849b130223b450b8b4b0e6a30245188b53180e1b4c05782ff15fe04dc02a89a316f226a453d8a85148e294c2dd807f0dfa10e43f188f116ea05e441b87770226154c3a58acd15be06020eac1d5142d01fe056807f0c89060660688391f5e39f43518e431816302411683611d161a94717881d1c962a343bf86ab16ce304c2338f9b161a2c240c0819919721ba41c48e950c021ac46dc849502ca1ae440f8a890bae271c4978f691efe275c7dd86cd14c23d947a8896f0cf92e664f4875094030dc45ca8499180e280424d848b09260dc45ca8367173128065008b3918112e662f68aa91816301c17f80af026e01543c686d316ce285c3fe87ff087e2de4033851d05422dd43c08c0c972b0dcc1b68b948c1f183c603478d8f1a301a5cac24f05360942369cc0705fe1b4a4a1c2ff180d179e2f785e7129d01fe20e845680470304011807e8da7301c05789428d6f1adc3694a8381f62a0a0fdc1fb18112e4e2a78038970f2e1c60946cda0363ebc34e83190d99025e10f8029012d11665aa845892ab06644aa4237a03608da491c1a512452e46036806504ed2e3e19d842e846f407c11b4b8d94160e7211bd02b09e208da5c3c32d085d2e166068ba30e3917f62fe8c0c96fb302c17b85728c7b3024481863c8bfb1b0c2fe4b7b8aae14b25a8cb671542251259ccab30dd500a610f802906412b163168cc1072d0b2e1658b44950f318410c49d988ca10ca4b4cb55007e302248ecaa9147d011649b8045086d113e6088845089e2d4243ac43506162474606486f98220df409f8770811330344228c0d0f8e23bc13340838112020a436cc0709aa04e2417c7c717462bba344c54f0d11209e2018ac48f5b277c471474398260fbc19684348dd72d9c372c97512890046009801107d617b422846cf8a262e8c54346658cca1d1c3a0830b097610ba064c4d9099a2972013cc0701da133420182f112d22bf405780270192189c150466d8dc20e8a327c95b12b211521c1c383181918fe5bb8a068b77136453f84568b6702bc13c44a1908a21ba023c61d1822011c4228c0c808f18740238c0918221fdc59c402d85fe1282012c02d004a04e2018c40500620a6a141c283181903fe07f8c0c8af3301c436829b009a0502023c04718190a162dd863e8117302c15086f90116216a023c285008e0cec1004285850a301a220c7c70d9d0a1630e8c11108a0a143ff8b3a8823021421c437b88220a7421f867a850b186c30e8c110a4a16cc2d18047181621144788483060a0dec14281bf067616c42cb86050c2211041178539104d11063928579088210fa2bcc30b082219ec184829c8a4b27441c0444186160c221bdc8f10e1e06fc42289e90ea21af4059855706662e8c551885516ea09ec435850f0f8e1ba4150828f06250a1660581bf0c3a304442282850b663244026837b055a0a6c47886bd105e1bea1bdc37b0c3a304442287ff16750dee023861d1822211459d841106f6279c18d437b867619ec18d403386f600ca0f3c22503cd080660989d10f59047621f87808237046c08e81fe83cf065410f416797461b945cb40ff908a23bc2bc40478c361874608804713a20e02023c5471826187460888450b62165c30d8047000a03fc60985b10b2e118442740ff8e1e2cec478846101fd011e023861b0c3a165c2d88c0b1822059c38781bf17062dec1ad86e1085e24dc18586f90aae00dc3274167954618742d985a30882301c0238c11108a23c459d816718160134608884511e2120c182870f037e08945ba88310a4a108c0cc80811606254c5d18a7d13d2071401b820082cf2d9c605861d0b62165c2d185b3009a0aa40df8557006e1e8c0b3848316fa10fc33681a50346000c0f3416793b20e6a07fc431086e0c2c370873f01f61d0c1ad8167170e2e0c5be843f034a068c2608875036603fa023c61d1822211459d804713ce27a418d41e78982079c0d7466d982610e4218817f06161d34336866082d710bc1cd830b155d011e30d861d0b66168c2cb85b1050a302c608884511e21c3c609835b0dc210bc49b8437061605ac2ab829b0072011c21c8ba314fa1bac18944418c3a3044422828c850b0dbc648861b0c3a165c2d88b85181a0a142d985a30881080e28787c70405193e422882b0c6a15e4416444188823044422800113d20c6c59d44419822193c4228b8d126e10dc220870f11e2302c32c83050aae0c945d18a7d032a09d25c6c6e10e1e0d6a146cba310690a165c2832d1825))) (q (q (ReplayFast.packedGroup 6 0x2245b382ab11c203b452c84e513ce0c6c10681cf09d111a65aa846880df304c21c82a100de1c92236c5e916ce11b22f4c0890bd22d9c15886b115722cb2358c199095e301a2f4c5a701130224605441780c2304c5368a5e81131c5420b85e912ea02222f4cc0d056e0ac44708c1315b60b744be897f13e617a40698c068bd3304c60686b10bd1022615b88e114b2024c15888eb154213944f3831b01120c7c5b38b4091f70ac4428813e811330345d18c0916aa07d4477808891d70914644821c8e2b1c5415b82b111c225d45368a6511f51c5638a841712260ad415589751826302446283670bda09fc47583d48e230d1c38848eb96ce0b92462c195044a087a38acaa112ea2d9c38a4417882e03b46034275814e09d42f647ab8a1e07ea20bc2b1056e23844ba8a59081a08364ba84e511c229644f3831b14ba0ac4606897516ce26b41068aa912ea2d9c5a689ad134605cc2f68417174621145a9897516ce26b44d1817315521eac5c48b2d08fe2b3447581ae882f288c5d18845162a2c4c56681af118a23ac20b8804944711b40cc84af180d27664b4896b13b127e601e822903fd244e15882b7122627e451185ed0439288e15882b71226288c5508bc109423032511c9dd081927e660988e1068203b460348f786de1c42461c8f713f1073e46181ce942f29a46104a0182e626b24fcc7f7149127ae47883a293b328ec47c49d3981a21142a949c1863613221d0c3cf074123e64b58969073518e65a988f914e22e7431c497795e232dc576495594ba335c52d491392262ae460380e901ca1424264491392261ffc3fe88a911c5254645488e2924339f408640d18ffa034213ec27504fa01a437c491381da301a022c2250089018e6098339191e288c031875f80ae10ba132c0dd04c913265b38a1684ff13243af4097812e09fa049c093180e03a407286f0921b25d413240c18182008414d48e5981a304c4e88ba50bd11c1660485610e0a302246fcc1308721c92397cc0b087200a4024856f045e130a382c7050dfa10e401e872e8b4b301c0248a2481270ac415b85a51826024a379c4b9007e1bca049c5d307e2024a3c7c54f0ae21522049c5ed0b9102060498081043d03e62e280f88b4b0ac415a82ab0546301c2d282b711f60e02188c053014508ce0778e7d0bae211c3c78a89181a19f41888825112a001411948b78ba60ce458c851490d3155c1b483d490b7304c04689d890a3065c4f8482f86760ce438d8aa315d5206e7b2870b94c21c2c7b94801981a10dc39286e10616297447883091435165673e85950fbb2cbc40f478da0661b5c40d43a186660e8211bd033046d157e6098f9b08ce157a3b6cc0b0dfa087a0e5c1cb06ea1e8a339caa1116d087e605821f187e0882322cab512fa2d2a310c39109a22d2216fc7f705be1624605460d853a25444fe457996ce098a276cc0d174a1b24330444f88c21152225c25309d90276043809d0c89103e26b860c87970c2c18943b58ad215bc60f43a3981a1b0c40040c7818e0b421cbcc070af20a6c1ab83fc86ef155c01f80d686af302c0de82ff009a185a18bc3f90c361b3a0fac7c716aa07d2183c67305871a1418b41b196ce0ed2044c0890f8e06c4417429996b20c7c60441df93ba29fc4bb870d03be29920fcc0590fcd077e559870d12ee077c13283770dc2256453f8b67169a07e42ac844b0ec90996559825f96ce2d020efc12f0e1a04ac1a186e112ee256453f82a902d21ffc608825f04ca29fc4ac812f0e1a04ac1a187ff182205a412f86e112ee18840ef8b670ff6268c4d78c0918160f5c18f8557073a0e8c2dc80bb0fba16240f58299122601f41e54265967226f45b38c0912d6302c4d189af14620f5c1ce83a314da304c196837d0c3e16246068913051a0b0c177819703d60f2a12fc367081d07e638689771822121c1bb812f0dc2256453f813115662d9c5a685590eca01543428c071816113c5b38ab3169a099453f81bf03f215c417f895506ad07e63b0820d047a07e460889dd10a22e2442a8397121a308412f83b483f30bfc1ab83b50c2e06ac32881f90aba0c1c3ec444f9812113c6064307860e27023b2c9a3135e0c5c1eb8b8c890f04c40958ab316ce1a7a1e5c21f07960882225c70d025e04ac1a183770c4201546058c070dee301c076848708961de2385ca61152626d47b841cf8332073a36fc49108ce3f320f8c97303e11b4e60385ed015e0bfc28e813900ce0a82366c15301991ac61bc82f88cc717c44c2463f8c3a091230cc84511e21c5a2f4cc130e1e29b447886c915061862111c2ff00a6088a2f1c1e70871171650587468b43178c2f444018bda100225ec4370dc2129453b42bb921623c415d4493899a1d921b0c3611caa0c3440e8e2f1c5a31ac72b448f8be22f421facc1307ea27aa1aeca0b06b904360868c0c88130d9c204431186220bb61768b7688570bb431f441f8cc630421c7c38f18210e264ee870a86ff04c42e2402d805a301a0f3c1e718150d4e59d8c10863f0da42d042e58aae2cc216ac4bd05a9087624785bc83ab2b14608408387fe020a0a2c08d02890266182809883032394608413786fe1db203cc9e7063d01ce608824b05c9017e3ff8c0d063627cc35e83e8802b005c00a823280b3007400c82328047126c249849918160dc41b9836d1402) (ReplayFast.packedGroup 6 0x12dc16c416182b205823c7c61b10151e3637c84da8e5b0dc424947119c860d8418787111d7e273454887dd0e59137e26684de85571a94155476d95222732155c2ab13991d760b285868e5b3a3474482308da30fac368471180163a3435243ef87de1c42395cc07014a019c09c43a78372065c1104283981a1b2414141fd874e07f22dfc8ef0b7d1abe04e82a083fb2c8c0fe40a9980e014c05446ad8fae055c2ec8562866f304c2308336870b15bc1c2469989521cb20bacc0700a605d234bc4030f79050e05782ff16ea01a41fe8143054110364e8840c8d073ebc18c467d981a20b441f46719402268a314c69914c1140e02385028c17100c30d85c68be7301c052806702791786488870f0571159e53085e10d421a0a0b3cbc302cd0aee14d803700a1016e185805b06120aec606455f86e2186c2a4454d86d2074c3c7450580a61132161c671058512be387887288d3020c284445b8be22f0410e43459ba2373c3eb879513c10cfe2ac85571812240c3ae416182c2266219ecc0d1206153218ecc0916aa0c72174ca8706410ade3fa878c846f40ac36a8236856b25d44dc41438092050a158cc13013e0cec28242ab8efe2a4213dc70f04b509d601187ca8223170c64885c0818b04c409589c081870ba434b407d9302008c44d4029981a030c6058aa1056e0ac40148061133a264426488bd180e1ffc07680c500fa304c08e88ea81870adc0148c0b063e2d6460440bb8a262e8c45f402998162d64717881d061a002c6dd81650c523a343528029180e03a407285092096302448980ed1fb2034c6d28f49045a02ec83c8ab9012613c4815901b1f5e0184721881f1d1208c435580c3180e03a4072850901da031403040c39512271c497855f133a264453d872b08922a145958735162e2d4c2b185f3018619f2062c99d16520e02040cc0901022c7a061ce7d074d01ee462807a817701f4603407b8bda01ea034c0a700d209ea03ec913002223ea03dc3f10c1500a60148b6715720ad4155807b018611a42b88c0a80f72d6403e8c1313a200a456380bb00f6302a061cc09012f2314605407d80c20ad4151807d012e00a45b38ab908d215c46054097981221a460580bf0ace1ab203ec91300c2136421c85b7080101ee4898c130126025c2f68ab900522d9c29984691642302403084d9056a0ac415182ab0b6e01f406286f9067a081419f807b0a0213fa05fc9f91811025e5e182b50556244c56e8c1307e200a45b38ab900c213642d3859b181615c42348c09012e066410f876d0452089422d83450e61025e4cb89848053030c05f8029027e301a03ec0a70b4e16dc5b5402989f6269c03e891301860d1415a82b100c20aac55c84d91816087c014809710aa2b742d3859b149a304c398891d044a302204bc275012d030e2d38913056a0ac403082ab180e030c55c8bc315ba304c088832103321aba061c4af0f7601f4061813e8d5f265c4ce8b028d5b26444de460992ae27f22b2caa309410b6616686090aca0b621a3c6ad0d5e1a847b4401189aa02bc1a380108753211c1d44115822a050248cc24d18e21962238c6070c26307a08dc70f08e1005e4278c131812005c37e811b03fd005e00e801716e6304a0ffcc09126e10bc37c811903fd23ce125865881b7304412540c5818a036c22d48bb8fae055c54d8562916b392c546444f818a113a398c3f100dd0fde30d83f68e5b008c3944725854e26fc34445ff84961f6a2f4c40315fd146e55c8aa3048913862ff8c10872b28341ca41b38f8a06cc45d88b5100a2bba1c1c949127627f2103ca6d040d01d64aa8a5f13be249a034c06900ea115a060c509063d01865ac806081133024114803d0a3501864708061180e03b40608c1318122a8c605808912b6244c15a82ab054617b41f886670222118437e84650c2e0a8401e851b070607fa132c31b04c9048e196873080c30adc0918061180e03940748509048911b60c88220882f29b41c9c6c90e910186470840307e2304c0308a6d14bd048e470812308060fc420b412387263e6c489846d08ce2d9c0498aa1209640ac83c84f11c860d840058c0b0112256c7d7901b056e301c6dd80d301da05946d28fd916be08347468f49181238bc40f86a5045a3a2411886ab1cfa2a244e3892f09c2043405785ed1b9e048c22843938726301a236cc13180e0e4e47080ed06f21c921c1c96b089104b660984391392272a094cc0d108a2c02088c129025a114a060c9d111e502260448ab912263ebc049901b056e0ad415888e1054604446038dbb01a603b407480e51b4a14241c1819900fa030409f83eb017602fc5b386630b86199c606819915720e4c39287fd12310e4e55c820d1826105423680850e590e0e7a481650b0e0c34005902b20961c546058e4316be2d9c746820d165a1a946048e2f103e2c5c58a822d1d12158c1c9823107061aac4e3892f181208b47178f491fb241e42788c0d01a21c942f4855e8e4b0b74536897f05f2297a38ac5ed095d1ac638d8b2c8bd339f4086446d957225ac224cb6712ea2d2a106cb55089104464ba8110839f09d437c4111839e2f0c2368af50be2022410681111812302c48982b505620aac47088c5180e03b407284af09aa296416e807d00c2304c06082e509c9083610680ed180d13961ea860a839f2d9c4c28c0712ea)) (q (ReplayFast.packedGroup 6 0xc3c2eb87110ffa412c75f81c11f5e3aac60984671f361c3c4788e7d06261dfc743830b0d861af4548859510a20a7446a851913c6406c1a384950d7213c42168229044a1bf44e588df104a144c19d855310720924815807920f2115c7a48f510fae1a847dd8fd107561b543db904320661fd41e4868314c23d947ae83c70801115e60986fd16d217b40538793159a0ad2216c8f10e1e20c45b38199169610b45668953161110b62a98ac912a62c22096c439006e064414d407980f216444ad812c848f2b344a98b0881eb015447883050e1e098c07a84ef1572304c189830b0d861af41238229044a089c37e89cb11be2094289858d0ba2173419d85531072068c21683b5180e131c395442d83820c1402a8b69085a224c053442d82d20a7402a8a1b166e1fbc46b8598848f0154182826301ea07042998420836f1cdc279874881eb0c1413181690e1e155c0e08c1311e20c4c18586c30d7a214438980f500aa0c1413181690e1e23c418986bd0616214436185570382304c37e84c3089a10840cc8b670ade15a4442842d067620fc0db80030872185a0dbc71315822b94153871b0be209ac3e288391612191c576860b17522ebc4c68995036e091c50b8a5c81eb2094219874306760ccc28985531072068c45586f902d20a7460985cd0ba21c4c50d80f5063e26844c5858b118e029a07ac953044e0704609830500aa115c5b3820b076a03d43588c070b3202940a885de88af0c1402a8b69166e1fbc331867111ad03d62f680a713ee115c38080f5006e0dd45bd48d789b21caa455c50f02d21c4c02a84c3089a06645b387ef02de20340d18113053a286c3a08733148a166241fc83f03460dea442c16906261af438986c30a2617442a9833d05e6143c0d187c5000e044c14e8a1b0fde254c0b7867116121d04137873687970f2c219486389ae131c4d548598f2a0502131c26315720d4c26480a191e2015427d84f906260c2c05081cb06fa0a6c27e40a1827e301a044c1cb01420a6a042c1bb182610cc231845f0dfa130c21083b5058e022404288de84c7098c55084c890a3304c19c85d3085d213e5b3820c84c70d4c42783530c3a0c7c4ba870f003e23c45b38aa3107e1f14478883f02521efc36186bd053a0b0c60382a70fde098c35981990be203dc300484f8c3a091241fcba313a5209647884310f62144c33047ab816602643bc88b089c70c6c4668946846736ec02d8e7d1d0e3a746068c070466138c0ab896e8c4f092c31342f5981a2ecc18982f50f56197a3ddcaa3107d1dbe4e88b968e773aac42c8c0c8deb0fe42528aaa8c6f1a1c501882513c9105e30d88aa829b053420b460f9f76218c3db45fd9d3a21ca15bcfbb0d763f4447a891b056d049e60384cd024d16a61e483ab056d16664a9867089173afc6058c09045a0c3c515859510e510c621b884f08620c2c25d88f10e7d0e4e5b38b7886ff136453f88850a390d3e4c084d9091629621a6cf510f750d0e4788392852b27ac606429396ca2f1c31b42839822187c457425991ae29620b3cc0d108a0a0a0a7c3a90f0e1a047ae8687068a0c9a013c24b180e009c17884cd00d104d67a98598826317f423e401f8262007c605824d026a211460641358ede301a098c2351826007c2528371029e04c421f81351816011c0008c0d02ce301c0d4c38b0de902de6068ba304ce154c0d482a6803f302c0238001026204d40a7843f003e30440e9824b094e301c09f8c0d10a220f40b3401f829e04c421f870f12e2296426c8047181604d460382ff068617b41c280af06b616a41bd833b1576000411a893b18260fc45c0888908c6117c606856517462f0c05b86e109b20dd4307801f073629c4285873b000e2c4412c40b78e020d341bf8b75069e10e414a80030092200c41480b70525204e4ea89d10b79202e30d8a58826f2d6409b8c088bdf2d9440942fb8bde0bea0ecc1d918151a8654a880b0d423d922a7c54f0d1214b43708aae923b17b42018456904f17b441348fb8496140a477c7c7175e2d6c4ae48c598260be428343bf877e26dc72183a8915f304407682f705710ba61748c0a90e739f460689e30d3217d474a8786905720ac55f47ab92161eaa2e1c5131746170a434cc0b00a60bdc10b4847951a1f0c02d46db87661b6a414cc0705fe20a213fc229044a09fa41fcba113a2215240fc30d100d0d2e1d48786852f014c1a54105820a1d62148cc0d0d922ecc3354273851e04a202ccf49152a202c3f38f6500b2280c7a88a2b115d09c6148827304e20a5c23b856480b7016c4db8e43152d0aae35182aa8edb161c18686a5100e1db203dc07b18150e5e1cb8c0a897b12f460947318e62304a007c75d001d202e7c089d68fbb3e044ff46b59f021ad21a3c931068d1f5e4988f6a8f9724bc1a347bb925e3daa365ceb5138d1a6675a8a0686c30d8474545d786c23a32005c36100150c361868e8c8b0f0c3400540ef81de175a1dfc847077d0596423858680b705941df405780ae016a1c1c38305390bb617689208103020460545e98bda17a2306ca1b0c190436176810c8bff1b2c60645b393a200d2282c5051815140e2818a1282032d9c080411b8236304227bc5ff1821103e1f6869885f70bec207444b89ee112a1bfc5f10b6504be097837e8b7f16fc608440b8bda0944205811085b3) (ReplayFast.packedGroup 6 0x171a06fc0ff038200c403c8aa110a210cc5c3842f0676037c361886510ce2bac38d810f02a5037e55080df12d60ad206fc055060a07042108b6704421fdc469816918261c3c4788411016a037c0cc87f70382143c0db882d0dd20ab409641b795421ff414e82470c89037e4b1810f11be1ba403b81850316061c2f682e10c5e140427f85c70b82045c08f862314de1c0406f82da835f20145a541538006237a087c30500aa185a07fc03116ce2ada018c03100f206d460981b70dfa010428985d301fe054c43287b10676043a0a9c1691826144c37e82250452155c0df81b50e1e23c41f4850f101a079406640ff982601e40da8031036e010437e822504521c3c4788353122603fc18588650f62272c19d81ae81ff144c2ab830500aa03fc0b78a2f028200140a986f8819b304c4e5828f019906de387830500aa130c0cc8b6714fe25644c28a15178e28843a881b702d21c4c3a2873711aa29920dbc3530802187428d89270e8a1cdc5324031837e01e40da8c130e1e23c401880410a2606dc0b4826306160fa4287880d03c9098e0db8c13006201042e985130dfa08941148557037e01e438789cb086a0a3c19d80cd10ca043a12ec0d3028107960f2873f0e8e29a40b7819f145e080e1af80050d1e1be42be806b0f41079608c8822838b08941148c0710c61b4a087cb3512b9033604288f107d21d1c287880d021e033405341b7982600c402085130aae1c3c18288f100aa0d4c0e2830b036e03fa0e2c353182600c402086fd044a08a42ab80790e1e23c44e58435051e0cec04280ff10ca06ba0dbc16f145e301c00286f900ca01ac2ef8061028106be2e985130dfa0a3c042861d036a0024575851a8013301c052814508d61d044d580090e6d03fe1f487470a1e1f1c3f640858d9a0294603404198261bf403c81b50e1e0c144788055086610dc354830b06661cfc3a386f914d205bc0cf815300ca301c2ef81410f4201843d283530d2205a41af4031810a00c45508c1311e21c3c0df855700aa0c1426181990616071403c81e504362d9c0da8ac1089a01042f6804704060442020c30b0bda080c2e18634806302140b481bf060a01545b384c30332155c03c8c130e1e23c442880310a26071436186bd10ca1c4c0208b67033205a43898ac11826144c0df88f100aa06bc4a9831a80831ec419d88390fde05cc60385ed015e25d4463403190a202140b481bf060a01545b384c3033201e4609842f08662e1c19d80310d861af44338713158220e4153800311be185a018c169037e0c1402a84210ad215bc26185570e1e23c4018860505e602d420880410e260ab40db404180aa0c1419d88ef11e21c3c0b480b511a62d9c2618199036a03fc15681b6806306fc182805516ce130c0cc870f11e200c42ab844d167a2b02018c63512c62ea45d78b3d02d206fc1828055084215a42b78b67098606642ab870f11e22b0413188d302d206fc182805516ce130c0cc8557036a1c3c47880b5082203fc15684c3037e185c0cb849704ba10e418a80410061098e17982d50e8e05bc0cf875906be2274349826b0d1a123a101c30b03321c0413481cb0c9e03f44c28b090e7e09ac39b41e5967a304c20d88f10e1e06fc2ab8055060a130c0cc830b08422d9c560844d03ca14d401c84390c2d0796609841b11e20c2c18280550842155c31a86170d9e10e42988038838b2d9c1f4844d15422b020dbc4c3037e185c0cb828708720c540208030816b06d405a82d30e7e1d1c534816f033e1e841af86910f4903fe19d8811038a25dc39981e504d606da042c1bf060a01545b384c30332155c609870f11e20d4c30e8085061603fc1f4844d0a362b0207fc30b0c3a304c0df830500aa2d9c26181990aae146c07b84971582115a042c30500aa130c0cc81bf08020d4c30e8c1305b210842b4856f16ce022403c870f11e22144042851301fe1b0c35e88651436146c10182f3058e0c144788055158206bc4ca8061058a03da101c7b1067620e43f782c3053a301c2cc8af881ff304c289855707d206b428787c7105a044c2e2816f033e2a843f740858866155c0df835318260b641828055084215a42b782f3058e080c30e8b670986066403c870f11e210bc5c3808504c603fc36186bd10ce0aa450d830685530aa414e89530cc603dc088445792c6113628787c7196e20b408985c502de28ba208c0bf082110b643d8759129a26120d7c305161206bc30b878a88032a9c3214307867620bc183837a81ff03fc1e3c0f7092d0aa630e82a906fa301c44b891e84c72a9c25a4089837e113203cc08900f2304c387830511e2015413181c102d21ff44548aa1078e1bf4412833b06261af446a887106350f1e550870f04422d9c0cc874501421af43198a1f14422c0a131c08915421322050caa111aa0c6c5a58acb10e102264788c1304c61bf438788250796144c19d80790626154c35e87bf011205a4454829d0e262354438408991e2304c13186fd0e1e209419983cb0a26154c28784250df20cb403c805506a6244c05081cb06fa02240bb426380f206fc1828055089a29fc4ac8b670986066438788f1051a261450a8a210c2e1d4413181690e261d145608b1701e9098e1a980a10c7d03d6189830b0d860a9c001867111be286c28981a30aa501e602a826302d2234c07a8e430fee))))) (q (q (q (ReplayFast.packedGroup 6 0x304c37e85e712ea255452e84d9112101de081811480d7001425d8c13060a015425284b9001208845b3819900ee0154182806b001214e4210407795421c3c4788a3d15820ad4137899514f62d4c58484f3162e23fc3a086c311b501ae721822d000a05947258a8d1e920c1402a806b060a01540df842100ed01ae020822116ce0664550820d1c5e0ea45158aa1041a13c4815904b182612e46d284a51fb212ec7cd870f156e25d451e8ac1056a234c6dd895500d609bc4c3899514f6267c5a98ebf20f23dcc5848f5d162e2b3c23f8563203606d4755823e80ef1c3c00284bb1826129425b81bf0ade15a4609830500aa185c2f6897514ba301c05785df0b7610e40aa82f280d72acc52d8b41117a05a421f4065889a0fa201cc16d0e8d00c6416865c8013070401c4005806201ac1058c13044a08a4004816d060a23c40328513000a144c5b3816d0e1e23c415980770e3a2cac15340778566144c105816d02c60c1402a85ed014e09dc4fb828f01ee154c18981a30f8a1af41538519124e0e0c0e240058df2272c002830b0cc217e44e188030b1e09dc0578c0680d701540188c6116d201dc60986fd044a08a400488f100ca01ac4e5830b07d202140578c06810b17b4550864f16ce2c7415a406b80aa31845b486fd056605b42f680a70e362a843c98b670e89019660980310dfa00240b681630e1e0c144788055086610dc19986f900ca01ac603835f0282177c3478061071a1b8c1ae4077982600c437e800902da0c14478805501be0ccc37c807716ce082c2b780b51356029203bc0311826037c19986f905660cec37e807700f200240b6870f11e21c6c04285130bda044407b8aa1166a25da042c0311826037c19986f9056600240b686fd00f2318438d805516d20cec0b180ff010a1af4389883915d60a9c3df829d12962d9c5844085982605b40b188f107d220541af80850d1d03fe0188c1301be0ccc37c82b3001205b437e807700f20cec38788f108660c2c0d682a70bda044407b8aa1166a283a052cc07014a05442638138816b0c1421980b5079503f6202854881bf304c01886fd001210dc3d888f107d220540b6816306be1a3c1c6835c816b02d4066c877085902d62f68b9080f3304c19c85d3086d01de0048163182600c437e8077174605b45548079016a2d9c10580cd06760ccc41c86f905660a9c41787ef0d661efc32880850fb1033660986fd060a10dc3d8859f0252270c1088005039d02d60048c1300621bf4478816318c22aa45d18055106a0894114816d0e1e2da405a83330df20acc38d882f0f7e10fc2b285f1014e1e4a05acba3106a011c2ab84370f62166c1848549087e0d3c3694085871a0d7203cc81910ea0cec220407798260ce421b85d2806300240b6816300622d9c550820d06ba19fc2c1835e808328c401cc1bb06a500c61828055037e10842ab8009141623c401c830b0062203c55f8076806300c401c830b037e00245058c130e1e23c41a9861d0082144c1e340778a6614e436740418aae20ac3e38634806300e4185830500aa06fc26181990112155c0048a0b02c623c400f8031101e20b44b140318aae06fc5d1803080730c1402a84c30012058c0b68b6700720104407805f8f6a0d72020c199037e282c38788f106a61004020851300be1b0c35e871b053a1c4c3bd405f90a2155c6098abf10321f1c4ae83e9171d010630e8c13078d00e61828055037e130c0cc80890aae00245058163003e2e8c018880f10561af418d403191e2100414e86bd157e1f1c435400980f2304c387830511e2015401c8041006205a4004830b07d2017c07e81090281002601c8c130dfa089411480790e1e23c44e5828f010a01dc0188c1300720104114822513961bf403c828f010a10d419d81690ba6144c0da86bd10ca1464575870f11e2002203bc747028a301a02fc30b036a1cfc3a38a6902de067c1018444806300c402f8aa100ed017e1a98c130072010403c870f11e2015405a830b07d21f1c02f816f088a301c00286f900ca01ac2ef8061097d02d6609803900821bf41128229006201e44e5843506762a8437e828f010a174c28981b50e1e23c4427805f10ca0024575407792d6156a02fc3e90e8e143c01f8a7303f500e603c8c130e1e0c14478805501fe07043fb822116ce066401c85131542017c18583e9035a143c10281190e8e05bc0cf87ee80bf304c03c803101fe00e403b81c11542017c4b582b480bf01541828aa10a2608840cc8b670fee23c40878439000600f4416867d00be1c6c3bd4077954201dc4b582b480ef015418281c11826174c5508513086a0cec110819916ce1ff43fb8169036a1c3c08780770d861af4432892706362ba45758b53169e098438d8003139618344a984e7180e198c2cc84d5170101de28980cd007a20aa01cc30500aa03fc0e0822103322d9c01887f711a605a403c8c131542037c03b8aa1007225ac15a403988360c2c02a830516ce2a841108199036a1c3c4788411021e046421c873f0e8e000c01e803914d2067c44e8abf130209ac12b81ae80ef10dc10d8339066601dc1858aa10e1e23c4159885b00ca1d1c0b7871b0bda1d143c9407780ee25ac15a40778616015418282210e1e23c408782a1007a1ba405f8abf00ee061408c80b51746062c0c385ed05c2140416d84ff022e) (q (ReplayFast.packedGroup 6 0x17b44228c1307e2093408885131426210c02a815512b625344a983f5023e27b40ca857f180e0714495866709b6257420c8415087214c4144423f96b230220fcc13f0ef1055641b824d0bda23c40aa815f0d86086c291415595720c8c0cc811e80cf037458d4025828a17b460983f1002e01540fc824d106e211408885cd047e13641bf8829180e019c05782ff16ea2224150838508be106420a8a39004a05542858398847f07e4421884114361c3c52c422f91e21c3c474421b900609e40578c0683f3037458d414592b205140fc88e313be28544ed89231309045e4208116841b075c2344071957225c450d8923034601c20fcc017166e05164ac80dd11c628545b3898503322c6c08fc24d106e27c460341179086286c12c40b594fe18b432c81690fe2210c4548a1b1015024e0f285f5166501c60ce8322802f2d9c00b8b290701005e06e870f20963f647a4902b11e2304c7cd81f91f5e119c0a28f5d00e23afc458865903aa3a5442287f720f238bc1878711103a207c54887cb13f6125435c80b516ce25d406e870f00e207543fb8c0905ca17b4609889f0ba623c438780dd0cb2093442289f518260ce40ea87f7181207044588c07010a02bc17f8b75086209e421c8705007a15cc08b80b1002e047c0498622816b406c27888f50daa1edc82190330fea246c7e88fbb152a1a847b88f7313263d444da889513c63a7473e8e8681270b6c171863080e307e45ac8c0903760bbc0a28b6701ba0154721830f0c2e01c43878c130bda092c5ac8c0903760bbc44f897501ba080c02a85d30672024c1058169180e02143c1843101ce1c1421f82a513e901c680d8ab702d22a842248b5316ce2adc46c89750e6a13c43878c130bda092c5ac8e2f103a161c2eb86a518120b941168f5d08ce3ebc7cd889f0406412c7ec8f49205623c46038dbb152e28ac11886ab0076136407380c900c210fc534907900e217bc3bb83130d7a2c9c4a98599041901c60f287cb13f6125435c88f50daa01c44f280b48077301c0578c0903760bbc3c186d3054600ea105c97516ce24342748a10828b07e438780dd00aa082c0ea87f71812051417f8c06828b25d4609870f0289084637e843908420f041ea420d95420542105c02902e907e65b381f883cb28ac0f241458bda0fc44788c0702ea02bc26a8b43048200a443686fd116219640ea824d03822dd403d842114722d9c01e83bb0289080e42087fd1635037606e8005108a20dc46788431082093418280550406082c1fb84f90231082e02a838114da286c17c8c0714ba058c05781090bbd080e002883701ba2114126830500aa080c1fb84f90231080e00288451826227c06e824d106e17b408885d10b9a140c7a488d11d7e41e442188411b76390c3ae8e4b108e0c1402a8fd91436080c116820b000a21044218a1b106e09342f6895914fe22b450a8c070c0206645b38984841704e47ae811482730da40df86170aae17b42b8808909ca04e42624115a036304c233875d0eda207c54887cb1f3612547d786b911ea3a5473e8e871d3a390c0878a9711da38ba087cfaf09e239f480d8f9b10e61e1c7a8810f10363eec341869d0229080e5ac8c08830f304c2e981868273184426940dd800a2334421884101ba04e20fdc29b149e065c13e822081c729843ee4079894a0ce40db8079127e038c4b241f991c61eb44ed8b2683cb3a5474e80ff0d95073e5d18388836f0ce42e98936835f12941b38ae6835b3d44087418b9e923d9440d8a6103f21e1a0c3cc13067201e43448b93126e038a0c2ca2b0bf9054e51584ca807305bc01c4151852a1ac20a6c17102da19020a3cc0902822afa0a2c2e50a59050601f85c482732d9c533412d980e02bc30b85a50da5046660384cd071618943c14115923612443fa8236806b274401a408582c60212087c7d70d41040e112846c81ff39f43c340e789b213344564005800a2d646044099911e222c4c24077911e222c2f4898480bf20a43088605180e0fc4444846308be08bc2108221076a06540aa86d280832d9c45e400592ea00143878694800b23c400286c900aa0c14020807704f6058c3878a6d02060d7c347838d06ba1b244788576808325d460380ff0e1e00145368103060a0154064804100be0dcc1b680e709360a6c0a082af0212058c087835f05f21a3c532838d13360d744078b4480bf301c07f870f000a29b4081830500aa04cc53c89cf06360d4c165810f095e042412e4041800a29b4603870f019223c402a804100be28cc24e816901321ff417c895f09c6299428c893d132a18ea02fcc070e1e29b408186c911e21bdc39483530dc609ec0b4805e808300145368c070e1e03fc064804111e21b241828055026629e44aa89cf06360b2c4b5806a821f058c40c805e821329b438788f1029a12ba081c16f02da0d0a07fc975180e001453686c90e1e23c408183710c361e3c37b827b01f61b8c07f4103800a29b4603870f019201544aa8103045208943694103800a1c3c44d81bf060a0154210810306de0dd429885350e05040e387800500aa0c140df8a6d12aa301c064855711e21b2403540ff82c6017a06fc03f141609ea035cc070c2e1b4c0a38828800b304c1f88c13000a129403540b5952a183a052c87b10ee1302042c16d00bd01ae38780050976304c03584b1096e) (ReplayFast.packedGroup 6 0x3741018e4302d2005c81588f100aa129401c89190c36127424684990c0e184c30f904b0f463afc32c84f11542210c4f984490002254c11a800b0c362a842248b53046a254c4ba87350c26181c24c84a50fee30240e08b6705ca1c3c44f8a7f11520a4c0508a650e662c345348965151e0e6c5dd8a0b1842001c02c83b70f9a136c2e6804480b31d841ef83e308e2173449b86650f221fa2005c5ed08ce01c47ae800b046a12942e983390de62b840b58a4b0cf5002e80d806514a2292c33889ad0a3e25bc03383330016164c03f84190536247437d80a70dcd002e7a48e2f103a0c344038a9113f63ebc00586a50d561f2c7cd84950d7217b4604822d1d2a41e439882c916ea36e454b8a2b00b23a747dd89e31fa23d441d586d50f6e410c81987f507921a0c73e818a80cf17b42528965151e0f741ef83e302d6173403f830103f501964a9867b15962c240cc89f1180d00e647880650d7a1c3c03087f71812005c06e88430cb2038401c824b0e2e2d9c44f820302d22a8403385ed004d01ae60986c914da1e6417c8a6509b2301c01182ff00d501c62f683d500f609fc17584db078615ac54e406792b222a435b87510e3614ba032c06102d20374101801700460a7400084a50352301a030c70f002e0374478805500c2058c60382ff00ce301c478870f00ca075407680230925019e60986c9024e096a032c61f0c590186387801701ba23c402a88e903aa27cc1778001023100ee42280dd11e2120c38788e902d2005c30f803b17862aa43dd84a118262954528843f00c201043968c068077037400b88f1108a120c20185ed051a009a00bc0170076301c4c784d901ba0154414810902c61c3c10188988077005c3878a6d1479009621f8ba314f9005e60980170e1e0374478805507e217b401289191922011c30e862d0236284c2e0865902d207642898841108627cc3898a1b007602d40338065000605bc0b9817103ba301c42b80af05fe2dd413c805f08720cac06488c716da1cda033c61d01ba1c3c478862d02d219644f98843008e24645098713108217b41f88c910b82144c0ec811b00aa1f1c05a806503ba20e450282a70d86148c10d403b91e2009438780dd002e187432c88431082286c3168169008e304c48c8a1313e617b41f88c910b8217340ec8ebf20f2046c3028f4900aa3024717830f00ce276c03884d9007501c67ec901b1f363d2473e86a31c860d8435283ad100e2a443e584951826119c7d786b911ea3a547438e9d0aae08b42f683f10e1e297425d808705fe317c6dc8a97021e3d742b883690296136c03886f8810f3f647a48c13045a0fc409c8f5d1b760452033c8431082286c4058a7f00cd01c651a871e80cb286c40584d90077301c17f805e804b17b460983f1002e3f647a48145004a390c01d824d106e2114420884311b2284c83c8a1b1d7e019400181711cae301c6dd80af16ea1d7421c8e4b1126211c7ae811480cb005c7cd8c1308ce05147d78025007621141268a1320f2019460488d91d7e390c73e8361106e0c3c4038a911fb2406c7a4800b0d4a0eb43e584950d7223d459b902b09e21b5474a8e871d3a08b471785ed07e20444289816913e6254c39c81550e76278c7a887d70ee61a043c38a971b75019e604822d061e236475f88431082286c42290791826093450988371fb2045c4cf8dbb1eba0452032c7f7004900ee38780dd11e200ec1258658807700ec60382ff015e005c0b8816d067e000c0ad815911e203743878c13004a07640b481450bda0fc402a806518260fc44788017004a17b42e1803b180e0bfc0578173000605143e387f1067a18d435e8a1b00ce2cdc46340659812185c21c86d31126193c2dd84c700ca301c05785ed18260fc42dd816d02de1c3c47880550906018441d81cb00721d0418586bd09761d0c44b89290af5019608885cd0ba2071426e84c300ca136c0cc86bd076a261407a8287110609e2033c46108720a2c5b0403b91e20374387803b0496196201dc071023e23c406e870f002e304c01281d9028205a40a285ed07e20154033803b02d223c421f8b830346069413387e0807704442de8c090aae0fc438788f10cb21c5c30b808709b200ea043cab91812155c2f683f111e201840e58509015a13f41858087083a0fa4189864f0a1e054437485d90435019e2f683f10fe210fc2de8ab900cd01c647880dd0e1e01c4125865880e3067408f8017182600940a285ed07e2170c3fb80710aae076460983f10e1e037447880550906186430b897503f101c62de855703b21c3c06e88f100aa196438b861703f226344c7807100c20ab40e5850883f322b426c803a833b00943fb8c08828323ec32c411f804a2cdc00b40678f8e23c408885c307d2067435e871b0e4e07745754025828a17b460983f1002e03744788055004a000c0b98c07015e0bfc117824d106e2114420884302222dd450d84390a2e231c0df81c50845009660983f1002e1c3c06e805500ce1ce427c84fb004a136460381d5015e07e2012cb671826005c0a2802500ce211412685ed07e204444218841143620dc39c80dd00aa08fc0df8557023e143c3e387c510ba1ba42ab8ab90bda0fc438788f103aa297417780610976072c28480ad07f613f40cc8195010e107421287ef0542231c1ee83990282216208fc017037e))) (q (ReplayFast.packedGroup 6 0x125415b4019813222c2002c03d0032304c2338f9b000a3d24278802501d6406c717881d1d7e3d7483c904b1f5e36ec042805b1b4a00dc815876d103e3d445488f6501de1f2c4fd81110d6a0c647dd86bb016d00f65b380eb180e01dc08d40359d2a3d747d780590f0e3d4440d8f650fba3eec34e401981d6302400c8007006a17b42018c0715fe2ecc3648aa116ce23c404c80d1165a0e3c4b98b4b159a22ca01acc0715fa13342f6840315fe02bc17f8bb30d922a845b388f112ea08d43878b7f018a0b944d189a913e6169401e803481df3d747b28e951e92206c530834501dd0216604803f16ce100c2f68c07010a0bfc057897515fe133457e840f00aa0b944d484630c26181c0a483e3004614b2089c71b08fa1f143b185288033302401f84ad080617b460380850d2e2bfc02a8019044a2ecc5508b67181225d40118ab7018a08d417289a9038227cc1ce867d0fd103ae7ec800520361c4475f8e2f103a36ec02d830d181208b47218a97145608c45488f490f9600942f6889f12ea01040308f9b092a3ebc60984670d7223d46038b67015e3d7483c904b01d63d440888f651f763f4448d87f50f72124418c8a610e1603de73e87871d2a046c14a80dd13c2119409c40eb9c5e36ec7218a97091500de7178e43152e122a018c061002f21043fe8352800b00146048031002e0ce42e98561041e301c57e80eb006e023c49f8438811f02bc17f85ed16ea023c0c182510de2145200bc975006200142018b67181215842f68c0715fe2bf400389a31352005c01a4037980e133405782ff080617b4537836d16ea01a431285dc806b301c26680af05fe304c36488f100461c3c5368b7f01be2a14528874b0b4a11bc32a864b06762ec45d5839f090a1cf43ce813c806300146038b6700ee046a00bcc090046100c2f680af01aa1334075851d028600d43804005980e38bc01288f10e1e17b44ba8041113e018460980371c86174c60481c101ee36941d48711061e119c7cd8fd916ce20741168ebf1eba41e48258faf002e02bc17f80250bda25d4020889f00c2304c38788f116ce30242b0820f106e046c0c08009111e222c43e800502721bf4018845d04da0884024843903062a8445b84c0802f044c40f81e500b20d1c08884951f761ae47e8891b079a36ec717805b181208b47218a9700b23a547d7902b0db6124418c8117075e055c00b4113815e17b423080070271005e499801681ef304c19c8c090ac200fc19b8112806f03dc105403191e22d9c6048561157213d4581895306360ab435e829b006e00c2089c4b903fd018638788f112ea29b403082dd180e0324126883706fe0bfc057806916ea0a8402485a50a6e2dfa05ec3530ffa018205bcfd10b51021e6e88dcf02ae1e6c2b6406186a629e43ff82f8806b00fc2b0832f0a79009660382ff004a05d447080290b7e302447888450cae070404b8053006a2d9c4ba85ed05ca084412083f0806b009460985ed006a301c02980af0a4a0cd4030402596722114604800912ea009201ec0af15fa007421c4025810e30245b385ed000e301c05780bd07e2049c09c86fd004a30245b382e5117a2acc5d188f1108a000c01e882d1056151435e80b712a60992012c43906ae02bc17f8ba3108a17b44788ab3004a2dd400e87010d7a047a043c975174626f40038b67022617b460380af024e08f42e9814111e221140438809061614fc31a40878672174c44f870f090e2d9c45e8c090ac223c45598845010e046425e8a6914e216d45cb86fd08ee0c2c0a381db0cc105064ba88f116ce14fc0b3411392ea23c46098b670a7e059a05ecc130e1e227c2438b67117a1fac4228ab3174a17b43b78525006a02f44788007180e009c57f86590bf6268c4d4820903ee13b40b38861036a29d423b40bd92ea001c0a08c09017a21145d185ed07e2301c08984cd170105064ba884518262e942f685250d9230244de896b113e25a441582250f79007600e819504ee0a2c330411398122d9c172803f180e1ef417f80af032a089409381130cfa02543f482810a5a29ba05ec9bd09720fc42f68119004a301c38782ff015e0e2c0418a5909b20dfc2298397017202f447c41398c9e2dba093c4131352136454f40d79812035c55f411f80022d9c34f41199566243406287fd087d00960688ab3018a009208bcf531eca18a208aceab02c23aa2088cf49035904265ae83be81ff304c7cd8467078903be73e80ee81af035c37c40f58d8219a417a888110fe2284587400d837a0032070c9831312299a060c1d7018102d60df85410a660ddc3c640ad96ce2a2a050c5e50b91021e21f8a5a810b137c603406180c2301a038c8690d5d00ee01d849680d7159c7d1406780aa0664261406583320ba2019c0830065018617f811880b33a540c2404592b22d9c58681ab06a900ee12688f2807323645a0401781fe1a02005caa108b1001e00b80dd00aa1c3c003800b182600e41948c07099a00ea01cc00b1826001c01c80168077301c41b870f11e2295c3d540398d9220dc38780dd11e22c6c45888c30636187c6048001180e02140758a9904b5002e06e80170e1e001c25288b107f2187c01186f7180d001e03081690e1e005c06e88f100aa080c3fb8b6712ea227c60482e5038201ac03087f7181207044ba8b6705ca0c3c01d870f113e) (q (ReplayFast.packedGroup 6 0x13ec603813f009a0a6c0148513081500a66048009002600146488c0705ee13e427d813f03a6013456188f106fa2bcc185829b055a0fac0198557106e18d43df89270051017618988a7114217e4082805d0d65017e6038c09039a032450585f30a3a1672014c013000a002427c84fb106e23c431a87bf0626229c45188a1052a0ab409f870f03a6001c55c854116ce2cac52082a7182603ec097809d0dc229c414e80d712a616642e28b2d00522a14092401396b2004a014c9a5199e26a2009c00518120024603883b000a00240e9805f1812004c18f855716ce301c05788450bda0bdc4ba870f000e092c34a81390b92041c01480af05ee03b4151889b010a304a014c62b01862394166845f076a079c014401380be25d400480130489017e00480050c39013602681ca807315bc17d4033980e0a5c05582ba803302ac14b40138e1e1a52004c00900321c3c2df4009800a002460380190066302400940339826011c13a8524802700140048c0703ae00641f885ed037e2d1c05782ff008e001c019808300622d9c4ba8013032e093c09c80390e5d00665ac801880bb104c5b184e6807b135c18140338aaa0b52011c571037e00cc0cb8222803300146048009180e00641c580231826075c018c08309721014091829a8047002400c8c070bda0e2c02e800503ae0fac0184019804600f400480050e1e304c1f88c0703ae2d9c10680190e06256c47b4023906e0174011403d8e1e017c60983f1180e001460481bf0a722d9c00c85ed05fe00f40bf405f906e008c02ec005180e1e3c004403d8ae6178a01dc345075d00a60938139082a10641f2843880132d64004401d806e25ba004c01d182617b444f803116ce1c3c00280071826002453688f10d9203ec5bf8029180e304c17f80af01922bf42f485a508de268c5288506803b002401d801d108a0d4c3878005000e2a8c5d1801f108a17b41f88c090aae06fc478801700522d9c31c8b350ffe0c6c21f8b990d7a09c40598139024e1bf40a3818f09e628bc0f48af0803b119c7d781651c86392c084830d181208b471783a9145608c42c386a51d7e2a441d88f490f9600f47cd84950d7200ec80d800900ba01640888fbb1fa20eac74a8e9d000a41e402f8fd916ce00a460380050c36001c25283710bda0fc42ab88f105fe02bc26681a9024e2e0427c832d064a147c39c831712ca007436187e880bf3a5472183a91eba043a02ec009000a1c3c478805d003e2e8c551885513d2107a02ec4671f5e05947218e4b02120c34604822d1c5e0ea451582310b0e1a9475f8a9107623d243e5803d1f36125435c803b203600247ae8005091604447dd8fd107563d447b290790236301c27883f100522d9c02e8b6700ed01767ec891b0fea08dc248831914c21c2c2f680af01ed00f60028c090aae06fc38788f116fe1b245d980df007a01f44228525157e129437e839b01ae10a405382730d9900f6002803b11e21b2460480df0aae00141bc85ed046a2ecc1f8870f11e22a84030861b06e212941cd833b084e20e424b83c7049a29b4478870f0d9203ec5d98b7f002e2a8418d8b35154a19bc2e782a6807700f419c85d307e20014604855700121c3c478802916ce00ec422801f06a6001c18d82ad13d22e6435e84bd016611942f6820f024e101407c854f03361fa201dc03d07e2001460481bf0e1e00ec0028c0900122d9c014803d0ba60fc438788f1106e06045c5811b122a1f9406e805d0672174c1f880050aae1c3c4788371094a01e40b586b30592291c1d187250825017602e830b0d861af42da831b14b6078c4d4874b0d61017602e8737014a0c4a02ec0fb019a0c4a01dc489082e151c29c894303ce061c3708a3d09b200ea01ecc0914da0ce400284ef0aae06fc3878029013e157c44d8a5d0046136441b803b8bda301c057845307e2222417f81bf0ba61544509848900be012402684390e0202e4047400996b200140148c090012302400281bf0ae21c3c47881811162301c59f830500a613542b98695042e1b4a004c00500961c3c4788695001100a64be897f005100e614d850902f205da014cb3f13e60d4a004c5ed180e05d402984d505fe00443958038800b00f40048005180e304c60483f109aa222437e85ed16860bfc0298b6712ea0ef41e182e5043206542724009800a2d1c4788175005223846038011015e0bfc26a805318122dfc05185a5007600145a388f102ea23845bf8029180e0bfc26a8053181220dc4588009111a04b4334884d0d2900ee44f8039980e02bc17f85ed0a3a1b4c37c819516ea01741268a4f106100de6e8879b1b9d00960dc8102804725d405e4005807a13c45508005181206ec1168e2f16ce009412582ef0bda412c6038dbb015e25d455b88dd11960b9472188d3000e227c09c8023000a301c44f8aa1056a2d4c5b3897505ca00e446588dd0082031455b85ed16521b2453680df046a2264532831b15fe009c5428a7b01e9008e60986fd024e221c6d28085054a00ec01b841500463f6201bcc1308ca119c7cd889f103a161c02d830d0d4a3d2454b8a2b04621aac057902b049617b483c8faf007627d420e8419082a406c73e83e51396132c164862701262cac01b85630219008e01186f6810b302437e80bf0822081421c809505010016002803d954216b201bc3470222) (ReplayFast.packedGroup 6 0x22e6098a6d0d922ecc28381ef124a040a015cc111826302c6048a6d13a2194c3648ba50c9607bc093861f0b660bbc12581bb12ea238c60388ad005601a626c8573015e16c42d18a1906fe01a4045412798220bbc1258ba5037629b436485890bc21f6c0e6890b14162dfc07d8a2f03420a9c424884b0f92049c2424137923600ba093c96b0ac219e2092c1e103e61da201dcda5011200ec1ec40b380222822044cf5d016500be80d84f10111003e017800f00b20bb476080051c81046648d80cb143a04563c2904101371b6404d812481c73d2408c406180d61b54340806d1d523aac08a83a511820924030405b81c60f6409880c700b501ae088813111ea1b5403683a500be04b450e891b018e3d240354125824e049416b413188ce00c2030c3d900be031c03040898daa022202dc8f51236016a097cab10db201b416b805f09e204b2030c8530259016e50e807f00c204b402d408d82ca0234605409ba08a026a030d04300c104b6821809a825340848174127a0961202036d04b00d90496825858080f3125403c4123964a1ae208fc6b50d71046e51582308233159c3ee40f181e2303206bc70f01ad02f630f80bc814f3154053409396ae024a012c025181502161d88084822f187c16e40a98152053c08a86ac821f22a453f8a1b14b104360f88bb312ea081c36489248217187c49389c5120e1f3c14e893d072a1df2084cc1314da271438780fb080d041e4bf8c1314da249c35f88c4820b304c5d989cf0579040e5368c0d0d9222cc5bf80fb0885040660888af01aa0d6a07fc0ed125a25d410340b98c3e02e2004c009181502a67ae83af0c6e02a2048c333012103e649a80f681eb302448180f4803b007434040f78cea1d3a007c00f18150136074804c81eb1fec48740f38fa22f2c58b8b6715421e9a078c6c30ff1037e6058e4301bd03be496870f087503ae7d784670ee9037e116834a81b33ebc07f40ab96ce2cb2019cdbb1d2a36941d48e7d0f0e00cc08640159b76301c00a80aa81af3044496875681ab1e5c2f040d383421f02067c0cf182103465518ba3107a2f0c09840cf827e0bdc15f40a18b9a0282066c4391459032e34586de818f119c3d940c3982204fc3b540c1898e2a02004c229001102fe30e80be8033301c17b80e5003102fe277854c817b03b437a40b9938a238a05bc9c514da297c6038911119102d67ae8a9113f6044454a89e3022a1f9a059c1171f45021e278904080ef36ec6038da50eea01dc7db8fa3022e021c0fe40ab82ae07f2041d021010502a67a48326814f03c40798a28814b2774471409f96aa2dc2044ca1d2096022204ec8a51065023604683be8137412c2c2409992ea097a047c08f0541024e535890512110036049800d1822301c06982f70c3a074c22340138312004a04bc9a31246261204ac9270d4d024e0068c070eb630244ba8b5081230d8c047c47308ea307a046c7c31169016e02f82d6801f016c3e1800e811301b482183a50b0a017a03ed01f00f902167a487ca81070ecc81a407f8fea1b5a03ec7f5206901e67dd86c680ef3eec7e940718b0e1a92036d0790db9018683c84b280bf41e4288405d81ca01c202bc8930271012655c8322808f182414e403f874e302a016c1b7182500a641e81ce802f005c608402386ca0fba00dc1c30895003600287990036003406a8c06801b00fc00d8c130052008c016800c807f00140038392801f003c546400d980e0bfc06a8053099e04ec254803f06ce0e8400683fd0382025a018c4950d7500a6604802316aa1fdc08040238036186c603801b000a008c003895916ce29fc4ba89a2804704dc14c84fb0811006e00d87ff000a1ff445488e2803725d400d400d807e12e41d08aa1001a014c17f86f9074e008c4ec8b671691006e00d8b6714cd008e0418820803700a40238c0700921844302801b182600144e282ff00a6155c01f81bf06d2022404b802311c200b43b3860280470d04002401b85fe014c0eb803f06d215c425c824307422dec018832d07a60f440cb80230e46253c0468479003501260028c07008e00a4060808318262714067831f015200b402980b512ea11ea023cb59181100a600280070725004e0c9864080130124110400580c2004c0028029108a002460984ef15722e944e8885f177e1c3c47882010d9229b45bf894101f6141c0d08215054e1f140d9835880132d640044033806e08ca004c029006600244788013000a16e427c84fb0b6e169c2cd8c090e1e21140e98c07004e04fc05789ef04f214942ab804d05362bcc156830b0252258c28786e9051610e41bf844f100100ce0148013000a2e8c53e89e911e200240e98047000e16e427c84fb0b6e169c604870f108a2ae460382f7027e0d442ab8033009a0a6c5798b8901560c2c02b812912c6286c287805f14d229c4522877700ba26ec2094029801200a400980050496324427c84fb01b21bb45ac8c0880c30024009800509f213ec06c824b19221bb45ac8c0880532d640148009000a30242f6824b03a6004c64884ef09f213ec603813f157a02bc06182cd04f2013414d83eb10f2102c036810b00c2176c04d809080c3301c0578279021601b40028557001227bc01c82ef03a601fc20e84c708aa253c60f83b500c215cc15040618196031a014cb5900120014604801309f2)))) (q (q (ReplayFast.packedGroup 6 0x3d740088dbb08ce3ebc00085f515ee007447a807f123603ac08880191f361a040118e7d1485008e5b38b2b154237446e780370ac61e743cf8795022500767ae811f1e921e2200ccf5d0baa038a008cc071822302400881c7000220f42d98ab300560fc45d18c0b12ea0bdc02981bb003200cc36188a5006a165c2d785a300460a6c012801d04522d9c4b0849e806b30246088c0b03760bdc1f880f10cbe242c2878081058208142d5859f04520072019cc090002302c60881bb180e0bdc008802b09aa30245e18ab316ce11f4001807a803b1354066806e80233d244ba89bd00222b8c0158c07181224345188ab3181600847ec8e2f1c860ea41168001178620f42d983bf1b7617d4760801d1cfa2e144f180330d860272019ce2f077e059418683a902362a447cd811101d6119c7d78071010a26cc48d83cd1eba1e245b3824907b23edc40b80331eba369434381fd006e11f2019c0d9010640ac043401180563b046048c0b045a369471783bf02ca0c3472183a902362a4400085b31f3636ec2fa8c07107a00cc0ae815f0ac610ac08880eb1eba3d243c488a5121a28c40108fd908ce3ebc03880851366406c47a8ba309e225d44de896b1cfa00440fe83d90d0e40ac08c403398123d244868a311812302c0108fd908ce3ebc7cd81651c5e0efc1868071045a390c1d4811b1d822a4404289b3203623d47ae801d170a278c12481110f1203ac1ec891b1f6e205c03e902b0115009e0a989e28043304417b861f01da124c14189b104a61f8a00ec22d1cfa054a00ace7d02a500463f38249044a1b0c24f400f9542013c04a40019542304400780010c3e092c6058c0716ce256447185ed142a1d32000c00115422d5415a40019822092c0158015003a003c6048c0b002a083c0158c110376004460381c700860f9c000807712fe25b4146401d8ba6125a00ac4f120363b046d281651c5e0efc3b68f49103e2a443e58c1118160bbc0078c091cfa092c15f822d00223a5401580212056301c6dd80bd01fe3f647cd8e4301be00cc03581fd002a0072010c9751542003c0ef89bd051a2124425837b159606c2008c027001e0e4c02a8f5d1e92304460582ef1d2a00ac7608165181238bc11681bb077e207c3b68a910f96004430f80b91fb202947cd8e430c2e0ea402c8789035a04c48158c071b7600ec063891b0d3604bc0658e7d012500466058c11181206ec4ba800f049600ac06b84a7006a0ce42b0820f0022029c01040359c5e0efc74a8c1118160bbc604800f1cfa1d547ae8f491d82059440f8a910eda1f2c0dd839300aa25d4015901b09e2004430b80df0d321e2401a8c090fbe301a01acfd90a4e3e6c05a813111ea40ac03040218a4e008437089548043174c01a802107ce1d7c32d403580c61bfc4b34011801e302c60881bb094e13dc1c9805512ea0bbc01589dd014a0a340ef89bd0c9a126c4b6896b00021ccc1cd8afb03d600fa007c011001d009e4ba8b50802325d45a8400f9816003c6088c0702ea00441c5813e801f3b040b28e2f077e207c5488f491eba27ec0138fd91816003c48d80351c860ea201acc09045a3b0473e8034801f17b4608824b1d8236940b28e2f077e207c5488f491eba27ec0138fd90eda1f2c6058c09045a00ac2338faf00d2301c4f889ef033236ec03c869b023e048c3c48345001d01e681580af182230242f683f104962d9c0dd807f00f2158450882b5159e143458486e90872193a03fd01b09e201fc50e806d025a017c16b40698bda00ac608824b1d82059471783bf103e2a447ae89fb1fb21db43e58c0b181208b42338faf1d2a390c1d480590f12047c34d8c0713de40ac6dd80691f3600ec7db88171562021c73e8092810f119c40b80d90252021c04d40939d2a3694054408ba03613c408a40699822092c4ba81bb05de2744536889b14c60404073892d095601a2013cc1100560fb42f6802680eb129403a407995722acc1258a1080eb1b8403a40779822071c2b083390fbe0bc416c824b01ae26c4377807312aa0dac2f285eb0f9a19b2035c13500d500be07480e50de222fc28981ef1166034c325402b8056304403b802f182629b44ba80f71672209c099889909a21fcc04c40778e121c345b384d10dc900be609809312061b245508bb316aa1f1c0828aef005e1c243868b670c4100be5aa8aa1182629b447380fb0d8a002c5b281a1169225143f98106805730246058c130d922a840828c07005603bc49a890b05fa069c04c402b9822301c550802b18e2304c53686c916ce25d405c82b50d2a045c0648b5314f62a1447f802f006317b4057845112b62cb2017c7150bda02bc0cc8212805700bc6058c11180e302401581bb04961624107804301d213d41f9402f805e3044125402f8056304c5d981051812302c60881bb180e1b2403b89252036390c71783a9011a0594186822d023601c47608a91076239f40a98873068e049c7ec8a6d1f321da448580fb011622cc7a489c50f8a06b47d784eb00621dd447a891b205600ba03bcc131c8638bc1d4808d181630241168ec1005630440dd8c071cfa054c43981271f32092c059901b075202340b2830d023601c454883b1068e3f647ae811112ea149c7d7807900ee40ac09b40b398220e2c38a80b303322d9c38380b6826f23d409b41279822302460380ed1191) (q (ReplayFast.packedGroup 6 0x2ec00c800b0046000c00a400f804206340078504802b30343e3890316aa2a840108975002a05ea011cc0b181a001460882f70002074c30e80090ee203a4284876907e20e2c2f680af0072028458382790ba202c4013854b0182142a010caa1181a1f1c33581f515de1b0c38c4003981a302c0028c11049630346058005180e00840008c110c3a02ec00c800b0aae0b6417b89b103a60b9c013866b0d860c2c148876903da04941f887c716aa2a843398aef06762c6438d80030046101429d87210322237c21c85cd0f620e1c25882d10b4200f460f4023981a302c0028c0700420004608861d01760064005855705b20bdc4d881d305ce009c335831f07e2152401185690ade168417984b10f61009e1f88001181630340028c1103a618741c585ed015e00e405080fd076a15a4060400b803230343e389030002302c0028c1103a618746098a6d0d9217fc5d9824d0a46035447380fb033e002a012cc110c3a074c25382ef0bda0e2c07480090da100662f68c0b000230340028c110c3a0064604831f180e008600084fb09f2304430e804d10dd006600080250a8200640008c0d18160014608861d004a0dbc1ba837d03a630245b383f11302008410e8c070ed2242c06880cf055e0bdc16c853b023a1a1405781e7032e1cbc02b4025981a302c0028c110496000460480190042008c27c84fb000230246068c0b000a304430e80cf180d008e6058c0d000a000460881d30c3a0b9c2ab8b6705b20fc44ba821d0a92172400f87810ad215bc2e689e9183e0bcc2588c070ee21da4263817f12162a043ea80d102421a1416789bf135100666068c0b000a00840008c1103a61874609801906ea0dbc1be80d5004615044094019981a302c0028c110496000460881d31812155c30e8c0d18262ecc3648a6d003213e427d80cf180d008e6068c1317661b2453681ef0c9625ec0814019982600642a44021981a302c0028c1100021874604802106de0094603402180023034605800518221874604802109f200946034021800230242ab8c0d18160014608861d03a6092c01083f109ee0b340398549014215a42b783b505e62c12010cc0d181600140008c110c3a074c253802106de008a010cc0d181600140008c110c3a302460986c903a629b45d9824b0aae008427c8c07004b3044125838b019d008e56c838b180d00866098549081a0ac200eca6d139e03e417c401b8002007c4b6401990260ac2000c0011819004e5b38b2c802329b44e28a5e80030064605801315420004387801111e22d9c4ba8a7f12b211245ac8099018a010403a896b181228c44a8836707aa052c6038053099e0bfc0038617135e0a841eb8965073a0cec02386bd0146171200cc0110002302c003839280270004008879918250046000800518150026608825501ca0ae2000cb670002004445c8009181203d44808b550c89003e6048013029a19dc32440098022000400780091542276c4be895710e22b5c055400996ce0044015800f0ba60ce46058c1103760b645508c0705ee000445c8bcb0042187c30a8019038e00246038c110002004445c800f004200640e38c7100562f2c4bf8927003a1f4c1ff80e515a608ec185889680132d2c56787d31616042c49a819912aa002400d821f0dc20f9c1128227045600b40478436804300ac0078339002200045508c071822302c17b88b9179626c400c81c70de20074010836b07ce0a6c1a480ab159e2d2a010c56102fa006c45b8978803b1bc44c0897f124e128c157895b07ce0cc200ccaa1179625d453f8959015a025c5678b48801f00440008aa1001e276c4be895710e202ac5658b6715422d2a007d01b003a2d9c000801115420a7c76080010bea39f46d28e43011a302c11680111172003c71783a902a6278c0b2830d0efe2a447a4834d05560d1c0158c07003240ac60880bd1fb217dc01484f102163e6c02d80f3165604d42b181fd1b7500765b3901b181608b473e8019180e3044015801105ee25d481580bd1fb2014c7608da502ca390c046830d0efe2a4415581bb05b200040148aa109e222e45e585f512b203cc0868a37015a0a7c59584a31f36066458c89350ac6087c1748227045615d41e180910df20acc38d82c3072238bc1d48f4902a61f2c4f1806b03fa36ea00ccc0b182206ec5508011000222e45e58c0707262d9c4ba8a7f12b224e433880ad053e2cac23e87590d8603840b4804711522b4456a890711660ee432f401195421bac00840158f8e2d545b389030cd62bbc36186bd0e360e44009814d0b950046608802b180e004426a83f11812302c17b81bb168601ec1e18b7c802338bc1df8c09000217d47608c0b1c8608b41d48e7d004e00ac60383f10002008c0158f5d1d823024605822d1b4a38bc1df8165061a390c1d4811b15222bdc6dd8e7d03fa00640758faf08ce01c4042801d180e30440dd80211fb2246c1e68011002a40ac2e9897516ce0fc400084f115421b5403682d700be04b455888171f6e02247cd86c9176608d44928aad022e13640188acf0569008e6e88dcf0f2a00dc5b38aa116561ac423e88bb12b617c421e40159c5e0efc60480010bea3b046058e43045a0ea4011801513c5008e8158da502ca38bc1df830d00e23024605822d1c860ea408d8ec1152202140158c07182206ec0108fd92036) (ReplayFast.packedGroup 4 0x66438a8c068013000400485430002002c00484fb09f2301c5ac80c2801700040048541181200040e48b67049600240018a7f12b20014606839312ea24e429980550ce2302c26d82ef000e0894160832103d606645bd804905661482004c00f16aa00240028c0d0f8e240c125800308b62a841c980f5029a01142bc82a70d8623ac606801b12c50026125800b0011003e1258c090012002e0018a7f00022d9c4ac898113460154002845b154214ec60582ef00ca0d52004c24b00020724001800508b63034550839312ea015449c8c0b05de001c1aa80450c2e0b04033855d03d62dea002c24b180e302c17b800103a618740018c130bc229fc0088c1300061e642704003981a302c0028c110496302c60680051822301c000861d000613bc05f8b6712ea00643d487710016003c47e801f181a000427788fd07e2174c48b8008801f00040e9861d01aa25d46068903182629b436480fb16fe013c44d801d005d002e0008c0d181600146038c110c3a1ea40e980d512ea0094011889b18250026027811d0256027a001cc0d0006302c00280da8007000c0058019181a1f1c48180011816001460881d30c3a301c17b80090ee203a428480bb004619ac361801516aa2a840074015981a000460580051822187460382f703a600243b880e90a12))) (q (q (ReplayFast.packedGroup 3 0x210c4938c07001625543708b6712b2003e53f8765021d00365ac8c0880170fe40d74009801a302a002c0010c3a0004004800511f500261258001001613ec27c800906d2001460685430a5614cc60582ef001e30243e38c07027e141416f863d063a282c11c852d03a201441e783e700b9003e60582ef001600042998543049613ec27c800906d200140258c07027e2af40e3850505760f9c0f5805d079e2dea005c009180e000c606800b117200041b48aa11816074c2b8831f05ee15242828c0901ea156448187c7009e2404454800f124e255c31d802115a2004a007cc090cee1d4a005c003000a092c22d8aa106aa) (ReplayFast.packedGroup 2 0xc000861d002e1c3c00787ff167e22a453f880a801f000430e8c0b0006186c00b85570e1e23c41b4862d06a60374421892712aa1b844ac8b67001d002e0008c0b001a0c7c27d84f90006001400b80110ffe2cfc4548c07001629fc4564011800600040068c0b0e1e0c7c27d84f906d2155c0038353002e)) (q (ReplayFast.packedGroup 1 0x40028c10800323c4387800b18262dfc00189c514da1b24000800d0aae0da45d987af1816042414282c907b6000c60382ff07c20c42005c00d0016) (ReplayFast.packedGroup 0 0xc0d001200146058c110002000c00383928003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008009000000040006000000000080040008020000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008009000000040006000000000080040008020000090000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008009000000040006000000000080040008020000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 77, 87, 102, 115, 157, 158, 174, 204, 207, 219, 229, 231, 235, 250] 0x40008a008009000000040006000000000080040008020000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)

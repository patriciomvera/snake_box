import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98a21cc5d510d50ff61ff83fd04c510ae1e783d50535107e85a90c486530ca4786441386523c2a203c3291e1110161948f0687ef0ca478242e385c638721f9c2e31c350fae1718e1887b30b8c70b43c985c63852184c3091c1d0f161848e0c877f0c2470543bb861238221dac3091c0d0c2e1858df0875b0c2c6f743a7861637b21d2c30b1bd50e561858de88727002c6f04385862e362a1bcc3171b110d8618b8d8686bf0c5c6c2435d860e35a2186c30d1ab10d6e1868d56861f0c3c6a54319861e352217ecd3b06320bf46964359863234a21abcc010cf50d36601834c830b2ffc0c2409597fe025202ccc0300b10d5652d8ccf14bd0d4e4ac8b028697277453f8a5886931c74474433f880a098a19ec78b0f1a308219ac2a90d82274c35a432b9e3e256c79043299e0200047814323842e302a190cabf15820a52016c39b005a0e8a18fcc0910463274410431d9ac2358c188c6cb18190c2e6f282ad1bcd0c267018e050333302c0cc43059be631746fa42f39c3e3884176c1d518150b8e70882b31c25053e6e88dcf18ae3692092cdb90249002e0058dcb1b720b7c0058313062e372c0a78d7b1b1636740058317060e372c0a78dcd1b6236cc6d28d991b120c746bc42df9b1e314c6c8414f9b7235c46238d7280170c7c0a783171b1a0c4c6bf83111ade0c346af82ed05c60bcc182830905be002c86190c119dd002e0058cfc85bf0b7c685430986123452182c3051a450bce1798d3285c70b8c6a142ed861635420a7c31706260c1c186830f1b42368c6c88d8b1af635f46b98d6b1ab2352c19082fd05da34ac6968d271a36053c68c43219a7634dc3af431f862e0c4c1838db51b6e369418d8d9d1b1635f418ecd691ac2310c6b1431b9b4a363c6278d9086330c6468b82a71a310c661768d1a862f36041578d8286270c1c1888d6c860f0c4c18b830705fa0bb469e8d3f1a6e34ac6968d271a36053468c4317861e3532189c30d1ab50c46188830f0616353a188c30d1ab90c3e6a280031a8d0c366a982a91aa90c2e17183071a810b8e17982e31a610bce18282f31a410c1618483051a250c26184830b218242fc676430b801633ea184c2df1a110c1e17182fd1a5d0b8e17982e31a3d0bce18282f31a210c161828307217e42f46754307801633e2182c2df1a0d0bf617182ed1a390b8e17982e31a1d0bce17982fd217a42ec67442fd801633da179c2df1a090bb61718d0d05da0bcc85c90b719c90bce0058cf285db0b7c68042e385c60bb485d90b919cd0bb60058cf485c7340c16fcc0319fd002e5ff8cf08013002464d800a85b3002464c800a85a3002464b800a859f002464a800a85930024645800a800f002463a800a800b00146188006856700146178006855f00146168006800700146158006800300046148002855b00046138002855300046128002854f00046118002853b30146008c1c8537300c5ff8c1a852b30046028c1884c72ffc6018c1684c3002c5fe800884b7002c5fd800884b3002c5fc800884af002c5fb8008848b002c5fa800884872fc4005424197de002a11fcbe9001508f65eb800a84772de4005421596ee002a109cb750015084654e800a841f2a5c005420d92d6001a0fac967000d07c64b1800683c7258400341dd92ba001a0edc935000506d64998002836724bc00141b19252002a0d7c927001506b6492800a83571fb400341a98fd6001a0d3c7e9000d06963f3800683471f9400341a18fc6001a0cfc7e1000d06763ee800683371eb400141938f52000a0c7c7a70005062637a800683031bcc003417b8de2001a0bac6ed000d05ce375800682e31ba4003416f8d66000a0b6c6af000505ae356800282d31aa400341678d4e001a0b2c6a5000d058e351800682c31a84003415d8d3e001a0adc69d000d056634d800682af1a6400341558d2e001a0a9c669000505463338002829f1994001414d8cc6000a0a5c0070cc200120a4c0070cbe00120a0c0070cba001209fc0070cb6001209ec0070cb2001209dc0070cae001209cc0030caa000209bc0030ca60002093c0030ca20002091c0030c9e0002090c0030c9a000208fc0030c96000208ec0090c92002a08dc0090c8e002a08bc6410011044631e8008821b18dc004410b8c6a0022083c601001104162ff800881f717ec00440ef8b060022071c4e30011032e1b0800481930d7c00240c786ba0012062c3590009030e1ab800481830d5400240bf8646000205ec321000102ee18e800081730c6c00040b78632000205ac317000102c61858008814706d4002409b8366001204bc1b10009024e0d78004812306b4002408f83560012045c1a9000902060d3800480ff0694002407d82ea000203dc173000101e60b8800080ef05ac000407382d20002038c165000101be065800480db0314002406b81860012034c0bf0009019e05e800480cb02e4002406381020002030c07f0001017e03e800080bb01ec000405780f2000202ac0770001011e0398004808301c4002402d80da0012015c06b000900a60328004804f00ac000402580520002011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f5a351c00106491a8600186aa8d3f0ab40bb44ed859213b234ec2b30fdd1a6e15480828b130a9c0174363800a0d8a0dbc2b3036d0b3e1678588843308646054205840a30220ffc1ff181101d6001807483f707ec604420184023022101c20318111a6615687b2862b001c18a46979036302234ac82318111a4e40e8c088d230b645f5468f80122fca346c8e7182119a64358c0c857f0afc60842c185823042234c4691821191615486b4874f238c608436191be3042187c0090c89035e1d380d71bb2373c6e8878285bf363c3908d9081af19a41b08db905be0d846dc866901ae0c3c6d58d9306be18ac18e835b0632190c1ac8d25186e349a16fcda51b520b7c18740d79b1e035c6c8467f85e20b1228fcfc30a3e3f120fec1fd18110e06536870f06a90dee1bd838104c5039e07580e704c519f647886c90e8519ee60581cf032e0c8a337cc0b032a089411046178012185c322466d946e28fc61046438c8634e21b0c3611b8518d631a90888cd718d4843466986c2371218ec31d1ac918ae3158d748ccf00f4023839c8ccb02bc17f82748cc73034452886e8cc3418c5b490648cbf3dc41eb8f728cbb3aa44548eaa8cb73f0c5158fc4818f0e6c063839c8cb3001414d46579dce0bd477246559d6e3ae47548eab1d3a31cc74a465391de2382328c3a3186a0e7a327c339085d19365aa85f88c971174324c3ed094a10da10fc21f1815191e5cf8b9b1841180e2b881bf0a9110f63f987fb05290e4e5f2867c85eb246460882f486f30954129826286bb1ff43ff829486370a9c3374317981a21cc65b886e862730345d1830b8f7e21aa184c07d017a098a183c9d3139e0a52182c46308be307a171ca5d19a62962168c2d1189210f4301400b860a191c1718309061a3804185837906ba002c1838313062e37846e78de31b1e0c6c1c98d911ba21c9c6b143939ad235f41c98d911ba235cc3a543939b1635e46c48d9f1b6204946e3435d86ba36641c9814f1b590de61c9814f06f236c46e4800b1bc5191e1798e2a860b38fc71e86471c5a0c147174647861a37f41e283f3075b0bcc714430d875a191c1b08dc9061a0de46d946479bbe0d846e18db91bba374462c8dce86c30c346d78dad06360c3e17e8d94861b0bf41ae8d9a85fb0d843238649061a0c3c32182fc8c930c746b346478c5635da321cd350d1634da320cef3000e3bd231fcf2d000a3cba31ecf3b13023cf231ccff715223fe231bc63720b22d7482d4637981241642b3905a8c6b42142c790828c67429416c90a6870b42b400490ae86f30d746cf83850c560c4c6bd435d86f218cc18e835c8c6718ac6bc42f39c3e0bcc60888011c4118c623d829512e22962316cc0d17461f1c435462b9ae202cc6b946259ed63dfc7c08f711ee63d946418f5c84370fbc1968436842f302c10b80810435186614e860f855e0a6a306c34706f60c922fdc00106da17ea305c9bb184118064d189ad0d0e17f414e89b3184117fe4d689a703c61a1c14e45fd936217ca2fdc32f064917e65a48cd1168517de4388c0c8beb1f1c43845f3936e0a722f0cb55168d177e10681f115d5177637f86750cdd176e4ec86bf0d6917660cc80b3112209d22ebcaed19922bba2eac869181916c61f283dd05350a0e13e8275014e0a6c1448283183d16be01e83e5073916ae053829a88033aa475588c318190cfe200833e818b114406284568b5330240e4855703fd168e5558aad0529167617687f91821163e5da8c0c8b0f1dc42bb85858efa0a722c1c0c30535154e2a58553183d16064b98979052915ee06c80dd04c5041e27d84f904c504160028107020a0d8a2bbc77102e61db22b9c42b073915b62e984ef0b91158e3cb87991841157e58b8b1316222c5414e87910f2630822aed03b163240f22a6cab91681151660882f70a7b06ec23444b387e212ca29bca7b150a3082297c9e90e462962148cea905223aaa296c831105a3082294c82f106a308223dc9e908f5149684585f12119148e608891310a22392290c8f711c1147e5198a2f0539087662f821c8a3b2adc55a82948a37396c73845198efe1e0426e4517950e2992288c7d30a21144e64f877685770aec608451197861124287cb0719962c2a286c7bd0f6505ee39487310ee105c60b8817b0ee5142683682cf20dd141e60882ef090514167e184671f89140e1f885c289fb3e547d544f3a0060b2480244e5a11e1392275cc870b8913a627785be89cf304438788e48943128484c44e58942425a271cb1316223082270c7030e8113765df8bb9184113665df891717e513465828ce31611130e3fb8b48897f1ca43988772896b1bf435a44b38ba61702257c7c3053912ae2198c7b0869129e6058571089d128e5188c208943424c1689094892b215c42a829489231db4655876e890f1fdc5a444839822092c15c42218442302a23fc703150e297223ec18903460a7215ec2bd18210ae615c8c1088f7279c14a42c385863042236c36b06ca098a0a3c375028d11ae15687bb0fe61eca234c2c318e20af222ec46508c20a6a227c21b181511360048b6d177e2fca225c9a7199626aa224cabb157a0a52222c97b16ce268a221ca2508851046207841104c5110e514829c828f0dbc1314145828a051c14d44418bda02b413a443f8bda16f221dc9c713960a52204c40b0812) (ReplayFast.packedGroup 6 0xcdc2308436906b302406387bd03fd07160e28262906302cc057876c81ab133406a849e905b243c48b84e28feb1fd43f882948d3f06e434f4829814e09e2412c2b308b91ece07387b282eb05d40c487728a1b1fc428648238d8a1dec3a148218f8a0a720facaef03ea2ba240fc7c50d6520765528aa70529206e47787f711d11fae55287ea846b03843d7422f845e08d422e4817848e05da405cb1510032c5c14e47f985ea0bbc35547ef84fa312413f421d9816087422747ed8fee2d545a647eb927a1aea3f4c2eb0602307a3f3c32d0d451f9601980df037a16223f1c183040501ce03b80730b791f86354824a8fbf17b42de87dd84a2093c13147db806e1ec23ebc90f11d61aaa3eac225045211723e6c1bb03820d8216bc2cb05ae1aaa3e5c32f04c605f427b824f0f93065c34f41fb83f631840fe47bd844a08a414d47b581da1ece266849e8f630ce42b0839a8f5f0bbc16581bb05891eb60ca828b04f11eae604803d04520802326c7f70c991ea60bc829a8f4f00d40eb85888f4b1c5432247a3955e2ac414a47a192a21ab23cfc97f14b11e760ed81b516051c1e7e885048c0340fc30046f5a03a40c2379d01d205910168098fef08091bc67e48fda8ddf3e7c7dc46ed9f3e3eca375cf771f191ba67a68f608c833d347b3463d8c8218f2373ceaf1d891a067578eca8caf18a474c46539d063a62321ce831d3d0f261e48e7085e70bcc726463f9c66393231bc2f31c8d0fde7198e4687770eec37a8fca87770eec3798fb487770eec3788fa087770d6c3778f8e86b70cac32b8f7886570cac31f8f6286570cac1ad83bb07ee3c5a195c32b1e9d0d6e31a835b0dda3b7231ac6330dd63b1a319c62b0dd23ac2315c6290dce3a6a314c6290c863a12314c3c90c6e39ca1e4c3b5079239721dac2f3076a3922179c39505e638d230cc1d3182206fc0ec8653181100be007800d054e013c236802e8aff0f944da89bf07ba186225ac9e50d7a0aa442586dd0969144609381210a21137e549868086a3137c1a840f789be03da04cc4df013115f62bf857c831715fc0c543e98c520fa216ec62905b9061e314818685fb0bf4383431d85fa36fc18e86331bad0e5617e83950c563702284c5090c691be637c86348dfb142437e479b8df21bf23ccd03920911e5e81b90488f2b40e48234793a06e411a3c6d01920511e2e80c90268ecb3f9c20947639f823f5a3afcfbf1fad1d4e7e08fd48ea33efc7ea474f9f2a3eb23a6cf971f551d2e7b68f828e7b3dbc7c1472f9eda3e12396cf6f1f091cae1f58f5886533b4419447299da60ca2393cea71d751c967538ebc8e4739e4747400b801639a2388c00b1ccd1c1e6df839485fb1c1c17e8d968e0f364c6d54385a13a0e121f9d09b07090f1684e90a0875b426c85040d781ae39421acc0d71c9d002e06b800b1ca50c361ac8e3681af1c1c1d683f3078a035c1868dfe8e0f0d6471d46ff86b238e21c2d09f0709128684884a08c6b420431a46fda0fe18d2335d07d0cd51bee83d866a8a13415c28446f9a0aa1422305d0530c151bde828860a8c03413c3004639a09a1802209cff50825101e7f9840689e73fc427986391ff913ce27990088deb3ec4379cf9d0de33e2c377cf750caf3d7c31fc32b1e950fae78e83ea87b33c6c1ec43bf9e320efa31ecf1507750cae1fb863d0c7e3c4c1958f228c7f18fc798463d8c7a3cfa194cee306510e9677083a486bf3b7c1af46419db60d6a1fbc6ed07ee190476c86571dd119063208ef68ddb3b0c375cead0dd33a5c373ce810c8739bc31bce59079339141dac2f31c610e566ea831c85e718cc17983c9076a37dc6e9839485e70bcc71146339b7a18ae6c98da68633349c18c441f9a4a0c621c2c41f070a18cc8554385870a42ca20fc41f0c5618cc854462b870a42c2284c50920d618dc83045098a1241d2305c60b20d218dc82f460b8a1241ca300c60120ce18dc82e46018a1241c2209c4130c724002209c4f32019101e20386391ffd101e279900a880b101431c8ffa880b13cc80343eb87d610141958f2a880b18fc79c43eb8c7a3d1a1ecc3d907d60cac79443eb8c7e3cda1ecc63d1e890efe1df83d906563c9a1ecc63f1e690efe31e8f4287770eec1df832b1e490efe31f8f32877718f47a0432986520eec32b8ef08777190477f43a588260e9432b8eee874b190477e435f880e0d7c32b8eec86bf190477d435b880a0d6c32b8eea86b7190477c435986b20fac06b8dfb077d0d661798e26863b0c741ec83bb074a37e218ec2f31c490c661af862b063a0d6c18c83590c8517763e58c0c8b07228445288a7114618044a6829d0d0e269c2fe860a864b00041d1802d0b060c920e7c43d0b020a5434485dc82ef0ab40e7819702ed1aee000897112a624da35ac2a90d761ad2306c0010c19020e15480cf0152020a2edc2a90bb51b9615486fd0bb51b8e15385dc8a1b0ab42864563855202b4041455f96222c4c2b1855e85930b2451b8a9e8db30aa425a44d9801213621bbc37106ee0d2a206c40d087d1b4622d8c4508a91b363a08ca30e8d1b2e6068873194a21c2363c5c718e21702066c2af01991ade4378c0c8d6721b460646b190e63032357c00712591ab600089368c7700144b742d985b218ea355c8e518211aa64708c108d4f0abc37d444d950a1132352c199180a))) (q (q (ReplayFast.packedGroup 6 0x53c6dc89ed01a636941ca435396ce0d4a36fc7090d7a20ec36f41c38386071c1314ac38f8e2d545744ac1997e175255fc0cb05352af674e8eb29157283c4554a6394c632b452c4ab197462bc2190c32112fa1ab2557c9db13be0a5236fc9df0dbe1912556cba313c915b61f885ed0ad922c64058b0a915f22bc458829c953f27445368a5a953b3aa45008eaa9537302416581fe95330e7c63b839c8c9f12ec536864e815702ac34d40cf819e03441314667818e199c14d4a978976297a54acfe32066101c549ca0f20452a060578a6a94f715c41914a7798ee10ca53ac90f10e10cde19b8a5694df17745734a6b88ae31f422a4a6792e2262a52bc437188210c2290cc110fea1482520ca410535294e47886c90e7d293e6048557148d29365758cb515e129264288bc3172d291e01f81fc8ae70da42b94a43974a19a2520c003053928fe4ab86ac8c632e8c5cb434b869629fc4bb8630947b23d40c04a3b95462f045cb4a398d560bd4110417f981a05fc5d18668946f177410048f591de23d40ff488d9eba3df47a486e88e2f1c5c4464a35849610fa519c4d5015e11422c2c77b0b0928c619c854f073528be0fe809103fd28ae3b88ca70ee928a619983a2944f30243e38b550d2528964ba898a89d3174c2744a1d8e0a1d0a4c7c39919020e82216c42d190a10ba4c5ca870e3a296244ec2b305390c3620f8e43181630247178923061a392c72f46618cc2227237cc6610df11d964c58764880b263c4c584048c03198430046398cc218e2279c98b09e51bfe20f86fe8c7b237c31e43bf91be0efa319c41f063218cc76543d991be0f62395c8df0e550d6620f83589437107c18642f38632107c17940d7883e035a195c41f11be0c641954657883e0c6432b462b883e0c64315435b8632107c46f835b1f1918de18c841f0c6d18d620f83190c69286618c841f0c663b121e4c41f06320f221dac41f06320ed21cac41f06320e520a7c41f0632053a314c41f063218a474f472380161c8a3cdc6610f35142633085088dfb198437e460b8cc2182a37bc6610ded1e364c7878c8f17263c3c544079316101a209c98b1fd2104a50bc98f2029283e4c79016941b07f40158202839b07340e8826294130ce425283ed085d281e60882c118aa0b0a4ddc84518220bbc4dd8c550581281632a8e7d1d0d280e5a78b531841280646088bd053927fe6068837114a0c5a4fec29d1016253458449f798120b2c0e481fc93eb275c4ec829493e70864633822093e33dc42bf8f7280770f5401d83a093df0db41b9826293db37443c18dce92573e6c282892a93d7202c551850e93cb2a8c4058aee93c730440e989e185de0b024e6c55d2085270e18c841f1c860f224e0c3d107a6307a4ddc845049a0bbc161482f9caa248c4178c089367128437d84e5130d26c61ae8b409357143c4ac84e316da2c0a4cec4c907da11424bdc8ef18191c4649e8ae88017107c388899d1c82265c4bd800a933b0d640054997924638b24c7d00f1572404220fcdf30bba37d218cc98f063219e420f498f9812107c021831893173fb425d8fea930f428c1c2497b861a035a4b7c7170db6191248acc1101a60bdc48a496d970e2e0c581416f82de05b43b647e3844a1f8a4b5c4c1093d226e60880d3113525a6255883f0535259e5e18ab3172d24d649a8b0a92cb303435c866292c70a5428e87d308d5013e027895e92c32aa45cb495f806616224aec77302ae1db24aac3110d9210d24a3cca10e8124fe3bf87811841207e49f8ca1103d251614e86870b0d250e3bd86d50ee5011601880450b111b6636d86d8903f3034451881e927f303445187c50bed0af6608890b12060af40dd8c089273303448187bb0301068e33481a30d6d24de01b8588810b0284042493583c62c0a499c09f0109236e60882ef11b524c61f28398925f395411c8e56915f3aa44578eaa925b390c1fb492b9f460c767db8fcc85fb30343598cb30d6d053e17e814f063908ee11d8c20925302343de49278006117247ec2cb11fa3032492cf511ec912ae04684650955248e72a822d1cad11c67e184711f892486604829b0f7a00e442d491fa03e40ba48ec3ad07e5246673f8e8691633aa44588eaa848f091c1248262922b304416581bb057924360cf81ab09a1241e75488bd1d552416548844b0d0d238e45088e291fb1f1c60448fb852a23ce4a98b0891cf1a6414a48e5834a17da471c8a7184123867dd8fd0810b021434d48df9e1e0cec78848dd98220bdc46dc1d30571232602887e491870db41bc41618d26058434a48b396a22d5c61048ad887a2d0a455d023115340cc821489f92b22d9c4d6447788ee0a6a44ec79b0dee128437d83ad09ca0fca44dcc110596151244cc8a505391a9e45286a6912f3a1c74e489590661a5a449c6bd0c890afe60882b918c60afa448c77b0dae1dca446c6dd0c89221e3be847c910b19940cc8b02830319a40c085f690f31dec361874290e7155c60487c716ba2bba133c26704da0c8a06fc5bd0bd9036e06d80df04c521c65348a7109c517ce2f988bd118221c22f9c8b91182230c45e85f3184121c64dd829c90df2dbc2b889a290db2d845a78b4a90d324fc35d416595de202c0ae81650d2d218e2ab803f073509e613c8c5f04f508d6125823490c308942bf485b981207fc62d8204907f) (ReplayFast.packedGroup 6 0x28c3f74c5d86720e8a62dc6ed0809312658a8a4c88b31164624845a905317b44144c599d520a2c7554c5798220bc407682be98a70bc40e482cb01a618741624c5183060802625c9751895313e14a8aaf0d5931362f6866497f30b7c6dc89ed07690e561ca82de8e333a2474e8bf8849b093438c8c108a0717b42814c4b950e26ba5f9c0af17e5311e50b8f6889d3174c27784e918de171a622c263015a1142621cc8f0b853106420884305290e561ca89ec987b17745274a238dc2288a61dcb7b099222aa61bc97d0fd9231e48588c7115930d63fe869898632c246668b0a93f71d143a189fb0086242c0fe43a986721ec41d48398985f3dc42d88f72985b0d7c7598ec898573dc42788f729853026c14d4be982fa27ba5e9c07904e9237e597901e89e71144642845287731a2c1dc89a2883f198c5e943bb885e01b421b431997d213cc20f88df06320eec7f0435f97d20d7a31ecbe90c790e965f483a48e532fa4394432997d20ca2195cbe906550d6e5f4835a984f0fb4228845509960c1256cc70315b1309614d845d066610d2611c7c50b0930760538454914b229450088a30fdd229614e8a01114a1fba1a1c3430d45306e25d897508fd30665598c1796ce2d2a60ac45708aa2a444ad89ac9827020403f8202981f303436487ba8b13304417782b881d703ac0268588925310dc21983331251301e2e685d117c50b662e882d897ff304430e8bfe80c3017c0308274980b116c0348450915712941f6849e8e9b3d447b586250e5a3e4c3a68fa70ea23eec5ac8fd10f262e14455866093ef302401f89f698071c0447888e892333adc32a865d123114fe2e1853f0b8130065008c0c97ff30444f18c4d11b52ff672a88331cad2fee7b889bf1ee52fe675a8e7d0ca506a60b081a90d292c165818cdb16092fde485873e81170bc413d808b04e92fd643083f697e70bc413a4bf1982207542834bef802e0044204471b92fe1c6a5d8c84910960a524b3c83d12cd1c6e38d8bb097db2d9c2938b488acf159c5aa8c08976f2edc64e882297d702bc266845097d33b5c4858ed481af035c7218e4a95d33e247c383f495cf30345d1866891cf1e8c47343358e120cd23c7cae719b62ba23c4c7890f1e0a725f3c68905292f962a7832f0735211e0e5804e8e33211c60647158e2a1c6414a4be38456089c60f4be18d7e19125efcb4b197a2d025eec62103a60b125edc4a5067200b23ddcc0d174a240c42487ba97b338bc31f8c091cbe39844918e4107ed2f5e5e4868e97ab2f0c41e8ba312c12f4e0d1829c97a31c8423d8a58979f244c3808772979b0d744898bc58e0223a232dcfcd1f9e196c7d786ec894728b425147c38f861a525dfc04306351b8e09186e2963b27d458e4bb78d8a1dec3a24bb5a082182a11bc07716f508c6118823708b92ec64ee8a8314b11b8e21e86e2975b14147cd86411f023e4c7d38fbb1fa22e14549903320861bf4250891d09ca1bec3059041205e407c597892b1f223dec32f888c915b304415d8c5105811c9e5aa88ac8e4b1c9c3928ea91d563a8474a8c729757187408385bc974f2e8c5744b9f981a2e8c0c04a0f8022005c19f834709921142430cdb905be053a3c6c7c7181217743e2886104011e2e2718c2117522baa3b2c7650f19104e209878c877f104c3c5435f86be0efa1acc3591cc5035e06b8e648f1b283c3c64b9b941e40921f5c4f31f923f821ecc3d911be0fac7ad4b9987b23d5a50bc3d91ea913ce2798a16880f3f942034b7b81e22dea485c90b18192e5642387f711de1f825bbc13d16ed2c7e4a58b1e963b04dc58e47e38fc63022027c0d1009d207e40f8c0c857b23c415e4905899224125a8c701121e1dfc3b84869954a21a211ac61f046921ce2a7887281bf211442380de8faf1f5c608496390861b043d247a786ea1e9a44ec13912c51c5e0268b508c1b277c38b44f1936a16c44df889c866313c41f783310c1927ce4f98c0a9727210c36786b90f491fae4e787ea85db093417688d9057102561888094905f20bc72b463f8dfe18fa5c8ca6d0e06297a5c7c97f12fa0a525c6c67710152e2e08385be8f771eec3344b87920618b25c2cfe3080d07460e88b8180a216225bdc0f304c52de633c839a96ef202c3e28aea8ceb302433a8a2696eb1efc34c4b7385de065c13f4b07962a253c5834b718c3e170a5b7c61f14c52dae4b1829496d313d427b826295833034560866896c719c418d44cf899e127a5b0c0f10d35258e09381211072258a5aec0e501d2098a5acc7650f152d5e7a48f5096a303440de895e96432c6c5908c1e968f2a845b387ec930f406c37a90450dfa12844c384e50df6182c2ae904096773f34597ca171fbe13ca294ce550a52395a4fdc743193a1d12426c84f109a0a524fcc9f913f62ba20d4c1a90539273680d901f206a1e643cd84a1130e139437d89cd0ded2c9e4ba8a8714b12c961d38cc50d512c8e4ba8a6296433dc41f18f72963f207449d86ac963b168c49e86ac96373dcc1ef8f708de33dc46418f72880b1bc42024b0f983e15ac115844e960325f41ae4aff98220e9c35482f5198a09ea57dc053181517162df8c890b892b9660581d314f51db6543876c95b71ff455b8b4095b32a1c56bca6d14c92b4e4ac8444840b30241028c3904052b16557829512fa2962389c7131b22)) (q (ReplayFast.packedGroup 6 0x57439f4d6792b613ca6b2cc0b1c86248c3154d4f9c5e30246058e431246353a446ccdb0de22232106c3ed060a116a0f1c20d03c50b0e17482c29ac73b341d24d61906e23c43554af3807e2bca6afc35d0b462d22602cc051abb011c55f4d5b9cbe33526accb4519ba2d026abc56715522d22622c33f188935561e78a289a972e147e68a93165e2732360c6c11a95354e7bd8cda9aa300fc54d433d867a202a6a7c3f70a353536033806f14d5352e41d896e86c70f3c1b14d49832e19926a3c7bd040935163e88b170f8a0e2e451869c871330247b889f107120e2c11282009a871a042924d418a363a2269fc4f301760314228834d92b60d3269ec7bd044134ee6dc89ed0c5134e628d86529a6f0fb43bbc45d0b5519ae36a87768c7318e4272c66b09c934d67a98f649a673dec66d8fa2941f283c5bd4d3189ba2e5a697c80b161116ae22d8457068a16aa696cec906bd34ae1a384509a5302bc04546579b4a36e44f686569a4f2e143c98a932066349682186f713650286050869a8d470d1c3514d23890a0e6a61cc3a318720e82690cb531406138c5de8b0a8c6b18d431e48a9877e101c330c793152622a43304d1fa0762c6481e4d1d95521fb268dc7c715dd346616981fe8f4f1f4c5ba40d1809a03443d347158e2a0a54344831a990f1adc359890b190d1ede3db87cf1869322e1278c8a92cf2e944b34d17880612b4070849e9a2b0a544b1c6dd12c5344e37486ea9a2303843908b26998f26d45744c0f907220ec14a4af3895a0e6a4ecc94115e5275e2c08cc693ab3aa41478eaa86ab19dc3be86cc839f303436483551812275460781cf1961035620184ad01a9073e4ec89d713ea0a9c0e74d0f81fe0e6a3a6ccf50e9933363c984fd199934364a689b5134910fe201843e9a1722e46104d0997763082683caa10fd930de3e38ac093ab14e429989d51822092c206897515b127561aa8c0911ee1fdc5b38c0d0d922ecc3e386750cd231045558c368a4f093412586a886ab1c0c29389d513a229b41aa4ccd8ea22d624eac5330a72303468389d5081a28d46664d078a4e1c0c5368d0499ff32e467f4ccd982209344788ccc9a0b25d4681ca8714c11d3667f8cfc82bb05743a145278a4e274465845278806149a185c6c917660c2a293c5270a6614e43878a351821149e20185270e9924f6536873e8e9b304429985391469149e60688f10d92149c29d8a6d0e991e8649e87a099ef1e4c5498cf69a030a3c14d4cf9820233e2237c47105363f0c2378fc4951b2a343474cff827e05246734cfd9286251267dc13f128933e607f81fc8df73d747a986251eca215c4468fa70df533de819901f176b410c8178bb5136533d609e814119cd33ce48582c093cb04f40a087c513c933c64a086e699df24f44a986ac83c7078c5744ced92161752482c9bf12091dde0a481410b0a1ddc64f894299d72e3c5418a6499d3254c4d44b638d0a0d745b1829499cf202c586850f129a1f4414e46fb9f76336c7e88fa30df533965e5835299c71f442874cb192ea2b623ddccb10e85073e3dd81ce99bf242447f8c2085cf0b9c60842e598220b1c17282c09993332414a4c878bba080a574c9a9193e26b2173c2c705ce0b0248ec9b5053908ee4e28a7f14c10846108823a90ff220443f8b028df73edc5c28fcd15262cbc819901f208640bc37e90410942182c48e85cf8df613922e5c5cb0b9e307a4c3c9c515062e423a6c35b0e7e010c252839a8a4b2ba4292874c863314944c342df95d2321c16f8318975b14945748bac939b14944e649c3990e0b7c4e146618a4a1982375cae90dd518ce16f8c870c651d3e574874e89fb2ba427e42f385be0bca32bc2df190e195a315c2df190e18aa31bc2df0c6d18d616f8c870c69286616f8c8714310f2616f8c8707910ed616f83b4829f0b7c0a7451b990e146a314cc8705be18a2391cc870e45002e643800b1cf23a42250c5250941139629284e499b72ba47c84cd9990e39da66acc871ce9215e5748f9290ab215442b858106ba2d32632cc650745334659f88e8996723c433e8cb30d9933364e9870f139e0d7435445138a261dca664c51d0fa62c0a663ca8b198b1a244d14cc397962a8465fc959161916fe2e38c6f0b7d32f638085850e91319625d8c649133228c44c4cbb8e1e296a017c037005d32d636488f10e0216143a3867d1967010c658c4bb073503ae01b80ea834b32ac2ea81a5033a30c2656c70f11d132ae0cf81ab16110d6e25688628657321c57482df06561bac32a835a9367149437e89b294df17745758cdd14dd32a65aa87f71685291e2b38b55148e3022652c0650869328e5438c9d92ea297264dcc8705be18dc28d899707911a06340835e993331fc1cc4c9781261fba64ac4d3061d324e2b083988cab1bc47ae42319d461952117c22f04620c12472c1ab11c932360e08c0a88fb19a423e86b6991705f43e44c879cd609347364a059d2a3a845024c858ba60fe42df4c83880617b462147338ee21ccc18d4c43988616f2640c1990fdd237e8178fcd11bd31f601e83d5153131ee19c8b6900460e6a63cca93206531d64b88977052931ce2778c6898db052409f880a98d317b425946e7962a2bc20e2c1cb038919e6373863c806300c454c40438cf2010c6044c6798220bc45ae82be98cb010c39f4c63811e) (ReplayFast.packedGroup 6 0x386e2c087149c330e5437f8e4b1ab63a2431486331819346668c8c089c2f410c4d9c6f71365385642186449b1712945914c338c56362a50cce951431044e6198c08821f043c08981fc8d6b05cc35a492f88aa256c5b38b08915333643a988a88467395472b8c0b125e08ca047c0a3011e09da709c1950cc91ece1f687b29c23117452b4e0f88ae2a444d14e0d8452012c10e4e0b98222dec123858898a3302422e87d518a138264ac8a8b1345381e0cc8b088d4320cc3504df785ea37da702c8a50ba9380e27e87509c0313242018d149bff0c0c1874ab7832a0a6a423cf511efe2ada365c1bf0f7a088a34ac84704c5069e60687c10d2a069c36544af90162bbc67884ae9bfb06a45774d078b02341a6fdc5ef192932be3b8857706791dbe3ba8caf0edd2f1647b8bc49bf3074c3108548846708cc14d4d279ea218947b58cd90e5a3eec3a787631a4d2ade7b28ab69a2b036c256849e887710ec68a4df783320c8a6fac92d1be7265c6ad4df192ea2d1a2f4c5e9183d0cf65888b13067937be7438ded957a34b26f5c5570c0524b631f892d19a92ade6a98ab683af075c1314de98992127a67ac84511de1a32354ce7d1d0e33d4606468d8d5232bc34648af91e21c3c354472f9eba1d2c3978f711ee62fec7b489b5142e22bc6f3ceb3074937962b38aa11695378e5868cb9161137864658b409bbf2a8467f49d3939e274c1ae854c9bbb1c046294ddb939e274c6ecc35d1aed375e4898cfc9bab24fc3b94dd3898a2f8a5fbc04317ed248600d8019003a24826e8cf7f0e9d354633c865d18190bb607682f705d9334e6a88c0882a3334c0a883069b9f0ac40798baa9b9b304412a80e5057d03561b880d4956f406c66c8fbb0ebe2d6455b43c59f462c846a94385878a0e126e5c8f1195937262f684090b9121be345886e9b8f0de46cf423b94da1c0c11d47d195161f426c5c6811b160d7a6e2c8f1062d2fae4ad895917d5145e38e85169b871a1c2254dc19f9a101a6cfc0d31b3d36fe6088b7b0a0d36f65cc8f688107094404142d585aa0b62055c409015536ee5448bd6899f0f0c22c40e781ce133a330c3bf0cc136de405881d1615340e3818d029a9317b41278d4899eb190c319435b86e20d6a3dcc7b90d3132fe5e18cff122633d467e43f3978232fa1d6c3ad07e536d651b866899ff33fc6bd4db3903e33f2330c4070cc119fe5ae867e9b232d746c847899ba21e246e74db186ce133a185cc0d108223c418547a195561e826cfc2cb037636426cdc14f07ed363e7bf8cd8815302a434d49e1982206ec4f048a99f7a1bbc4544d61906e300a6a5cd5319b62fec3748a9d0cf12d8e1f8830508ad29265518a48963f2f2c4ac8b04963b3ef47e848df91be410255bcfa31a951c2e385811f16c524a625c892890af048c09c8b1c8643048c09b83208f6f2adc42087b68e53048c09b8b1e87b31ca41ec432986520f62395c7290e551286194872a878b12841e243ad89420eb23a7c8570e9d33be42b8fa899b3215c7d3435986b2336206bc0d719b10e9676783a499ab398466a4c3b86ce30ea643cd8f18210bf617e8c86982b29ac60a47e1849a1f82645cd611821314e6b08c10954b274465849c7954a33ba3d0c9c70f412fb61258c528dc7047c3714b7782822dda4ddc24d13750b6e48582da89ff2ae427f48c79b363042360c9d30d8113de27b8c8a8f4f2a9c3d341c7849a231a0c2c56717d901663458058812b17740c2405580ca015404a402f838e00ba31ecd9f0c7936be5b48da291533f447e688a89a87285c3298d429b5b2c5c3e78c309b57242c16586a881d70dcc0754ce58fa633926d4c24f04a227ba498c03d1261369e0de81b904c5286650c863c9b2f17b413d4d4b9fa23edc6a540eb837a03aa693cb591fa2349a632c9751681247613a806704f9110e48e84428e3331941cf463b9d661a02319cd970e31110e221880b0c760a721afc63306bd368e2e983fd0b7d348e53f889e93af25644eb494f8936348a3e8c6e11796250c3b9895d101630c458687d1129e1612384c7090e1a0a526d0c15305292c8e53f8b229a173aa475584011a151986815901b0aba198228dc51b0c85367e73e8a189283304430f894099d729b43818cea98af2eec50149418496315a31dc94f128218ea18ec31d080d30ce1018c33040136760598772861b0c3466a4bd997b2335266dcf7d19b5366e38089131ac12fa65f487aa9b3317743594d178c3e345a563cae3158e2d2a6cbcd8b1d6530166058e4312460caa48acc0508b521864308395122a36926cac4c1183d070e0e188ac805f03a40174d93921e1aaa6c8c2f70589363e3878d60926b226443d88771269363648586b69b17197474a4d8995422d226c3c089015536164a681e31619331e4a68cc69b073aa42f98eaa9b0300f46494d7f9d523aac680c28b1a0133e658a894d1619322e0dc8c8a80f7036c03d807319f1208641085d68613100c64187df04a20c226bec24b0c3e310a6bdc14b027e05244fe4d259d523aac54e828f051619623ccd0330f3215746924d799d523aac147828b085535de4ba8d589a33089c68c4d75973640ca68bc4c906ce345a6b9c0430e7d35c616382c49adf238c53e85829adb2da464248398496140a3d3c8390f4d35ae7b88f7317f624726b4c687145505460a8873e82bb)))) (q (q (ReplayFast.packedGroup 6 0x20e1ff80828d1b27a44294493964a30421bfc37f1191122e3468c108903272c4b1432193ce0c82238c4711f85111625287da85cb304412582e48723365410642978ffe30341ae8c410d7a10e2149c01d003208ca11fc021003e08ca04ccc11108a23c434640558936124c24c8c0b06e20dcc1b6823f0fbe2ae404c8981093208fc1b9849306da1f7c1b8805516ce274c658409996ce1baa039c2f5122609d202ac3730932124c1b6823f0fbe2ae41b88c0b093626045b386eb1696159c1b8836716ce0dcc24c849306da08fc3ef8ab918ca1ffc4c08ea319062d1c6048c8d16962b6c2f685c30ba2173480d90792096302c245848109362a1c38e829314962abc1c489ef00e601546048c8d12b6254c22c835d0faa05ac100820502262fda02ac0991816126c249848b1d4608fc2f684990b860d9c1b88b6713022b6c1b9836d0fbe2ae463287ff05262abc1c489ef032e2a1c6418b4b16a62d1c6048c8d0aba30342e885cd0b1e406c83c8f5d1e92412c240844515d21a2c343902b052e2c54566880b055e0154604823f0932124c75185ed0b860dcc1b687df1816126c1c88333084a1ef42b1820100ee27ba02ac0551cd6160c41b88f10bed1bae5f88c64871302b4698869a852f30345bb8faf1cfa1c8c7218c0b1812248c1ac8e8b0e4a38bc50d8e4b1ab624643958b670a0a3e6c5868b0914de066465c87ab07123a54332874b1b7213f40a787511a9e1aa432983a5142e3da47bf8cd91f7619846a98f651ea2349434042938e3a0d9c54383711d46126411f8c8306e6124c1b687df15722d9c4c08b4b18ca1ffc5a38c09191a30342f685c30ba217342c7901b20f2412c605848b09020a4c3ff8c0d0bda256c4a9895906ba310422880b311250a4e222868701321aec5bb835d18822e4c4fe88f111261fe42ec40998aba2b2c19d8b67157217b47ae8981088a2ba4345868703e240ac5868b09033232e402acc0d153a39f43918e431816302449183591d161c947a48e2f1436392c6ad89190e563a1c7cd8e950cca3a746dc8eb3029e0e946a78a170ca63da4340872d1ea213f43128f6500aa3e6c177830105d63afc59086791a961ba47d186eb115101563f782750cde088445280a70b6208a41138399184a0a4c01f805501320a5a11fc5ed06e20db41b98ea318161264249849b1302303460c8e7918122acc5b38b41191a162456d87ff108a23c456f871d108a23c43fc8b6715b62acc5a087ff08f6145c5348c19047e393c543819710da2f5431886470a32199413a890f1b392b7e13182a9015a1a6c224831115be2b9a756c9e911253a9e5448b6509b13a9608c81fc9d470dcc1b6824f04c6094274fcb6716813a6e38e87f89d33117422c4d31883a115a323c6471a613a5e6a9866083f707ec6044dcf8a9e00b2454cf9b11511b6636c864501660bbc2f882748cc3406c3304bd380fa2f4a614cc0d0f8e2ec44818ae68a3f0acc28f48a98a0a22a2330cfaf0e0e24ac33044af843e00a4614434396aa12ba193c327068536860788dce98af2a844ba8ca312b22d9c4388a69169a315c5864b79a0362de25dac19b1b41284e035806504ed11de19d842e88e33f14238847694232844509877496f3407c5da46d78b0a0a7436b87748d27302447b8b790d253a4e021839c976b40ac2ae8bb49d230cb42174e8f981a2e8c40f46638cc63032742c04b089d289e6048903144d3a0e2548089085d198e361866293af2d9c4eb4e818aae2a6273fcc0b03a615c41778ab69bbb37746084e7b982223c4620868c956f087410f804b156d2f7e5b38aa117bd39e65598e5e8053087c014832299831c7454382e286c30e9c660836096872d0c5a2421998c2086273bc465086539d65aa803f181139ce604855719a539c61dd8d5d086d2e1e21a8311170e3032737cc1106f22d7446e4e6d981a211460687c711de2e7a041c089010539ae4898b6d1b7539a63e38ba315dd31762a78c5c9afb100c6be4e679302340a732c9df1645398e2828fd09cc30fbc19684349cbf2d9c4ba8bde9cbb005c00884090bda11422dfc58f174616fa72dc6cd0e8e1d0418884bb085d36061ea8d8090a7214c4b746f392b6256422a46018de61802319c6331819396670c8d2c9ca731d44c54e51832a087c04d87ee92f70c444bd86688c6321143184031828e00c41314a4394863032316c62d181938ce7198c0c8e33194438c4a29879e2a1c52e84bb1451393e48b844c9c9b1f1c5d34e49944a1ff43ff847a9c8f304c22e444988920a5423d86ba9c8b27441c04e3f853638760358e1c8d2b1f54494437b86f61a52365c1950d9538ee1128e3a9c7b11ec5ea4e3b832a087a71cc35d115d38de037829a8f472e8c3d18b968c5b2114477862c9c67186c30e8e329c6b10bc1cd83111ae538ce6088845115e289460889e713d20d726c3c0cf0e2e361c1314e318bba1f1c1014e2b85ea0b5a714cba31477277451d4e27981606fc2b88e0c91cb0604472829c99c317b45194b4399c22d0a712c32d08da1a8a036c06d00ca115a29ecc11059614f25c0c26308da07360e68b8094ef29dc2184e1d80de29dc70e4df58dfe302c7218e4b1be924667438a051d462462052c01f0032029422e84569c4701940348430986f30344818c369c431b2453687429c3f29fc4ba895913453876037806b0861) (q (ReplayFast.packedGroup 6 0x3c407981071dbe3b52736ce6d1c423b8c46987fd0ffe1fdc580835d0ee21dcc5578c09000228fc34580b316f60cec3378bd300ee30e42c68edc9dc703c4079810715723b52770c2251ce13b7e55c84531506125c2428c7b11e20ad438f82a30ffa1ffc3fb8b0106ba275c5578c0914ca1ca40008a3f0e6216145bd833b05661f1403b8c3908723b767388204846f038415a871f054633ac3dd81fd016e08da71bc3a3005a38da76dc0431cb52a365e3891716ca2a3271fcbb319e2308c2eb4e378f7625540658311085e163413a827b182638da647c3f9056a0ac415582a3065a0ccc5bd807700f22f4c506820304fe163404d8e3e98f7260424d871f150629644ef89db06ba372c487891718ad018e19c8c8f18f6018c76cc057085d3b5e2c083ca9dab2d9c6324ed18672192a69bc4c91a6d3b2676880f31d9203c45b44ed392ea0f2a768cec9056e0ac47688c8f0a052f163fb8bc4817b02f401382629da33b24277885a8fc730242b087e290b725d442d4ecf98b2196454e47e38fc63022766c45d14ed3b2e605845d005201242b7822f13e5216e72483ca8fc71f8c3ea845d007a216a6a1c3a51a853b2615882b71a1d3b1e01583a0992f065464b4ec5897200fc3d84ec3845e2ada687c5d307e2343a742c54f0ae21522687c5ed0b912cb61d184bb16591eee67587ba990312e468748138086204c0fe4b2d873e010c32887408d33297452f89e9165a2e3c640869880bf302c1148e84804728340fe845d0046098c031805f14d524b619c86488c1b0fb441f44538d7a18321d5c54f039e1522119c9c31cfa194c1ca892d0d523034340835f13aa2a7400282328693243c1a442858856029c13d828500de27046fd84d30756114a75ec97519813aee2e983391632145218dc97f0635326e7218c0b1b4a27b464d419f833a067a757c55706d231f273bcc0b1d5d2a6e0468e7680730a6c3de803915353abe4f389e906ba3aba75cceb902e205d435b4eb99d720a743438eb1134d3ae6606813d0f8a27ac0cfc19f0bed3ac62bb877102ce0a726c0c3391b011a5634a81fe9d5f092c5ff4ea3832e31326f5c33b0672202c5518aea974f19546a94b959eca354c6f58f729563303421b8a7709760c4452e88f1062631d2323cc0d1d3a3a54463462193aa1f022ddcc0d049e09440a385bb13d2279c1268c1106ba214a2ddc24d182216e42d9859f0b76303438e86470c422e546044647849a214a310cc110e3a2a1c3108c0b0c321f5c2ab87df12ea2acc59b8b270ffe1ff459a8517151e191c2ab871d150e18841ad803f06760ce41ce8449174e2ac45c9878d0f8a17fa323ca6914e223c432386ab1d460e6c1d18043137a396c3aa844a9d470cec19c88711561385e81987951c2d3a4e19983a098671f541024b79a0662de2333cc09006e30cc33381fe94cf3e6c2828d268d47302c3ea8c3e836b06d4533432f96d2098c204832f0d451c6636487188397072c1ba893695871c7454385768f832a740018c5905350e2e5508ac2839b1f041c5403581ba00d40e64c3f9816087c61f822096871fdc5a14ab5956a25f45a54e6d8dc22a0c489871d0ee516761bc85c88b131fdc2ce8589181539a614a8951189d396660481bb19a539565b38cf8821b02c407d810d183d11562308454999b30243e38b55137610f46fe46fb9eba3da43968ccd0df5393e1f886d0813b021c04e869a9bf30dc46fc461789ae185a71dc311062d386e2b4856f183d27fe60686c313fd081e1128183040d38662ab803f018d2b4e60581bd05fe01343374a9787f2186c2df49bb8f8e2d540fa46738ce61a1418d43f396ce0fca0d4ce6d0f8e06a4734470d9be21f7c6044621894a2a5a0efc9dd14fe25dc38681df14c90dde11f89f083bf2acc386897703be0f2c1bb84bb12b229fc5b38b4d0ab21a2470643cb95660d2e5b38b4083bf0484386811f069612ec4bb895914fe0a9c0a987ff18222b4c4dd8a7f12b20484386811f06961ffc608815315a612ec4bb862103be2d9c3fd89a3135e302460583d70fbe155c1ce83a30b7202dc4f1858903d60a645bd8079079526ee73c8c1916ce30242b38c0b134626bc64683d7073a0e8c19683790c3e16246068b7b1c5226ec177819703d60f2a569c36715a538364d189af06360f5c7494e018246047c4d8cab316ce26c21e5c21f079608826f5cd531a9626d47b84de583322b926ddcb2f1b2b14147e647a192e61e826b0c7830199355e2f88b049a63187451a4d21908a23c43fc4a8f96da2a3a111c2ff00a6088a547ca8f09b133d64ad895908b133ae021874699bb1adc33488869977132c18745e98bc617a22d5c5ed0b5531ae6048183044a044a00fc01f00320fd422e8a6a9867302401b8a2e97ef10dc25d84a519750aee48588f105752fc626688aa86b30d6472a80d7143638bc7168c6b1cad200e6058c090382200a07ac70501e90d5e0218356979b33746904ab7956e302a592cc3318192b7e1b38e0086bf0f241af49d7938a33aa428c8511799274e1ae8e1a87930f2470c41cd802207324e5c3c91cb1069e0d38c088e17048c3854963823e275a464ce0d181522be71d8c0a915333d46084853915e30423efc3691bd512f62ab8de485ab12f416a474b922e36ea375c9131ac115e62ab8d5689d72d9c2bc43ff89d616f21b0c3611821) (ReplayFast.packedGroup 6 0x30fc11282291a6d008e19f8b671572008c6f18e6d01da03fc19f8c8916ce066455c82b505620aac38f82a30bb20b24586402396aa302419f8c8916ce06646058ab900d20ad415882ab05460d2461f8225004610ac6f18de480472d5460482290456089c11288eb0ace066438f8a9903ce008c5aa819909760e5c52f8a5d07ea27a44f3897f171e125425b84b1031e1f4c6018699068a0414081877680470e8c05b8023045208941fa89d10faa0ccc535829b00ca29dc2cd40238f3e0ccc011829b055a379471e8c0c9d27302c55c8de31bca13660938d2685932d5455c8de51816349c00284d9169e159c5a98bb90a321dd43b9868b0d0e23444878323024e192c50185330f722b6c539829d13060b22736c0ed169e2d4c19f8c8916ce2ae415882ab0e3e176458685190eea296c4c98d589c472ae46f1410389a6307a07fc33f19122d9c0cc8ab9056a0ac4155871f0546037407080d301b203fc0818de31bca1fbc1a485d9187e026c2158e2311a61ff43ff877308f61cd452f4e2391d619446a1cab911d62d24295839c8ca3159c523865100ee02dc1314cf98ee21dd405980729913169c19fc33f18152f9e5368a5e974329a452f48eb93020da46ac45799cfa1aa46a1433f8af20cfc4ba82b70e3e296476482b10d9e2a8429789e706ba06a43ef8b671681215e1588ea316b906a66068ba318122d544dd88ef03511b965b3857109851b3e51a8c8907fd15e62bc833f00d20ad4155897518121afc1b385ed1a6e1b3c63e46d9868e1f9a367cb6709791afe0ca8225187d15e6550897516ce1fb219fcdf1067d113635e8ccc867f2d9c15582b10e3e0adc22680e1087e1b3c4758de5056a0a8c693833f055a303442281279bca302442b8aa91bca3024093811f0af20014010801d1bca1fbc46988cb19f21a1c60086bf01661b941f684a51c76309235fc2750bd915e62bc864b174227d435f86d9172d215e2c08857097a192a19fc0f101e62dec4f7833f064d215e2c089a310ae2f9a325c005004200741f684a5066630943258c0d0622163c47881a30cd216142ee8ceb03f5379605382750bd9349e3f78c090f7a0814049829b007a07fc2bc88d304421a2c67cc8310bda09d2601c7ef18121ff42bc820319f21fbc053806b00de09d4185859114ed23ae38f82b1056e11340768d27087d1b3e22682b7056210fc0cc8c09089a0384079871f15522d9c0ca819709a235ec5bd833f162e161436788d3118a0db42bc832d094a00b419684a508ba1eec4aa8c0c8d9f2dec00080ed0b0a1c7c2c389450ee61a24367849506ba300c606444d85620adc38f897514b210341a4c9750a5e1c7c52c89e706ba2974606897516ce26b41078845155225d45b38b4d169e2d4c4d689a302b60d245d18845162a2c4c56688e5118a23ac2268a0286932c3426e88eb069123de47b8c0d18821f1c35e86689abb2c5458b8cfc9a4f2a8c65f4c579cea159c62b4cf98536335e01e822903fd080e049809b04051cce344873280d30ac415b806919ae17b41ff4cd785620adc0348cd715422f043188c0c99af27742064939908224e2537ca6f149a2bc42b381fa990323dc6404afb95f63792656ca69184132960ad89ac99332a8c67c4c818fee32b263dc8f113fd31de2c78c0d106e207a62bcc9911792e761af8d268f8730245aa87f711ee1f0a3e7cc0d108a17da3dcc7cf0f712d7e620845295f308b44158c0894b71a2c0cc8ae4948315d41874a1186ba3b5247cc3cf1d2522f62b38e75073506c65a988f914e22e743484069981a06c455c806911b23b523d6caf1196e2bb23d3ca5d19ae296a0d8c0691086210446c88d10e3e13ec27c8b7b16ba2a0c0d88b8f14b22abc344873283632e3c52e40698f4e01a4736871f1b9606c45468c568f4f39b43ff87fd155e2c8a223caaf164507d673e8b2481971ff43d340699cda1c7c541845300d207d4375406995063b247368ab90e3e01a45e287c716aa243c48b89750fda29745348a7109c62d7c06541f58ffa31da065caef17523082034ce6d0e3e2a0c229806901d203940838ab916ce25d456d8c77168101a6736871f019639b438f8a831812114c7648ab9056a0ac4155833b06660fc40348199151a07d43df8ac50ffe372c4878c5683eb2a342298a83186a2e3c5628a5d0ffe29a45388dcb121e138c508878a8197032c25d8ca281970fc46048c7b1cda2a0c61c8c0b130e114c76488f1056e0ad415882ab05463b742c680cb10c6320407e8567086a07d42c788f115723b2438f85dd00ee10e4577857b0e72000452e835d171e2d2457c8b7483eb08141128d5d194a01bc13d40cb930e23c46058c0918723b74065858d181230e46058ab9044a329413a8199164628541a940cb840a16342c78c091872302c478871f0bba10e40c085f712aa032c2238ab90f5a38dc13d8567117a0a3c0fa8a4098ef1ffc5624a1196be30c2034ca83181601a43de8c3f04422d9c3458b2312ea28444d14069930e3b8c03480670b1a09f2034c06900ca261c7118c7708653b8e13a827f84fe163470e4edf84ea09f403387bc994b261c54188f101661dbc76f806919493b7e6ae895508722c8c34487bf155d3b76604842f086e0eec18880cb0f7a08142ee8ae70a0539b663d88f115720ad4155871f054603840768485092e2a0c2298e6d1572))) (q (q (ReplayFast.packedGroup 6 0x100c2f8833f056a0a8c24781ef12262ef45e48285016622242288457178a02ec5bd80770352302a142c0ed01e60cfc078810715722f3c3bf87811406056a0f7c0bf01e60cfc0788107157207bc4ba8ca883df02fc0708c091816121424d80f3003e0cfc0788107056201a420185f116e2163c55c8ec9056e0ad415582a3181a23c40c785d10b9a2d9c4ba8ed5097a23640f7803d050a302415a82a3016e323c1998b7b014e01dc6a3428587460ee4337828508ba331c4aa8cdd046d07be242849b056a0a8c4a78835014e323a0d4cc09040a1f520c7c8f10e3e29b452986c91c4221e40ae8043101629bc71f833b0ace253a0b8d04b0aba299c081cb671bb632c205fc5f1003e41e4764855d067e2ae40348faf20360adc15a82b105561c7c1518fd90e261bfc06b800b017e36944f68f4902063a540b88975003e0cfc27d84f916ba040c38f80bf0be201a415a82b105560a8c52e82e307e212ec5388a690a7e30345b3852b0a822ae438f87ed031e23c458b8b150b0a20b46048773016609d471b8c130666106460a85af0c1e25120c7cb090332018413a8107014e199a0b8d04b02e20b8c5c8897f06160c1a0b8cf9b0a0a140c6068e7d0b1e23c4745872502e2063c5aa8c091c5e2f6448c872b1816390c6a789230d520e9450b81a91d922ae46068c0b181223c42c780690e3e0ad415582a30d7e289476a88d311b207bc60483f10bba38c4506877709a6131460341ef852e060400081b310ae2ddc5758b15128906a67ae8b6712ea289476a8f6913461cb434584fd0cde06a474a907900d23ebc76480010366215c5bb8db913e20d7c42341a99bb20a5c35e85dd10261d1c3ab902b1b722e720c7cab902b505c655c856702b72d9c4ba8b4a82070cfc55c871f12262f2408184fb09f22d744a1815b122625f44bf8b3f109a372c606415b94ba29c45348c0d0dd623c459b8de31622138c4058caf0abe238c0ad4103817e369400f833f12ea412c38f8f4913da1c4c37f80d700163f642f890791d92157455c806920360adc15a82b105460b8c1f88ca91816390c6fa8d4f0b863a34744858f0e4a08c4606872b106e23c4815810282b7056435741038d520e9450b8e7d1812248c71785f11f5e299c59288831b7217dc05781310bba30cc22b40bf8be2007c19f8ab9056e0ac438f80dd01a6036408381031972244c5de8bc916ce378c58a80bf169635646f08acd159223642fb88e511022572081cb67005102fe4be897f109a01e45c78d5f159a30d203ccb15162e244c36d877312ba049c14e81710f0e25bc50183f51692170c465858f12c900ee2818c0d0b1e346a014cc0b067e2ae406e801f01b2041c0118c09007e1c4c5ec90790aba0ad415189751daa353c25e8b4b145e3d2438986ff01ae002c7468725140a1cac604803f1d2a037406c8107209601a48158fd91f5e3b2480d82b7056a1c7c15185671662291c6698a5d05c601dc11484bb1f3602f4237883513aa15e2011cb55090d007e19f8ab91d92008c08185f117862bd400f80e1069202fc60582b505561afc01f82a305560ad407080d900520374158871f097200ec053842b0ca2350c1d087f7016e0ccc2bd80791a4d02fe60487f70351007e4ba801e807712e403482ab17a615ec05f80b714d600ec22e412784c21e1419e41059bca1ef200fc1031786008c57e8af50be22c5458b833f056a0aac38f8d1d1812056c68e8c09181601a415a82b105561c7c35f801f01da03945f984d514b201e41fa80bd097a067200fcd1d18122c5458b8c0b157201a415a82b105561c7c1518585020a01e40f785410a5614cc00f80690e3e234c3fe8126803f2d34566801f0d1608242c3877503fe23440598bbf186a283c5e8401f85560ad460586bf0e3e129c00f80a70f7a10ac1a2818f1451007e034871f141e2964514801f0f7907be034871f1ab22b6c4698126820b09d467c80b30d161dcc572810482b7268c4d6868b02b619bc405834901da16140f7807917a60c8c0598533020a1dca0f7c0ed01e21c7c5bd80bd016e12f42bf839f165a0e8c02188c5097605c43a241e791a61dca0cecc7d0eed063e26483cc824f1ffc3b98bd10166283a082c8d31ab1040e19f802316ce2c140cc897502062c5458b82b505620aac38f810512ea0cfc5b382ab0e3e03b452c852f13ce0d741a48afb0a9904162c28cf90d160c8c2998d5911a61dcc2ec4103867e169a036c45d053601b453b402380462d9c26840ff88ba0ccc1b1409b93a22f9a014cab90e3e26042a08a590a5e279c1ae8e9e80470cfc6448b670332302c55c8ec9056a0ac4155871f0046063c01180ff067e32245b38ab900d23b2415a82b105561c7c15180ed020a066455c8c3f1c461fbc13a809b02062d2429980291a6d04166f181991816379408288d90ffa1fdc26c410583321fbc55c8de518162d245a685410a5614cc4b9821f064612bc42a809b0d16001467c89a50b0a16c43dc819d15f2049c57687c303de04120c7c349031e2ae46f1418f9bca1fbc0f386e5098612bc52d8005031d079e0cc8c3f1bca302c60487bd000a063c52d885a831f06645f98cf90efa1dec2c2819d155a3032082c33b073d040e469883114b6264c5a5402381fe0cfc6448b670332302c03482b505620aac38f82a316aa302401188d90ffa1ffc5988bd11d26) (ReplayFast.packedGroup 6 0x51618682c91a9e0e546d280b700fa033c09a8145049507164e28ad6828b302418682c91a9e0e546d28c0b009a3afc6968ad305fe39f40a28e8704be050a060c0c10192116a09ac0b70fba02dc15b8307029e36e41ca8da5026a04cc09881c50a1630246058717037a00cc1538c0d11e21c040998135152202dc2cc85b500fa13fc280818701d60e3c1c687e114c61ff413783330f7a0884100807f0129099e7258d5a838b30240068e7d1c5e286c0e2895f0a62302c72189231c96356c743824b06463afc6968267067b3a5412e833c860f2f646a782c884df0c1c54d425f84de097c74a833d9d522af2185c0c108a90b263548d2d04963afa15bcc11049501b61f8806c856b25fc37142b18c3610fa07fc021003a03fa155c24b13c10a8e5e089c9172d09862c284e0846f2ae45518a34840712b45f241ef8c361f7421f41e991aa29620f3cc1112261aaa0b5c64102d506ae3e281ab117622d45018aee831f156c1cc4185929224ec627417f94e21e9a0b8c7a714be277c5c7416b974e352a033c06700de115a094c11f181a23c462086bd0f8a19a200fcdf1003d01de1f68e9880533024114803d0b51007e014816b18122a8c605801f12b601a415a82ab054617b41f886d100ee11843ea84650cde0a6c01e85a9025207fa0b6c35d1dad02f609d80bc82d705ac00f8953199600a4551895b00d20ad415882ab0e3e0a8c24b848f08b205c465f816c82e335dc6ec897511a623644f485ed0a2e114405984bf0f4905b66048c0b0faa30242ab85a900f200f422e416b85461c7c15582b1056a007c014816b12ea216c6658aa3197e2534547898b14ba2e245c18b7d097605c40cc8b0b10e22d444cc816c82e313ec6048557088237940a38667020d05ae014885b003e332c4a68a8f18122a8c605895b056e0ad415882ab0e3e0a8c4ba87df131629741fa8b8917062df460688f102d6262c5c4871f14ba0ab40cb87c902fe2f443988689050905ae0b68cbf097630242ab84411bca051c0b5866704c505b660688f1154606645858a751d7104b6196886280530adc01483f1025a03940748107146905ae0a387e6825b27b46dc8e4306b2002c3898df51d1a1c941f88029205641e4605801f00d23ebc764901b056e0ac438f894d1996254c4ba812d07e200a46d085ec825b3f640b88ab909f613e42bd8da519363a241188ebd1f36141435483a507b204b474a85ed0a06303473e858f11e2194c0b588d111b231043998a5c82d705ac4a6902b0aba406c3438999153a1a045cc86fb1be2302471789230c6905ae5a8816b122e297443884bb14e23d24439816d1d523aac4ea87c10be6112c1b48d5482e30fc415b8a3482db0d647468e8904620e9450b8e7d0ca6002c39283d91f3615743408f510c4a3dac6f88cd90e5a30247178fbb09fa248c3b1863516b21e4c5d6416b981a1dc42c388310efa1f1413c8c010bed04b64898dd70e9a17c463b85c28077066467c402987e20adc15880290076163c281403b96ce00ec5508b550fee2d2201dc12d16ce2a8400f894d12a63034478849b1bb2056c42186bd0ace0c5c3348887046d00a600f895b00d200a4095813108a217b2014c71f1e92390c1ac800b0e2637d474687251d922a845b380231a9e3a24118872b181630244918e2f1fb227b40148f9b00d21414825902b20f2157400f8faf20360adc1588db91cfa00ec1d28a170a4a2c946d289531a22328c6ec8ed502da1cd40f3402998160adc158871f005205ac2c7850282d703847648aa10546063c606412d856e28d2094c56702b5049e22e8c1d184900ee6fa8aa10d52353c5aa802315ee00ea014c30b00510376478885101a71af434640bf981a21146e240bd827a33ea03cc20318261fba03bc129025a13ca00fc33f017e007c58a8ab916ce2c32014c2e314da25fc1838a5e804b17b45f9401f8e3e0aac15881ef0052007c487825b024e01dc19f8ab9056a009407480e5025e041c4768c0b04422d9c0118c09045a1abc4508c0c804b1c7c15582b103de00a400f890f04b6049c03b8261162e02fc19f8ab9195e1dcc36a86db10160094341815916ce21fc66486af12fa378203bc5ed04ea2fcc6ce4029817e2d9c19f8ab91619007e19f801f017e07bc5b38b1715720adc15a82b10e3e0a8c6058025004630240b580d3160a00a43e980770e962c4c42780790bd901de5c78b4b097a291c72c833f157206140f780250046302401f80d901ba1c7c03b81e904c602f405b839b0976328a0b5cec9030a0cfc00f80bf03de2d9c58b80251e921c4c37f80d7001637d474687251572008c6a78e8904621cac7178c0918161e247ec80691f5e406c158871f0b0a05c4626874b160a21c43e98a5f14ba2e3c0b58a1d11e230320b8cda51d12302c4918e4320f236e469d8633074a285c81581711cfa2c92014c18500510a1667c85ec804b0ad415882ab0e3e14cc27d84f906462d743458025020e1614515844083df02fc0cc8b67160906165b385ed017e0cfc55c80f101e62c3458b8b150b0a2c140cc871f05560ac40768c0b020e0ad467c868b04420c8c0c280b30ec21d3413a41858e3e0ac40708b17162a16140768cf915720aac1518bcf0ee61fbc13a88d311a2231403380231ab206146048981046e1ef432586cd0d8a055440541a99016378a05fc069017e)) (q (ReplayFast.packedGroup 6 0x100446343cd8e4a0f322e2cd6306510f361e6832888033a3450241db88021cac0ed8e2f1436035c73e8e8b061a2462200c1db1c5e286c06b800b0e4a39f474541db83b6390c1ac41db801639f4745872509421cac7608ebf1232076c20045b592f21712200c4010fee17cc30f8e9504963a846068eb70526356c6058e431b3e16d472545f3981a1baa200cdb9029e37d20edcec11d7e30347218df50fee053c6dc870f0dd63a547508eb71d523aac20082931172356c7258a1b1c5a2fb44ba8ca3144a17145b38a6918ca2d1445981db122e31046e545e1829e1bfa2e2c6890dc516d67168a1a852727541498bfd1d9d16b60058e8d0e490fbe1f786d88b53244c6ee45a592160b2c24541b98372065c11045a1818624522c5cc0d0d92290a2bcc62b0af1161e2d88c9289b7027414d43038606136c52045799aa228622b6c3111b690cde23083368ab715bc187452f8dde196a272c60109c9103655c8ab3087d0fee4e8840c8493021c04f83fb04922d82292c9010d5d147e3fb88a88a2f0cec1ad450b9f5e24aa279cf9b0dde3652270cc0d146e28f226ccca51345134e4918c0a895f22346a944979c6615b224ac4030c36171a0f7c40316e1004e00b800f0026041c0f744879aa6336c32a86e8890b2f0c3d1446f84c600dc5c0445b94f22e8215dcaa10bc10a2e5e58a2280bb0c4402e8313057630320dbc28b036d116623a847317c511561b8861b0a91103e19f8de887ef19a435b88870f75087e605822110de087a1f2c36903a63a121cfc053094d0d964a38744863f17c45e083fe84eb052c6004247981a240c2fa42198b6a166453b40a9848e02a20e1cc0916aa0c7a097c4bb094a328a062c2190645019e03388f1181902e680d855d016b2a4c70b406fa0561e4c5bc406792163044125806703921874456406792823044485806f025e092c2f68d29015e1c0c178813101d203946058ea316ba102408a8e5d150e0314033895b016a02e414d897519462d9c4d684bb07ca30e2097c545181501be03785671542022e4ba8c1680df3044485806f1822092c485840f025604bc2f6808a825f250454183f70976070c0978275005a00f44c0836507320f9444f42759216261c5f7840f02563044178824b08ba10dc2c5827503322a8460688ff16ce29c45348c31073e26aa037c2ab181501ae037806b0869103e2a28c0a825f0fdc0e189410976261c60880bb1216304430a82f10496302c0dd8545025e04ac5ae8197044209d42f285a10b162f8c21b83bb08e61ef20e1c941130e3044178824b12160ccc19681c3081e30440dd8c0a881f11a4097812b16ba302c5b98197044209d43de85a10b1638720e1cc111b9a070a1fbc9410e06328a1fac03f0aae12b41b880c6879b24646b143b9981606ec35f43a18e1e24f21cfcbc710e10e5e2e18c910b810e360df8a7a86bf048c08f8a1085d30ba46b843499302015454f434786e2399a1a0c58f1746171219fca87003d0c9e35f8326867b1af41ae43278bda0c9a033c0a700ce09ea193c3f10eed0b2635f8c0a856f335c604429f98163942137c9911831097e4ab8c4e83fb147c2384145954618c20a1c5610fee302205dc2cd0c12159416c404f8e5a1cf432a8f68806700cc6dc814f17b2353c1644033981209340278c0b019e1c0448987cd12ea0c341648d4f009e30340a280cf11e200cc7358a87072a36944898701181630241268c8716ce0a7c0a184bd007e328c0fe8a710e7217742c186b08067303402780cf122602ec0198c0907e2321c12a8e25005e1f720deca8712a631d44d1411584c61024695404f864e0c3408a8c5913aa092c75f8d2d181a39f46378c09049a302c1868d4f05fe04547438395067a3694137825f049a092c6378c0d18160e546d2826f05fe30440de8c3f009e1ef43ee83410002214c1ae8bef08a628ca12fc25f0e2e01344c0822116ce08a476786871c122a1c4d1895b0faa393a12fc7dd17de092c6378c0b1d7e34b473e830d1d0e097c15b868b009204cc14d80c516ce387a15bc24d1812092c6378c0d181609bc75f8d2d1cfa0c34743833d022a0bfc1108b6704521ef47678687056e260405c8e090da21172193c30d05910c1e26a80af068e397215bc033064d09be0e08852849f0e541fb41bd849e0944236414598e2231a0a1cc09072a369425680eb1bba1f74207836d0f6904d61268c710d5503063038613183d02ee00780170fb901f63878c8a80672ae403e85b50b32030405d830d019e0b246a7814f1b720e546d28c0918161c5c4c080330e0206f4006814713de328c66084bb026a04242b3815a826b008400e8e10822b3a541258e7d1d7e37ba084cc09077610bc3de811903fd032612586aa8177042406780bb09f21f7205dc24b157216d44ba87dd061a303473e8e87049a0004478814f0e021f841ae86bd062e114c05d8db91d7e1aac3eb86471a5a245c3b587691d6633845b38ea9120e10042258b4b11820322084cbd91a9e0b22064c5fd1405030660480b701821f740648bd91a9e0b22067cc11049503264c0814f072a36e46d28717181503060608db9029e2f646a782c8818302dc3ee8c09061a0b246a783951b4a302c02680b700fa033c2d688610e0204d42d285990b6a051406480c104963afc69682ff1cfa3a1c12f8143022a042454181c50865) (ReplayFast.packedGroup 6 0x101a123cacd12a62c220d7c8f105ea1c3c38a81af09de2ae418b83110d86091c11482250faa309476684310432163c2c6833b16ee10b4105891d122510b60e0868b1bee2cdc4fe8686848f1a2c17a8715035e0704299844e848721c42af8748835f0bd438a81530e1e155c0e088f1062e0c4436186bd0f1220743a0868b05ea1c540a9870f11e20c5c35e83110f121b0c2ab81c10faa27cc253844f03322d9c2b78569048610b419d8247035e000c22e866e835f20746bd8db7053a202c2f882410f8a2ddc584869d15da12545d48baf131a26540d78215195a29723a0c4310866398419d83330b1e17dc5bb87410f7a054c2e685d1103a089c0e082f50ee6082c70d80e312251dce3458df7166e27f434340e38bda029c48e84570fba038c01b83751d011d062ee8153103a1a2c4f984a703322d9c4fe8157101a064c089829518ea1d044348a450c49091e3b981930891090e0a983170d7a2074361858f0ba217dc12383050bba064c3e2800702260a5463a89fd12a6055c26c8b090e82090c43847a39c7610ca38ac7151572214c76a879991e21a2c27d84f9062e0c443cc81cb06f2098c2b14799803e1d9a050c1cb0142098a014c1bb0866118c22f87d513e6113c70d82c70052304c76647158e2a2a8476a47898672174c217478596ce008a38ac8530f0a214c30e87df12ea01e44788773017e1efc35e87148f0b187451a477397461f3a218c8f1086225542c786b68ed700140cc8d3c8cf70d744668be083af2ae4646854316810186605867b064601840eb476393a22e5a394ceab10b23032389c94d0de620944a2468f87f212946d846639a2631644ea8c2e816b3a7438540818dde02047e98407077e02d2312c95309b1186675f8c0b1812248c1868d410c8e1c2a218c43714ae10c418884bb11e21cfa2f1cc090aa231aa2ddcb671c3d01d6114804b00e916762f185cd0d8d156e7a8865a8a5f31ec606442b89de1892146c42b051a2702242cb65178e1a3a1fbcc110c3e1c4a150c8d714b10a660008c0b1b4a03440418d4904c508be60688450b15003e00787dd02ed04e67a986408247198c67340798c3212944b88139024611ec394886900f217b430c83f912e2302c4a98e33000209345bf822f108a3032117c9e311b630444858b7b01e60a84247829909f6205c0cb859d0ab62a1c5b385dd043e17441178c0d09b2255470240798c32254c252837112e204e4091847b0e5221a409b844918162aec71980010ec61c3c2978773181a12146908a8700f22d9c3b54079981a2e8c1fc85bb1be23034252837118120d6c2ab83f7005a01e43c2476b921630345d184d90ed62b543e384d110e630240cc839b03d6087a3c3cd490f651e1622e89548ee700046058139024611ec434861912a638cc4b887290ec604dc2248abb05de092c543801f17ba2d9c6068ba312160dc426c876b0f8a2b5447e829d10e61b0c1fb476b981a2e8c5cf85f7121a0a723b1c5ed07f230440e982ef049636fc503800f09f6205c0cb890b150e16745b385dd0b1e303426c88a50bed18666058e33024604e423d89710c3230440e985070e42296454346198272048c23d81371ca514be30c8c0c89e727444e340818a5e13ca03fc08100fe08023a7c61b14b11d2e25d84a514c11d166f8837f181117be5b28bd685f717bc17d43f791e21c3c1fb41d983b2302a39ec55708a91ce61b88ec48d531c044768d928cab363c35485e78caa3d9201ac03504c5153e2a78c5d153212ec6b9428d814e179c146827a82bf057c27647338bda100c22b472d8bda35f238fc24b07051c5e3e38baf16b61e3a0e6c80b053a20ac0e641f583ea3354721824e8e27304407682f7057103160628c0a8e1739f46068c2d0ca6197474a8d388dff23d46da46fb8b1e2e8c2e146eb8be22c32374c5e50bd627020d3c1a703020a7440589d88da31b4460542179816014c17b82168dcb36e44f686368dc7356c4cb805c8db32e6c3cc46d188ca118476146cd9a72265c1e446c58452089469b40919ce60244527411f823e31d466246bf8c96281212dc24f1a71096660686c9176630da12bc28f017d08fe7a48d8f0d5227c47b2823f18b23d446a08dec848b096412b824504b613740a2405d80ba33547218d9a89a70e546a084d31c590f3639183cc8b8b190c3258725140a1712193c32718150bce2f082f28d533e0466c46999f0233ba346cf810e9d1a0e7bf8cee809f2e64027468197323daa333ca17009d196e50b8f6a874b3ad41d246539d6a34b21acc3591d1519461ac8e8c80170d6400540d781ae3a2a325c0d71d19190e06b800a8c7f270c32143c99386194a1cac9c31d1107d61ca863e829f0e5437f405d829e18fa02bc05700b906160c28294807306ec01c40a9879207d2006c00d015106f609c81bc8c670054712462b823e23da312c3691d09185e63a8e68865f11b4197449793a2259a1c6c38d18150e7e1cf8c0a8707125c6394129826e04a2101c3830405183e5b38d8880fb01f460842ab855630421b5c5dd10250bee17d8616806b0dac01a451f82421c2a25bc51f18210d162f6825108160e5a05dc4b7017503fe1a280fe8c0304844b14275827a09d22feca83155e29922facf4903b5035630d80d48be71ef410e45ad950e007a200c37117e10ca67218359061a16b475f83291ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x62e2c7810f007a1bfa0c3c2f50d16090c0e0822103322d9c01487f711a602845508247030e2a840c585670115062e20d83110d160bd45b38aa1044206640d6870f11e21a74143811908ba1cfc3a38003007a00b45348189116236d44c08241047a14820c3c43704360ce4199818706222a8438788f1055e2a6c032874702ae202c2f68c31125d061e0c385670115061e188868b05ea088438788f1050e0a6c01e87ab056e36d4038809502320b4c5d1818b030e17b4170850105b613fc08585c6848f090c0e0802901422a843c484331d2210bc19d82470d8621944338aeb10160a1c18a42479542091c2b3808a848f1a2c17a81c1089e2d9c11087f711a6054c38788f10d3a0b4c29881990fee07042ee8247146e1eac1548320848f2a843fe8295048e2ad2298cae7050e3b343d58071012a062c0c385ed05c218bc28084ff0b8e170408581110c4636a43ee87e505b514865018b4a862b000c766428785ea1a2c337424380522d9c6bb410f984a0a3c08740418e1e0bd434589f303322d9c53f8959160a28545e38a21112601040a9881d186221c45808a648083214c322861d046e2e3c618887114c900a60df870f11e200a4018804104860c4421c85dd101a0a1a121c041005200c42e9858f0faa08941148557037e02843878c25086a0a3c19d810f10ca090a143c25d0e8e1d5212ec119149d090e59a878e821f1d5447884390e8e1774406810f019a029a020c0290062155c38788f110a6090c18887550081090e429802900621f5411282290aae028438788f1184a10d419d8755008221942e9858f0c3a03f4575823681fb0abc4058686808310e43a385dd0f8e27da018c7d50e1e23c4219892906221d1c3aa4029805200c455088f10e1e06fc2ab868b05ea27cc0cc831108620284290821b16ce06b46bd8741008217b471980fd072d010618885ed01fa1bec33440318052054c0df82f50d162d9c4f981990aae028438788f10f1200c42c784310d861af4432881d00822d9c0cc8153103a35ec2c781bf11e21a2c323895306b901064aa833b16ee27f434340318f1200a40a981bf05ea1a2c5b389f30332028421784331d220cec01886c30d7a219c40e8d7b16ee0a740018ecd0cdd00c60a981bf05ea1a2c22785690ade27cc2ab870f11e200c4302830505a61a74020881d05520a1a020c68b05ea0cec38b88f10e1e0b4c4698b6713e606640d6824305520a1a018c1bf05ea1a2c5b389f303321c3c47880310aae1d0459e8d7a806319a45738baf167a06fc17a868b089e15a42b785570e1e23c429888d3037e0bd43458b6713e606642ab81ad0e1e23c4169869d04860aa44f981bf0cde065c281825d08ba0c5402080308a630c1416a87470ea903f618881990fba09a40e586f301fa2c14584873f048221c2290cb3d083623c438781bf0aae1a2c17a89f303320c442278b671af61d042908535005a11743374521883623c418882f50d16113c2ab86690cde16fc22e8531005910c65b384390e822a846bd428793e606fc3378197050e117418a804100610b4e16987470ea9090e19d88110a421eb4434879d0482090a014c1bf05ea1a2c5b389f30332155c38788f110a618740148311086210e43a082371af510c6188861d037e0bd43458b6713e606642ab82370a4e140c6bd874880530bd434589f3033206fc429861d0176113c2b4856f16ce028438788f10f1200a42c784310d86219411b85ab060a0b1c17a88f10d1635ec3238995003e0b1429345ab92aa0cec5bb89fd0d0d10c62c785570872068c2ee87c7146e044c675815703122a844fe40298866155c0df885301760bd4345844f0ad215bc18282c71c6218745b389f30332028438788f1085e00a421885ab0d861af4433877318ea18b23b9c689052a254c6ab8527072d1d2657387418bba1f1c65b8a37022633ac38ac15708f91a7615b8e468ce721ec44c894d1609191e17a8b0911ca19bc4934645954e2dd2316c33b1bd619cc22445ab8c5a1436293850288632a9c2864127837e129a050c0a1024e1c3c17a88f10d1616ac0e081530ffa2abc55086450faa10c419d83170d7a2c0451f835c8c8b2a84387822116ce066461883c70d7a191450f8a21160516ae0508aa11da90f1e5508b0106ba2d2c5658a3e835f1af418b40a191e206bc3ea870f08621e8c2c7833b024e0c5c2fb86bd0f7e02840a98aaf052a20745808a3e814323c40d787d50e1e10c419987a30b1e17dc2ee84250f7a0cb4093868b10a601a43cc81cb06f202840bb41af824e06fc17a868b094e29fc4ac8b6713e6066438788f11c522c1450a8a210cde224c1e38153103a30c46bd8b17035d0f1e42987991a6106be18b83110d860a7400184d91d9a31d42c781930bed049e345871502a6234c0d78e430fee0c3432883290ffa412c75f81c11f5e3aac2828f9b0e1e23c473e831712323a1c18886c30d7a358c3238789052a2c042d18c2d2036013c27e87510aba1a7411482250faa309476684310b1e0cec2fb8b771ad640ac09390790e823d247a886810caa3eec7e883bf0f2626cc82190331526101c2858d531eca3d741e385aa8e831f546fb85ed014e24bc566808a8d3b23c43878a3916ce06645a5869d159a254c584469d8bee2b244a98b088643117401b819104c5049e190859112b6049a216ca930a16) (q (ReplayFast.packedGroup 6 0x25d4536870f14ba299411a89cf1c7101fe01f80430741008e1f88023094a1c3c01184bb12ea01fa040c0371d0101fe52e876680e305543a34065946e1ac2018c5ed0c3632ec02a896b180d00a60e080708047008c03f803118c20894114802902aa23c4032858f0102163c5b381550e1e23c41578095103e377c14e4095855e163c1058b670faa31841158155029a0bd42f680a704ee247414785270bee0c5c0c987c50d7a1cdc14e85a3171e06145a584570ace0dac3b38117021a130452e40818f7a309400283110e2a10e40d186b70bba205414e81ad117e245c04a406580461f5403f820b05ea23c4219843700ca0ccc3de87a310ee020203fc68b004631846fb8031044a08a4014815511e201942c7807f0f7a309400283110e2a10e40d186b70bba205414e81ad117e245c04acaa106221c3c4ba8b67011612f4501818b14d227ea03fc68b18c237dc3ea82af02aa17b4053880b154224bc5b38c3080cb008c3ea80410052055438788f1086610dc19d83330f7a0abc70e8065122617b413c880b1542149c3d6892f165230c2018c0230faa00a40aa814d05ea23c403f833b065a0ccc3de803116ce082c2b78095180e163c489870f11e217b40538277123a0a3c29385f7062e064c35e80e3167a185a018c02300fe0ccc3de82af06761f5401880410052055438788f1101602fc2c785ed072e149c5508b350f5902fe011807f06661ef4157802902aa1f540208c6110161a2c6fb833b029a033421280bf0d7a20745bb8aeb053a1efc14a894b16ce2c2205fc2f50d1603142ab88f10d6e0a3c05f8912819b008c03f83330f7a0abc01481550faa00c4020833b0e1e23c4219831103460a742f683970a4e2a8459a86e6812b0bd421980950f4502fe2f68197014e09e42ca8251043202860a3854880ff008c3ea82270052055402182f511e210dc21a89550b1e17442e686b700fe2d9c1058e1b01420f6c4c740a1812a1ef203fcc6111e210e440a85dd04ba055438782f50d16031403f8912812b020443b8672810317b4509407f8b1e1adc2ab8c610bda065c03f85ed014e0a3c0438279028e16542cc854880ff1ef4002871514021eec1b78375028e1f74056827a80830ce42e98436806300a40a680230faa00c45d18155155201040408b670416025419d833316ee1ef4157829d1bd627f467f87bf0d4a01fc3ec40958faa0bd421b89550b3e02fc4528935000a0412040c02900461f54478814d18c22aa45d1868b147605543878df701020ccc3de82af101637ac3df847b028a17c4053892e8103155c21b89550b360c4c22a847b164d01fe1c98356808320645c3833b1c9900c619c84370ba5008e0148155008605342828f9b12461c3c72182f511e21a2c018904b00fe0884011803100520bd4345822103322d9c0aa80410d861af440584d112a63762020cb671566010402188f1174636d42b3808a804740ac5b3819920f215745508f49004638bc1868651011635dc4ba8d7b0ed227b4489856711a61ff454e8db91d2a281475f83291b3639f46b186191a72199c7a8867909fa1a0432a816b0ea63e8c7de8e6301021e2456e856c8103406c04083bf180a1e4c6d289b30e76410c2fe842d206501fe64680718376214a020c819098500c617a868b037e113c2ab8029008623c402083110062203c6da807e806300c40208311037e00a4021870f11e2214c30e80710b1e143203fc5330a7216fa038c5570dfe1f1c334403180820c4417a868b037e27cc0cc81270aae00a4021814d11e201e4018880f146e2b9a018c557037e2e8c018404185ea1a2c5b389f3033200a40aa814d0142033402086c30d7a202c40e8b0912a60d72020c2f50d1627cc0df85570052010c0a68155024e2d9c05080cd101e0804038807f0f1202542f6818d01ee0d440ff8a3711a6066438788f108621ac42198e91068a0e5c0d68461069a098c134804108a2072c080848f01ea1da2066c199037e010c38788f110a61914066858f01f21b0c35e880b052a207447940f98f12155c6da88190f8e1e3c21c8476819b187428640a185ea1a2c0df89f30332049c2ab80290086053403c8ba30062203c37f86bd06b900c64788645052a1af46da87c710d500a601480a1035a1c3c47881870062163c0668311034607ec04687bd000a245c65e8a7114d22a84002897510da1a1c10d8c20819b0624469818700621f5463082250452028438782f511e21a2c61284351cc20a3c3aa80cd0312061c0188229044a30943ea80a1086a0cec0a985d30b1e1af443285a315d603f2066c10f0e8e0e3c46380a70bda033413d80f9126e1f7210dc8bf053907ee18887470ea9062e01f8ea4831300a40c48aa1031506260c380310e1e23c40fd831108721f1c0c4875483f7061c01887d5044a08a401480a1184a10d419d8aa10eaa174c2c7870f11e21e140c4886501fa2baa0c5c5670bf1062621c87470bba00fc6d581fa830f028438782f511e21a2c12181c10fee08845b38199030e163c550818b062210e40d185dd040a04643a38157031227f20c5c0a10052090c0c3818b03822a8410d85670115086e34582f51542163c110819916ce1fdc478828708ba000c01e8a3709c20a5c40588f283172a840c585670115062e0e085d31542163c21a833b0fee1c3c143818b0d862194575880b0d0d) (ReplayFast.packedGroup 6 0x6cc575421b8d0e2a1c5b380b9036a086c16f8845049a17b41f883971086210463a883701be018434582e1037e155c18985dd0f8e1f1442e87ab0aae2ae42f683f10e1e23c41b08a5d05de007c25d81cb020e02b4220856303320654043841d084a27f414d8c1507ba0e640c3877a862702e42f6884507e209341cb858f18e61c3c08e895318821a22170cdf11811047655c8837049a17b403088f1023a052436182410ba9047655c880b15d606cc08e42df80c2372a10dca870436210c4208c750e1e2962120ca01195609e414e80af02e9086e0308dca836b25640da821b1646277c50a89db176a2c1210dc0b9166e06d60308b2313b6372c08ecc410d1104664228e288223033432e8de682171bec57740fd8d960a6a05ccb670172376c1c040b980c21c3c8258fd91e9240ac4788f9b04363ebc28280b91eba03f475f8c530d560d8474a88450fee41e4717830d0652286c35f8d630cce311c27e8751036a018438780fd06c21fdc60481c10bda23c43558845049a02e41f8868b0ba6310c651812f0c9e082c020883f0f7a1f8c10e810b02320444311862f0c4e15f416e84eb023a0b6a0dad01b0aba2d643c989b3208640cc5498b851fa23eec6c786551ee23dcc5fd8f51136a2a746168e9d1cfa3a1a07ec70f043617b41258df1181206ec4918e2f05de02e47ae85051f5e3e6c4ba8b6700c223c43458e43061a19bc32881b50bda092c6f880f701f906d680d8d77154221b446c815b16a6327c65186871c9229a483c824104620b7c2f788e302b20c5c0da833c85bf286c32186510e4a3d243958aa10aba412c7ec902b05be2a845b388f1015e199413c81991af6280418b86c30d7a202c4798dd885bf36e46cd80cd0cce311c27e875116b21e4c4d9904320662a4c5c28fd11f76363c7b98985052503f660481bb0e1e0fc40978e490082310c15287e281ef25d45b38ed30a9a31a205cc21b0a0a3ebc7cd897516ce412c3878fd91e9240ac03088f10d161bc44cf8c9d097602e4387899f193a086c07e40b99d7e314c35583611d2a21143fb90791c860ca41868c091c5e194449181c1097a28146b1866709fa1d4416f82ff1b7227b46cd86191ea203dc7dd8fd1170a104c36c8b2f0a16354c320863d1b4a00fc1d480b885bf2d9c4ba84bd1246390c2f684bb0de214147d78f9b0e1e0fc48258fd91e9240ac33789ed029a406c2ae8b590f2626cc821903315262e147e88fbb1b1e196c7a882df150229ac6dc80b31396144c39a8da485bf1f5422e844f078231f20a6c0411b02117207ec99f13321c3c1f8897516ce0184478868b0bda03f41778c090d0e06ec3378d77154223640a6818d14d602cc05384bf0a260c5c3bd8cab128a1dac4fe421b96ce086a147c3f1002e13d431942419cfa3a1a008c4f7065e0044237418d8bda0fc46708a8112b60532066cd41019905365508c090faa1a8c22e819900062d9c01e8b09169612f451b8b151592239207ec07b0e1e206c4218b8f16aa2d0a03dc8410ffa372a030c02300c21a243f58c4080c3008c41b818d1c86178472586e311a23afc2e286bf1ac63d24333814d108a3a5446788431082093417a868b1f3613f42f683f1070614141cb8e7d0b9a174414782b11572245c48789ed0ece1a1c3448c4112a603f40df866f052601ec1b88b6712a60bd427c86890ece2ae4252806112a631d42fe8aaf135a29c4534887110d22c3461c89bd048101ee7d781270ea23d746238d8f1f76406c2828fd1077e0fc42e685d1024e3d747d785570c360dc40df8b67124613e42528e430bc2392c3718e871d3a15742f68f9b1e9241e463a89ad0b5e34946168f511eca354c285840715262d1c299806f1c5e113c16f803100f6369207ec0231086210407e8c0880c31a2c34484a506e2186c2f689a1132615c46f480610bfa21c4703428f804621141f8814d049a20dc2f683970ba217341c18f4911a23afc83c88431082063472185e11c961b8c17a868b1fb231d4147892305c2008c420884318ea29fc5318aaf0d110b860938f5d05a5049e1b481bf0cde155c2f68571024e06741438dd285a7406c28285e10b8a1afc6b186671f3613f47d7875116b23a5473e8e871d3a390c0868d9b168e38ba149cf73185e27c44c4891d162e381a086cfaf0aba39f480d8f9b0e1634e47a880f7172a3eec285870702190a3e6f88c088483090468441ad8ba606b2143c6111bf5053601188cd108621042c0814c84bb098c6d381971dbe0882123cd530d31090e3d6858f08ed08f62528339041601045ed8abf1871086e5918e6513b63762066ce951d3a03341d2421987f2129419c85d31d8a3b6c3d8420b8672174c1dd42018bda1722073c4a506ce039a044c4b901121e220ffcf5101ed07ee7a48f65172a354c1bb8d38835b0ce40208c5d1b9e0eec55f40b59a8202d20abcd410a3501c60ab807082b314bc0d4415582b2055434b418d8ed236e20c5c1c10376122a0c4cc091b6a061e01f8cea82d71e8421d414d96ce356208bcaf31965043e0e081bf079504365c28b2f152601ba082cba915dd0406604817d00821eac22e40fd96ce341a07cc9d112cd03de340865481eb20744ff81a881c73a5474e8de7074a0a4c066ce7d1a71008e0118df1181102fe447888b160902565b38ada8047008c3878a6d0eaa1d9c3b0867d066a))) (q (q (ReplayFast.packedGroup 6 0x1b619d87ac808f0934064403191b22d02016caa10685001e478806101721c3c08e8007106e12940168c53008e1af45b3861f07f2092c11a8031081a140c0388de30b1e253420f40478d0e018400388371b96054c1ae8b6712a623c407a40318c3e01543da8c9f1ab900b6003883700c23204604400b808e3b1a003c1270fee30240e0897516ce12f4186811d0e1e0fc4030807b1c86054c05c902b11e21a2c2528031026a186c24e848d0932181c309861f209624dc75f86ab0aba2a844218c4102b600044a987eb0016186c550815b16a61fac4a9897510da184c3038499094a1fdc60481c116ce12f438783f114fe2abc24283c714ca21a45868a6918722bcc1cd8bbb00863084003802d076e270410e85cd1dc100b644f83df07c603042e683bb1cb61e44278400b8bda14140a28f5d00161fac25285d306723b145708e3514961aea005d01b005a294452584d9135a16bc69281430666002c2c983890832098c39987c9014e1ea2005cf491c5e286c3258a051ac6311c7d7800b0e4a1cac3338f9b09fa1d442f68c0912463a5483c806d0566384c6dc8d9b1a8208fc74e8fbb185a3f447a883bf0f2626cc82190331526101c2858e7d03f5050e2f684a518722bcc1ee83df07c638d42e683890fd20972016c5ed0fd6254c25e86bb10d22b2c61c802d1612066457483dd07be0f8c14182eb0fd20c142e68bf6806302e402a88f100621af438781270fee302405c811d00c2210c355823500e2092c3fc8137094a07044ba8b67097a0fc455085ed0f6a140c37d8317052e04a464f81750bba27f414e87ab033200140a141458bda31f419386c505d608741e1856b0419050e680827c8063049c030807b02a60a543f5812702a6018403d80b90fee38bc1868c090382047438783f111e201547cd829512a6000428e84a51c86002c50d864b0e4a3d24502872b124625d45b384bd1d2a41e4345855d00622d9c4ba84bd0a3a129420786ab049a050c19d86170bda132428186c50832133c10e414398720e6c1db83b307a20f4c10e8225044e07ac73882d90b9a301c374814280633d740a28faf0bda14143c38e7d1b723a1c3438ae91b363a742d780cd1a723494333863b09fa3d440ff87511eca3eec7e881930bda129483c868b05de092c2d686cf0e5a07bc33780310526412c74b41939d7e1aac33c8b95049a037c28585031906101c2e685d1203619842098a93209601bc29983eb043a1bb4112822b1a262c6c3f4829282b3067c0c0829c828b0a54000897514fe2abc44f88690b5e30e41cd83dd07be0f8c01b85ed0fba170c2e685d10fd219bc12e829b013e01ac6cb41438fd20c3a093c11d0e1e02e403088f10d1623a41b085271082210c30f82ef087e17b455c81ef0b5a3b5409384a50063100c6f88533181200c410e41278376074c6048b8f19510476422806111e2139c38788e902a602e430f811d17862aa43188a5514a211ec00f80950a2210046ae411d80c202e447888450e1e23a40a984e70d0e047452a8a4b08f62e0c04a819b13d639dc43c411d908a018447884e7049602e430f870f0ff223a43458153023a16b43438c9f1552051409385ed108a23c42738ba30c3e1c3c554805504961fe40ad8b6703622d3c5f885190a2602cc2ec82791af6280418b85f70d861f144a24127974617b402a8403108a1c3c5b38975166a29944f284bb1bd201e41ae8ead172617644fe411d80aa100c42288f109ce1c3c3fc88e903aa050c03d87f712ea2a1c23d8c0914ca19bc536823c81732a1c05c870f14da327205cc0b9023a049c343861d00c21c3c47883a702a61aac6208953108638cc09a8c73103a21042f683f1192217042c7807d0f8e064c72981b30e2e2ddc6248a4d053a2c4c58886c30baa090445b8536824f23c408e870f00c202e430e86ab1086210463a83a702a638cc09a8c73188217b41f88c910b8217340ec8ebf20f201f4302868b181238bc18682df13b62a1c7ec901b1f363d2473e87231c860d6439284a1140a358c33384fd0a0a3ebc3a88b591d2a3a1c74e8557124617b41f8870f14ba12ec09382ff18be36e46cd810d1eba15c41b48d55043a05643de41279fb2406c7cd8f491cfa1c8c72183590e4a12845028d630cce13f42828faf0ea22d6474a8e871d3a248c1f881271eba043414c82d282b33534414411d8d0e2a1c05c8f9b0a0a06d47d7821b02b221141268c7320f20a8460488d91d7e390c73e8359106e0c345028d631fb2406c7a4800b0e4a128433384fd0ea22d6459b82df205615743c98e951d0e3a744918e2f0bda0fc41cb858f02a631044a980df0e1e04743948c2d1ea21a045d686791a72366c14cc24f053236e216fc8431082394a150c7f70435064e421884118ea054c620870f16da266c1508a5d036629c4534878f15d6138c404831482b31a1c47880610e1e056412586aa82b30c8417088f100c21c3c05c821b03b20c4c0a985ed07e21a2c16f815902a623c423d8b830326066c5cf89ea82b30e5c2de8c090e1e23c435587f90cde2a1c55c8c090aae17b41f888f1003e072c08380ad0ac60c44043841d08720c5c37985dd02b21eac32c824085bf17b41f887f108f616f455c82de864325d44c543159016157c45b852486271c7c35542e184362cdc05c42df8f8e23c41cb86fb0872060435e880b0fea) (ReplayFast.packedGroup 6 0x2a4c4e68b2f12562e5473e8d38805321043fe8852804723c40118b6718121584380806500fa26044b98979043211146208e7b06ba1aac0c587f916720aa435e80070eb600a402c407d9812008c252807d06e61f6a03ecebf1c5e286c2d48c0916ce008c18686bf1ac60ca44918e4300ca369412780b5009e3d7438089ed0672129402585d30a0a3a5447884030ac217b483c904b1f5e40ac003807d012a1c0447886c915b2054407b407d9f362824496820b09fa0a8418887511f763f4403e8c0909ee100c2f68da906da27bc1848c69015a181c24481d71a7e09e404787e280fb03bc3dd8c2b00fa36e431e82df1256101c20986d907d61bb47a48d12811f0d3c05882dd05b501f65f5875d1345019660480230672158402a8af2809302bc17f85ed1c26023c0c1825116d21452014c4030ac213dc5b482630f9617ec38c8117062e256c3ac8cab1a1a32d2011cc091c5e286c4918ebf00963d7483c904b1f5e3f6447883f10e1e3af47cd85050ba603dc0e08e4301f236941868329049e192c6a0810f1c5e012c478870f0bda25d41f88ebd01ee390c2e98c09038203e46d2824f06520c3419c85051f363f645b385611436248c75f8f5d20f2412c7d780af019a02bc17f804b0bda25d41f8870f11e22d9c604856109ee20dc03e84930052223c445887d004605f43ea8065096609b4110804908ba060c5508ebb0a1d033674a86bf019a02d48158007009e0a84187817d09fa3eec3a88fd1170a104c36c8b2f125604bc7a489311ea2117473e82b303f5043e69d82311b72044430c85a913da013c1508e950c7a13f47dd82df0ea23f444958b85165e104c81586d8821302bc2f68461000e05f207cc3391812158401f833701f103de29380f680cb23c45b38c090ac22ae427a8b0312a60d7415486bd04c600dc03240f989720422061cc0903760b2c1414011814e1194535400591e2211474d8029067e0b2422e8ab30e1e17b41f8832704822a0454880b3015a029c756876f00220a6c3c08005174616143db87c503562e3c43a873114b901de3fe87ff08f60b243878845064e090454880b314c63ab4580404b80ee012c2f640779cf2302203acc7d1da1012e42d807711e221140c584c90e023484164819b000e34dc02588c901860edc05980af10b634dc1f684c9033a00f42b3807504de1e0c3b740c3933a1b141e1844e80ef39e44228c09005225d45d188450bda01dc4788c0916ce001c25e870101f20fc409780c318122d9c25e8adb108a000c114803d146e1bfc2708deb0d7a24c4674816c8187043c159822501862a1c4d1410f8e02302425e845d02fa02cc05780a70536309400283330622068c2c2818703121dbc1cc8a910b4103e63808d2118322d4c6048b67097a2acc4368ba311e2211407c86c90ec614642798743031226c4539822d0bb6137405986a9121e092c35788b904f503be3bd805b8d861eea02cc4a506720e8c2228bdb07da174c10c823d04160104306877b0cde22bc22f84f100b203bc1f383e900b5030e38088f1108a25344a9858513621af40c4407792ea2d9c00385ed07e2043c003807704d6030c3808a8f108a2acc5d183f1183239d42f685671c022d9c56d83cb11e23024364876313ea1bfc5dc823509e61f543eb86ab140619ec53e80b30de6268a061cc19018501de5b38007045e01dc18940218042065413b8d010d6d08be5b388f1158e08ba087c0a708ca05f2061c845174617b455983f118122d9c25e84b9007e1c3c11a80c3032a089408988f5012605e43fc852300aa09f40878a99117a16cc482832d1a29030e60484bd097200fc18a82290f7a0ccc1cc83dd01860b842254315981212f425c884517460fc401f86ff062230940018055021d09ae1e58e4882fb1bcc70741019c5622ba03bcc090ac231ac1f684a9095609ac76281010b220db41b9844b13522a444ad8077188a05f43d543139da63922080cc0909720402187c44b13522a446b342e1952201da063cc09018e36d216fcf531eca12ba16cca931256101a169cc09007e1a52135cc090ac231ac19c8ec509520fb44b48e8317d108ce11980a884d309a41358a6a84eb3aac13a8ea8829705240a58d6a8037006400d8c2e84672ff41194273908a0d6c1b8833b04e50a867a481fe853337cc0fa42978d821fac14a42939f36141462d408d97c6301c3de808d08f210ca134c26504d203120f3c71d03cd0a0e1f884b9007e1584020892118a109ce0df803f16ce043c59f8b330b4a30f43c742718da61ae470a40c7818e1ef2080c03f18d60ce42c3408987e212e40448a310bc604040a3425d8aca0b52120c3f108ba29aa11fc9831312356210dc3f101063a8c183846d1b0d07be0f7870c842f070476a410f908a12f4087839b073a031c19d8b77198e0a7415787bd09c1083601f84b906723b1463f8c9283df06fc2a085331c3217ca0eccb67198507562f285c8836b09c413980c48367302447787c70302068660487f716aa1f1c4dd8dfc833f0bbc165833f04960b120cdc3bd0782232403b41938952036c1be8de882eb146c3854145842e136a0a1c4871f4504d612688451909049e345819913e504760cc80c481eb020c1bd40b59d2a02d2071c95916ce2c340d08352819313bc1d540b99b7201744f68bf900f7178435f80cd12463024716839501c5)) (q (ReplayFast.packedGroup 6 0x8c46b18f5d1e9202d41508fbb1fa2101c54986430e4a0f6433384fd0ea20efc74a855d00de0fac37680750046186c00384a506e217b41f8855711e20bfc05784cd0f0e0c3c05284f9065a0c942d780df152e30e401086c309e101de74a8da51c86093c7ae810c80eb36e44f6863d0656344c13a8c5913e1017e0118c090aae06fc38788f11c421b245d9807f00be0d244228e451b6a12943ea839b018e10a405382571ac1017e011805911e21b24604807f0aae008c3f58bb30e1e23c45508ebd0c360dc4252839b0676109c5bb85030a1a093453688f10e1e1b240ae8bb31c4200a4550835d166a054435a8cf10539016602c83390ba60fc40118c090aae011c38788f100662d9c02f884500f2214c003835d055227a475686bd17ee02cc23285ed09ee0c3c0a387bb0a9e05cc278405f80b20fc40118c09037e1c3c47884e90706151c29c824d1d3622bc0d6812e80b3302419c802309de155c0df8033039e1154660404b8bda0fc42b882ff15020a1c36840479be2008c60481bf0ae223c40148033008e2114273885305ea1ffc02f847b174625842f882c91a6e01da023cc09008e23c441b81e6808f011c1f88023037e15c44788c73066213a412687dd0c22181474d80510da209a41c640478046389c2f681bf0e1e3afc1f8807513da1c3c1f8855d1542406c6d2814f1c86392c14c864b1812248c717824f1a8208c46b186430e4a0f6405a804f0046389c74a907911e23ebc3ff8b3500b23e6c282804709fa39f454884d509921d4452e8db91fb23d2425d863d16b20da42ab8f510c82121c6aa8681011e24ac6bf8b85165e0cac549901f0dda1e5481a84050631011e0118e270bda06fc2b8870f11e20c9c3bb82f505d60c043fc8225008e310410e853f000201442e685d10aae270402580ad04f22d8c05182ce80eb0d8417a82c906d2155c19384c91452004414d403392fa25fc019405994da3884411877d101638fa025c263020e05e40bb4033967e3104429402380b2008a018c0ad0481008e0118033067e012455088f10e3a17b41778c09077206ec125800716ce25d45438a251daa0d7c04a8031031a234c2488ac3017a05bc2ec880b11f5012630f809280672a84604803303823b52019c30d1c86012475f8c09124638bc01185a9006601d480d80c11fb2040c2828faf1f3601242fa8f491d7e38bc50d830d0b521afc6b1866709fa1d445ac855d009641e482581ff1f763f445c28a930f2a26cc821902b206500ce01980b504362fd2060c0490972302401f8aa107e217b401184c90d8a01545b38975011612f462b8113153206741968179075e033203acc0900460834024cebf0b52040c2828faf1c5e286c6d281f50d7e358c60489231c86093c05a8f9b1e9207fc7dd8fd10046171402784fd0ea23a544f68701009641e482580f90a0a3ebc50d8da503ea1afc6b189231c86093c05a8f9b1e9207fc7dd8fd10b8a013c27e875120f2012414783390ac2174c27b8055094a24b403a84450746118c22f81950fba098c1e9844119060bac06040499fb22e142098109067215842e98da503ea248c12780b51e923d4432f8e9513da0fc46a9812f0c820ea40a6863d006e01246dc410992562cbc81586d881f3406c550855d077e04247ec821720363d247a88e431b4a008c025810307e217b42828f9b1812248c717907920963ebc26486c500aa2d9c4ba80f9097a36e40ce863d18b21904243892b080e2a4c4e683eb0dda39f46024109a0362e1454987951366410c815903281f3014c67083c30439023e7d7808e81ef17b4128826502290336264837f1889024e26483671155023e3838fbb00fb1a0c2f386988047016401180070e02023c1f88c0903762d9c12582ef0bda0a944ba8d77150e12f446989a3106201f4379408f80461c04097809300461c0400388f107e22a8460481bb16ce092c17785ed015e25d46bb8a87006212f40be89a300fa1f544a68953054a0d7437d86bd0252023a049cc09000e23c41f8824b0bda1bec049870116ce25d46bb8a8700aa12f446989a3134e20c42bb85af0e25024e3808aa116ce328c4ba8d77150e00c446980bd0ee2268c0bd894d08f9023e2c2818880fb30243ea82b70d3a081422e80930501008e011805995421932011c023203638bc50d8c0912463afc7d780591e92040c7cd85050b52390c18683290d7e358c33384fd0ea2023c6048023007e01642528aa116ce25d402a8a8702b635dc1af84bd10da2d4c45e81c1073a0cec00389a3134e254c3c689b9188201f2047cda5049e02d47a882a11f763f441df8e431d2a3d242ae8b670096100c80d89230bda3d7483c904b1f5e25d4543902b000e1e4c4d189b317d6410c32b9033172a0b6203ec701154223c435486ab122e1e2a032ce951eba3ebc05a8d391ea22e547b286991f761c1a02cc023203638bc50d8c0912463afc7ae804b20f2412c7d78fd91c860ca41868ebd0c963e6c2828f490b523a545028d630cce13f43a88b5900b216a474a8b6712ea2a841f8830d1d7e042473e8e871d3a01940198c2d189a18840cc8d7a80cb012c01185a91d7a3f6480d85051f5e3e6c1948f491d7e38bc50d830d0c9628146b1866709fa1d445ac855d20f2412c1508fbb1fa22e1454987951366410c815903280b336e46cd80b505423d447dd8fd1170a) (ReplayFast.packedGroup 6 0x1ebc6f88c08803f2a1c00f40099be230240098023006200cc27d84f900722a1c01a870f0bda092c00383f10012000c3be82850ede0654059845d0de625d403f40098062302401a80331572008c6488013000e1c3c12585ed07e213ec27c8039150e007c28182ef0aae23c40048441015a158c0cc841d084a1bcc03f898116ce03bc6974009804600cc27d801304963024543801f07e2324428185ed0df6173417781d3058a0b34163855711e2001c0838147054e072c01b8b671d02343403a89750066008c5b384ef000e343455c89a30896254c1f183df1372310460f85f70302056400481ab13f901fe5b389a280eb004c011870f03a61f1451b858504120a1201cc5ed04960cfc237840b015a158c1a28a6b083900d600980230bda092c01984f909f62d740578279009a098c1a280fb004600cc27d84f900262d740268263049610240e98c910cfe0b3417480210bda0e24263813317c6386c10e40319be2004c0118c090e1e074c0198c91000e13e427d8913006215ec739822d1a8a01d400980231812155c0e982cb012200cc27c84fb0af61c3c68b8369006a032c154840b04aa02145c78a29007101d65438083011100c603a8cb7175e00c47358a8711e2008c489870f106e001c668807f16ce1af42c186b0811325d45b38ddf1d62112a041c04d1b8d01d6489870f106e001c01880750eda1b6c03fcdcb16ce06f41ae407580262a1c00f8033004630244788557106e13e427d804d06f2098c20480ab05520c4433487bf171e01d2018c0231812004c01984f909f6074c2b8833f08de3abc17785ed115e00c203ac0330046004c27c84fb106e23c433487bf062e229c45188a10a5e0aa45ae870f03a6001c55c854116ce377c14e815d0a3e027425d8a71052a031c4a9862519d6378c03a8a85042100ce6f8803280ef0fbc01a4075934a333c4d4405f954206ca019cc0900ee01d400980230fbe2a1c00f85ed05de074c2ab8b6712ea1c3c003824b00f2112c4d182c5129a0b1c16683f10402037402f80af1a5200ca02fc0230026074c03a8007150e2d44422824b07e208042e682ef003e0b144858a8f16ce2a8c5d1805f025e01fc5128a5d1706083c43880830b0a0a140cc8b0a81071f140d585f680ff0dc46fc896b1c3501de03a801307e228d203ac01300461872026c04d039501be0b081a680bf004c011871e8097274456c40218ade0bea009c013096e00840098e4901310086010802318121ce40098aa3174600fc1b88e81009612e45438c0912ea09cc4df8dc28097004c42283f10bda008425c8c09007e008c2ab81bf0ae20da438e80110ae6040441a400f89f6003a009cdf100263f6402f8f5d1c5e286c0118c0900fe008473e80d70bea01d42828f9b2036248c83c8ebf1f5e231c721830d1d2a24647438e9d1e92358c33384fd0ea22d640868d9b1b7203446a4806e8027017c543802300fe00840258013004630240df855706e22d9c2f6803f1a3212e4051800707e225d422589a312b60fd41ad839d065a0f7c1f18d15184e132c0538391011a16c42e682890226025c168405f8bda38bc50d8023181201fc2ab83f1004239f406b84b9007e17d402580750a0a3e6c2ae901b2056248c83c8ebf1f5e0da4008808300be36e47ec80771c860c3474a8d9b123202d46b1804f09fa1d445ac879301123d4c3408f491759023e26b8dfe80bf008401185ed07e206fc264837f0026017c0c980f7011d028e2aa82d4810717b41f88a81060e1f54041408f89f20ac2025c07f0046186c02588c71d2a3d747178a1b1812008473e80d70bea3f642828f9b00ea406c49190791d7e3ebc721830d12323a1c6b18e9d011e36e46cd8619009e13f43a88b591e920432047c0d11a9201ba025c5ed1c5e286c0118c09037e01fc2ab83f1004239f406b84b9007e17d430d8fd90c0a14147cd80750aba406c815892320f23afc7d783690cbe0044721830d009624646dc8d631b36186402784fd0ea22d6403b8e9501123d4c34086551f763f445c28cf7165e24ac6a98f490c8102266cd8d390cf231642b940778bda0fc400880230e3a30240df802100ee20d2041c571037e03d40cb822280ff3af403a8c090046008428b8bb306e22a845bb807f037e155c5b380d5095a001c01f871d150e0e74686808312ea112a041cc09007e26fc2bf8eb1053a089417a8913022613841268c9680ff0084011807f0e1a13e427d8adf1d7901fe011861b1d7901d60118c09037e00842a88075007e022203bc83712260b5a03ac023181206fc0108551007e346475e803f09ee17b42a884ef037e100c30d845506e212542b4856f0b9613041018d1480df020c25c8147025a098a02fc3ed0992389c164877680b3360c33c4047976633c440588208067155c187817d082a1064498845c804337c4023805900422114429870f0046001c5518ba300f221142f683f11812155c0df88f1005200cc5b381b1166a1ffc1ae847b1d5a1af412280b302fa0c3c3ea818902ce157c23e81f115e100862828faf1b4a053c7218e4b0532192c60489231c5e093c6a082310c861c9475f8d6307b23d24333805f1f3613f43a880592036011c7ae88c7016a0a847dd8fd1077e3d4474a8e9d004641e473e8d39172a24ac03b8fd916ce00cc80d85051f5e36940a78e4b0532192c491824f1a82)))) (q (q (q (ReplayFast.packedGroup 6 0x36940a78db913da020c3258e430c6e134c1188ec11ac636f4150807d1f360b7c12c81aa83af0f6406641d58c3e0b8a0e7c427039d072e5578a7f18ea29620e0ca7116a61a420dec2c7058506e60e4873c822f187c08b40c39eba18f433180c281df0ccc07740f99812240c07c89f9104633320d8cc09120606c2041c08318150136074804c836f3d240ff41b39af235fc69283330efa2cb20d8c7fb0ce9066e6058e43033506b63618d9913f506ae6048c0b1246390c4f68db91c5e3b046d28e7d0af1060e36a8182834f3ebc28288e0833f36946dc89ed0791056e7218c0b13da056a0cdc92304b506567d7829283272d9c6f1418d8efa28aa0c5c6c91279061e26a8d290eed060e361877b0d4d05f66058da5029e390c06e811f13da36e42698e9d0c7639f40ad417982f23042091caa3174620f45e1812282f739f448c417996ba0bdc15f41778a0a37020bacfaf0a0a0c720b9c5cd03a905be3778dba82db141458e416b962e338a0b4ce550241058e541889082bf2c4458980fb1ab9056e6d28db9023e1b320acc4c716c505463be8d68828b06ec1b3805101e624da09bce430af104d630e84ef07c904ce06b80aa825b1bbc6e0412981da1a3a06ccda51b72036208fcda50dc9045e4e28b2282233d746b18c470542363c616827513e1038616f8fa281b327b419540c7a042031a061cf49065502f62ae80c0811303c40798d6c80ef2774591403f84920a6a009c975007e004c608811718120b2c0dd82ef046a11a43908a8705c5017654387031b6500fe4ba8013022e00fc02e8c1118120fc416581bb0c3a165c16985671831017600981171812304416582aa807f00fc55c80131822045c60483f103760b2c02e861d0b260b4c2b3808a80bb004c608811718120b2c155403f8026304404481170186157480d8c0907e206ec2828f9b154204a406c812d0c3a31c430a85ed0d8e39f401f80770f9205e408f8b67169500fe7a481db1d8238bc604889b1b720174088864b1232358c33384fd1d0e412c60880e11fb200fc05d81bb12463d740458d11188e159c6698d19180e2c846c7875316b202f425c8d230c020f7c5578399055a0cb42bd40bd9f5e23845c280c1014e0e1405186f7208602f480f8b3b1f6e3e8c6a98f651ea205d47218d9a823f12e4604803f01760fc416581bb0ace315c15b8cd31a3210642128c071382047c612412d8026304408b8c0905960aaa094c0131822045c604853d05dd035663c904b01a90486543870319f9047e262815e822715d4089411796aa2a840098c1104962ffc045411592362a242f7411385f23252088ca1b0bc238b444d8db881bb03740fa410fa0961bda086c97506950426821860a820703ec3bc41019222128a07dc9111236308207ccaab0e2103de68f81fd11bd01f65ab807c8067058c01940f5971e1c9a077c36301bf11cc23a8c1e81bb265c13340db81460e12041c05d132e020a06ac0a720860eb437b80a281a3407c05e40cd9e92199a065cfcd07d5031e5cd903481832a4c3ca40bd952640d205bcfbb0ebd02ae3218724814f41e43cd40a5a0f21bf2051d0790b9d0276072814481332c3c605407788da01da022c5d70089025e535817c81272ae4697409184be0a52046c1b9181502261f8859c810f048408f400d81ca0032042c1370c55017e0118628805300a460840358c7e008e0fa83948027008c002805f006a08d404283670952001c0094085800a001c2dd408385e6356a03fc567073901be27e875280bf30240118b550fee183a011c0350c36008c02f8df1181200d43a2837d06b612b42ab803f016e0e7427d81070fba104406d8933093e0ec40f7405f800a001c2dd4023806a0014256837100be2ecc240870d151601bc0df8517007e155c1ce80070c022d9c3d0802312b205ac70489a518821efc3db8b330afe1e3c2d2820680df01bc4228035049a10fa037c05f18122d543e388ef17662a843fb806e80bf001402f87df000e16ea02fc03507f2037c01a8a9718121f1c02f83f9095a04d44bd878880eb0bd4177836080af0bd41644035806a1ffc00287fd155e2c8a01ac975006a2d9c6ac40398f7e1aca01ac039006a18443028c9111e2015a01ac8f1000a012c0028119006a00e412e81bf0aae00fc0cf8df11a320da474086e90e3a15c43f0836105ea0fc41cb85cd192a270202bc005023200d4025871d0aae00fc0df83690fc23a041f88df11a321ba44e085cd0b81012e38e8a830ffa2cfc3ff8aaf14b101161218aee807337c46044035800a001c2dd403382d21a5a018ce7d003d008e59b8b3f134625441ae401f9c86301431e8ea91d5609d468988c11ad5004e4ac8b67154200a44ba8c4b06be12f41eb8aaf153230e4021886916be274a004c5eb060500166f88013003e00cc01180091c66004c0e98c090e1e00c42ab82ef11e216e42db85a70b36211401a802300260024719800701263abc7538004806b2a1c01a82a9088202b42b181950622015c0438ae718ea177402587ab053611741858649156100d601180091812004c2ab82ef11e200cc5d181d3000e16e427d85b70b36211408381470396013401b804516ce3a0468680750b162b9c3e7831114ee3b343ea8c63192e06540db403191e200245d18a4913d2279c42840098026002401980230496324427c84fb0af6) (ReplayFast.packedGroup 6 0x141c15585bb0d1625d417789dd00ee38a40ef8c191b16126c5d88567000221a41cd8dbf03d60232032c6eb021500f615581f703f20e6a00dc03d003501564ba8bde807b25d45ef403189aa28cc1de819c8037302c00d865f00aa3f647608da5029e38bc0fa86bf1ac630244918f491d2a27b401e8db90152156c0188b85034e091c09c8e430c7900c602a8fd91d8236940a78e2f03ea17147a486bf1ac6199c00d865f1f5e14146058c09124630444f6803d1b7202a42ad81ef0eca00c47218e950c7a035417783b907e21c0c4ba8a87025e0754815814d03e100f660880bb0bda0fc412581bb060e3524017818715022d741118263007a0f5422f8463011218540068c1f0836105c0c740319822302c604801b0e0640ac02a8fd91d8236940a78e2f03ea17147a486bf1ac6199c2828faf12ea2a7c7cd8e030eca248c721824f016a0bbc1dc8b6707e2197c74a89ed18362c9c0a68b83203639f40cd8c9918f2043c59d8fb71a6604e42bc86791b72188400e818680373b046d2814f1c5e07d435f8d631e923d7462380551fb2302c00d8b850062390c12740319812248c7608e7d00c9006e608824b0bda3d2402a81891a5202bc01883f11d8236940a78e2f03ea1afc6b18f5d188e25d45b38fd90b8a199c60485051f5e1c0c03382050eca380c0f78f9b0036388422e8757012d08166048a870e06302c608824b205617b46948d4901760fc44ba805503760b8c0f88339188631a430a84f5025e2d74020808908ba0c1401e83e1192507c680d855d018231e40d1c0a7040a028c1c2418980623b046d2814f1c5e07d435f8d631eba311c7ec85c50cce302c60489230a0a3ebc6dc8bf913da02a449281e70eca062454387030bda0fc4608824b12ea3f6460589231d82075473e8c43045d06267608da5029e38bc0fa86bf1ac63d7462385051f5e17143338c0b1812248c4f68db9015224940f387650e06304405d85ed07e2092c0dd8f9b0312310c30a902b025e083c0208b3b08c61f8c7db82c7078906267608da5029e38bc0fa86bf1ac63d7462385051f5e17143338c0b1812248c4f68db9015224940f387652036157406080a7070a028c1028e7d026f406c4f68db91d8236940688b3b1f6e04dc0a140318bda30441258ec11b4a053c71781f50d7e358c7ae8c471fb217143338c0b1812248c2828faf1c86093c05a892503ce1d9401880af189a34a40cc902b12ea2d9c5598b4b0ace0fc47ae8703025e2a1c5528b2717122e0c5be896d018e1bcc80d84650aba030461781fa80633f647608da5029e38bc0fa86bf1ac63d7462385051f5e17143338c0b1812248c5598e43049e02d449281e70eca25d45b38b4b0ace304474a8db913da1c0c0978aa50c7a2c9c7cd80e117122e0c5be8fb71676031c05e80310329043e80d855d021d031e1f88c09037601043c487e30faa0c4448581a3031236142c240bd818e406c2ae80bd03e101566088c0b181206ec17785ed0c3e141c24780551d8236940a78e2f03ea1afc6b18f491816302449189ed128236e4054855b17f239f40328217025205d210bcc110c3e302c60481bb0a0e03cc0788249203639f47608f49124636940a78e2f03ea1afc6b189ed128236e4054855b17f201942828faf0b8a199c7ae892503ce0efc2ae8e95045203045528129003e3e6c7db86ed019603441028217208240ac48f405587da2a8402a808b0772159c0ce41299eba369472180dd1d8238bc12780b5124a3a546dc81ab13da030c09440599a6603847b9814b00b1093601985fe82e312940b8424984962da4687418784960fc42f68186848b2ae4559824b18d105c625d8170838304e40e04243970a3edc2098b3b041d07c6102820303e103567ec83f11822092c2f68c430cbe3d2409c8247034e2e1481580d4846b04e40a1402d976600b2118caa1008d08260688208845f369472180dd029e192c0ed8d63016a156c0328b8520560352116cc1103760bbc24182ab0e0a242c0a8841e8453187c396902b01a907860f081f31159088e1838c6681c33d74070419f9d2a38bc760819e81ab406c2ae80d484432e9455984b5054621244eb419f8cf239f40cf40a9876a020c05a80a91d82001472041e392060d52087c91f20821e5c08781e284373d240de42199e9204a2106c1c10f2619e40538ea91d5609d41d688c11ad6083206dc2471a6608440b680da83830a841088b590f26029c1d680a3040a31e45c2816d1e92050a0d0cbaf038102164788c09010a30240d881a112722b120fdc5051f5e1c0c7ec809b1f363d240db8925034e34cc5c28fb718f22cec102891f03e307c482081fb0709078e0fd81f1070901c6038877483bb078c2ef8aeb03ba2ba210bc1f103f60eb2108c50500dd083669980a302da083206ac79301a903e66048b550e061b045d987c701f1036e5ac8b8501b5083e6ba8797014e0e14051855d0409083654a820481b731e406080a5040a036a104c205014503760a780dd1815043e822810e814b410c0524207a0861422102d043021d080e80f86f484033d4c34041fba09618e2053d04b014d07c682586f8816f1a3405b41ef9ba21d420f3c68d0ea1008e011823083b7350411841bd890e1a62094c4871f4901ee041807a811306f460840178c3e04a200acc550111003e00b800e801b0054006407d9eba)) (q (ReplayFast.packedGroup 6 0x1d1c53484bb062201145888b1309c603ec471852d0a4900b6550801b0e0600245b38a8702a2018c0048703005a19ac447402d803600b4608800919721c0c543815116ce2a8408a880b13fa06a43e2899914561dfc3c08bcd15de163c41c40638e9a339c653877b0eea266405f405f9542227407a402d80122e8c41e870316ce2a1c0a88e79181630240918ddf194208b200dcc11005a174c605801b10720156543897516ce0fc400481150e06125c73c847f107a3b4c60d878900822c9c60c8c0914e2323418887d516fa159c2c182fc805b006c7ec870300122a1c0a88b67181614147d78da5029e36e44f680830c9602ac08a8ec120362a8402f8c091c5a03e44818e7916aa008c7cd81a11c86358c0eb8e0316b200b46d2814f1b7227b4041864b0156008c7608d6303ae25d4004811516ce240c0d08e43057639e43818bbd00aa395c294880700c500b68158ce703e221e45c28a69034e00b44e582a080c71e04534836480bf006c0048c0b1b4a053c6dc89ed0106192c055865d1d82248c03180091816248c80d801b1fb22a1c4ba8f5d0a0a3ebc6d2814f1b7227b4041864b0156045432e8ec1092e39e423f883d17463e6c7218e2f1e9229c440f805f1396008c250872f124a39f46f381b71c0635942bc81a716b201645c28fb7167602f40ca8d13029635ac361822c80c705ec6b181d70aba406c7ec8a8712ea14147d7870313da36e46d28bdf05c638bc7cd8e7d006a390c7018c2d0af22d6415080e1034e3edc0ba8b3b018203440d140559cfa406c7ae85051f5e27b46dc80090cba3b046d28035185a36f42bc8d350436079c0d38b59170a40ac0f8401b80c601540048c0b0e062a1c0a8801b18221cb2031cc0912ea2f7a01cc6c90fd62ecc14b8c0f007101565508da5029e36e44f680830c9602ac0048c0b0e062a1c0a8801b02f63b046b181d712ea3d742828faf0cba397c045886d1c5e2d4c7a48c4700aa00246058703150e054400d8c110376141c550810d150e0024381897510da022c5a98115177a24fc51581530ace397c0a880631822010c1ab894f09be0cb44028b7b055a200a031c36514963ebc7608da5029e36e44f680830c9605ec6b18f5d1e92311c0048aa10cba397c7178e7d006a30b403e80ab03ae249405b901b034e0efc0d58cb11f3603840ba902b03e1015673e8035185a24940f38ec1001219746d289ed1c5e36e473e8035185a2a8480d8703150e05445b381152056339c3a68183122206ac03e866d034e3e6c1df80e102ea07c200dcc11094a25d45b380090e062acc24b8e79107a2f0c045856700362e8c063401b9566022c2b38009107a30440dd8a8712ea2d9c08a8703174621b45ea8b53149635bc747801b129a077404387bf1c79006e14e85850359005608081828013304402a82451cbe304400d80090c3e302402a8015130e1c0c60581bb0c1218541778aa116ce0fc4045812f159e0ee46c0820b008230c414d819908b230fa02acaa100aa2d5404540559542304400d80090c3e092c605805516ce256459185ed142a221202acec11b4a053c71781f50b8a3d2435f8d630cce302c6088c09124601542ae901b0036002430f8fd9002a197c74a8db917f227b44c380b51f36156c721863d027240ac06d40559822006c004861f00ed00260048aa116aa022a016c7c7105e14a44388104804f078c01640099822092c004805518120024381802680ab174c281402780362a0c25a8027003608842b080151822302c17783f906ce0ee411e40278e362b144248e288013006c6048a7f1822092c3818c0b05560bbc15f8027002a01544c38f9b1fb227b4815897512160684550855d20363b046d2814f1c5e07d42e28f490d7e358c3338e951cfa225c0dd82e50176248c52e886d025e29a4721819b0ca6070431e86791b7204946bc82911a16014c0048131178e026472a811b09da037c3104055921639f47608da5029e38bc0fa86bf1ac63d246058c091246006c4a08bf9016a36e400a836713da40ac53f897516ce2a8480d85c50cce30441778e95038a2d2c7cd856703fe31f40d9819f0272050c108816d077e07c47608c1107723014238812c804f25d4550801b03be306471488491096112456583f2802b015400d89750b761a2c53f8f5d1e92304460582ef1d8236940a78c091c5e248c0dd81f50d7e17146b18667188e005430f811716de39947ec80771f36276c721866f049e02d4492806316ce25d42dd86010a3a2d045a58bb5159e30c200acc0b182230240dd89750036092c381850701120ce42b084f700ce005401340899b4a38bc0fa8e951822302c1778c09003639f444b8f5d1e923b040a786bf1ac6171433381bb0b761a2c4ba901b0aba019c337819b0ca624940448f491eba3b046d28e2f03ea3a546088c0b1812006c73e88970336194c492806720360aac48581bb0a0e1c0c0a786bf1ac6311c2e28667124612944a0849b025236e40d589ed037a40ac00f816d00fe3e6c10886ef077e05dc0f840899fb208ec7cd811104222d64815820c80c740ac4ba8d2316ce16ec80d855d154208fc0a98aaf1b5a27c406d40278476009c25d87a6804f174c031802707fa3b646d7406380c61f6c6d1407f954229fc5b3895912ea13643648a6d03162ecc43c8043034a110c03f804680cf006c6058c110376) (ReplayFast.packedGroup 6 0x74c30e824b05de0aac17282cd003e0da43ef81131c4e0b241468241015a0204083401f801202342a08c0d1816001460880090c3a022c2ae901b1d8236940a78e7d01ae38bc0fa83cd1232358c74a88971812066c329804f1eba36f47218023011a0dc47ec8b5906de02244f68db900be00c40d38b85018234d44c0850512463ebc0438f9b1e92038400f8137032a05bc10190410212081c1d6902b09c902360048c0d18160014608861d03a6022c7218e7d1b4a38bc0fa8e95112e3b04604819b0ca6053c06b83cd1232358c0278f5d1b7a008c282855d20361c0c4918faf2056025427c84fb011236fc6dc8fd913da017c5ac80310f26069c5c28c79011a3e6c0708fb71676247c8208109040e0eb427281951e92030a04ac0091812155c6068c0b000a304430e902b03a62d9c045824b07e20aac16682e512ea15242e481730ad215bc70d81cf060a12c404a832d0fce256c57483df074502562ae8c0d181600147608da5029e39f406b8e2f03ea0f3448c8d631d2a225c604819b0ca6013c7ae8dbd1c86008c80d8f9b0542069c1df87930012304430e89750a0a0fc415581d30a0e0bbc4918faf011236e44f68a8700be3d24070801f1f6e05d43768c790196247c8208109040e0eb427281951fb2123c5bd8cf5102e065c0f2821e811b36940fa88970336194c69a8a8713da3f642ae901b1e92007c10c8fb71676247c8208109040e0eb404d80a28117002438f40899822092c6a48178810f092c53683fb1a05020e03e8b8912ee298a020c677008101f60048079176101de2da8b6a80cf30343e385b5176230a40c0844c80130024606406396ce378a020c77d0e8d008e7d785050082197c0f7400980c6302c55080090e1e008c5b3897514fe25646f8835f012a05c46048aaf088e0d9c00389af07ae30e419d88690122310422940638046002460580070b75017e74a8c091c5e248c31e40238012001460540159822095407282b880132d9c00480230dbe005460481b116d62d5455a4017981200cc0aa86770d4100560118009154200544ed897d12ae28fc0c98acb16ce2a845a5401596ce302c02f80151822008c17b8975002e014c0dd80bb00122a8436f8bcb14fe256458f81d919ca33240cc8b1916222c4c3848c3f018a05fc113822b0aea0f0c07787bd055e202c34289af136e059c370810280bf302c60881bb1542008c00486df179600542dd8b6712ea29fc4ac8d2309b207646728ddf19ce2264361823f02a602445578ad115aa2dbc56081c70d6501563e38b5516ce240c61b8aef0d861af4405843d0066055467440419eba079c7a4892480633d7469a821a8047008c4ba8bde8047008c60580151812002460881bb00be0fc455081150e0625d4097886d011600c423f80410f122d4c56e8ae314d21f8c18888e319d9008e60480551f36008c0048aa1203636940a78e2f03ea192c05585051f5e005432e8ec1021a3d2464684a11816248c02f8fd91cfa24646b186671c062d6481581f1170a390c0d3824f03fe055c616405f98220bdc30f80ed17e20fdc6e6825313dd015e41d81ae80ab25d4018cbb3001229b43648aa1022a1c0c00a8c1116ce2a1c086808b194607545a980ed002e302c2c1854505da3632011cc11002a008c605897518120bdc1f88c190ace17b41dc8030804740ac0048015092e2f0c5d18c0b12ea3b0460489231b4a38bc0fa814f0c96390c12781db1ac630440dd8f9b107a2a842ae901b015604542828faf0cba3d740eb8b67150e30640b58e031e92159c5a98e7d188e160c0ab805f185a363c0d383bf0f2607ec30f80ed01d60fdc4618bf080372a845e58b6702a2008c00d8ce6805b38bc4f68db91d82369473e857880472a845e58b6712b205440ec8ce7051628b40af401b9416060a00acaa100362a0c0048bcb022a1c0c5b389750116054443687d119ce2d4c00a401b803625d45ef401b93da36e4004865d1d823694717801b185a39f401a401b805a197c6088055205627b46dc8da5029e020c3258e2f004602ac7608d6307b2006c30f8fd90a0a3ebc02780571f36380c03182011b1e069c5c28413041e2cec7db8d331e9204e202bcc110036187c3818a6d194500b60168c1100aa40ac76089ed1b7236940a780830c9638bc0118d630036187c7ec83f10a0a3ebc0558703001219747ae81d712ea2a1c09781d50082082c7a48f9b1cfa119c7018035030630b461582a1124a069c699824280ab304400d861f005a302402a8ab300ad018e6048c0b1246390c71789ed1b72369473e857880ab0154605402d9542397c6088ec10036187c01689ed1b7236940a780830c9638bc01180ab1ac60f64604855d20363f642828faf0e0625d45438c0b03aa248c7218f491f36272c33381ff1cfa380c0d3857916b22e1409c814301823edc0538b3b04120e12016cc110036187c76089ed1b7236940a780830c960024069802d1c5e008c6b184971f36390c6048c0b1246272c0db81a70a0a3ebc05583d9009e380c7ec8b850826406c7a48e7d0af204e40a18fb716760344815810e80bf27c46b582250d860bf200dcaa11cbe006a016cbd513ce017a00dcaa1182200b400d85d31071006e00d802d1812015e0048bc3092e304460581bb07e21c0c5b38a87025e1d3402b814c808b1f1c4818703027a04fc33b877d04c2))) (q (q (ReplayFast.packedGroup 6 0x163c19d8467086d005e604867711290006604890305de00240e9800300821df40b086bd002e1fcc3fb8589087a30fc56280f30002065c7054033974627743cf896110962b12012c00304960c7c004800f181a256453f803512061f1c60587df16aa0bbc3818b67154225d407183531caa066452d89af0066009436b40358012003c60487df181500c60018009023216e446e402792120682007c009004e1504007402d98161a2c003821d03da0aaa007c031005a1c0c125800e806300240138541181200b600481c916ce092c013800314fe256460685bb12ea348c299868b09b2302c10e82ef000e0894160832303d606647408093055e16c2013c03116aa009c60687c71206092c001831f154216ec0d8815501c6395414e86c30d9e303403e8ae6804f092c01680268063092c6048027005b000c53f800916ce25644c089a30d160c7c550853b18160bbc08e8352804f092c00481c900060c7c6068aa10b7625d43458d2318160bbc003835301c619bc16081270afe07ac740401f82aa063200ac0090c3a002400a81d31815005660680150e0629b45db8003138a00241a3801f004d00560018987000627140048a6d068e30240e4801f002a3034110824b00920fe4604800901e603c40838b8b039e06e2010c70300062a0c0048b330389007e0048339019100565368003138a1c0c6828c09094a000c4e2800914da0d1c3818c0d181601fc005c90b11e20aaa002c1d31b21000e6058c0d000a304400180090e3d000e60680031816001406740038006007c60687c71206002460580051822074c30e800b05ee005446e80e9020e0d040108c370d8600b45aa8aa1006100b6606800918160014608861d00160bdc0e9801511ba03a40838341003e0084001802c806300440b28017073d00b660687c712062d54550801112ea01540b04021981630340028c1105ee00240e9861d002a23740748107115a0fc46a485ed015e00840b98dc904f21744058802d0a9605642a9400b981a007c5aa800b07e2240c55081a1022a011401a4011954230343e38c3713762bbc3618800801730340048c0b000a304430e83f10bda1bec11b82ef03a61c0c001801f0f8e2d541c58aef06762c640078571002203fc0048369053e39fc097800b0535003e60680090c3a0fc42f686fb046e26ec3e38b5515de2c5c2c2838b0676240c4ba8a8716ce003c367852b0062150402d4031962e0934405400f981a240c004807900cd000e6068c0b000a30441258c0d1816001400780310012304430e8341003e155c05d82f71b9a074c173802d186e1b0c1888259115a07b40f083f10f8e2d54550838b15de0cec58c880b000600e40a3853b0d3e0644766845d0b9a25541c384b1059e17a40478c1e807330346058005001e00c40048c110c3a0d0400f855701760bdc6e681d305ce00b461b83f10a92011c2b4856f0bd20c142588954805b0fc40048c0b181a001460881d30c3a35242f680af004205cc0508e1b0ad20562007cc0b181a00140078c110495003e606801f001e2a843818903150e2d9c67f81511132015c0164035981a240c5b38cff005a226402b402d8e062a1c0a88903034201dc4a98de30352057c5348878801f302c6068005003e0fc40048c110c3a17b417789e303e6003c01a8147055211040cc800906d22a1c1b887c70a8216d42de8079010600b201acc0d0012302c0028c110c3a0fc42f686fb046e008c00f402d887a239a011c7030f8e240c0048c110c3a2d544dd838b15de0cec58b803d0b0a12ec1b288791719007e2f68c0b181a0014608824b1816002460680051822187400f8023026a30243ef8ab9006213ec27c8c3b0aae044c1f880bb03a60b9c01a80392056157480d8fd91d8236940a78e7d01ae38bc0fa83cd1232358c4918bf902ae1c2c0278faf0a0a3e6c7018b590f263d240ff81a7170a31e405283ad01460424820891f16763edc11a8e43005900e66068005001230440e98bc30e062d9c5438038806b00241b484970b861734213842313820e8a018c00909f613e4608861d009a39ba011c009181a302c0028c110e3e0024011854100123034605800518221874011836f06ea0de40e98c0916ce0fc44c0801f07fe00c4456890b024605e415682f7017614ec71e8685015e22bc0cb8ecb012d00c60048c0d1816001460881d30c3a0dd41b783790e062a1c5518bc30071008e6068c0b000a30441258009181230346058005182218741f8801f0df6011c27c84fb001230246068c0b000a304430e902b0aba3b046d2814f1cfa035c71781f51232358c1e680cd02f227b46dc803512462fe43858f5d1b7a008c80d8aa103a62d9c38180311f360a840d383bf0f262a1c0a885051f5e045402e81a102463d244928d6500b23edc0ba8c79014a0eb405181092082247c59d8fd91b7d01765438cff181a242c48482c105ea3574090805d0e9a1f146a28889177a2bbc10a8dd4806333fc6068a8702a222643648030808f302c6068005001230440e9861d05ce155c5b38aa101760fc41ff85490b9215a42b785cd183e2f0c0048c0b181a001460881d30c3a1c0c543803911ba131c0958b628073303441e8e8f02d2054417a8cf3024500c601c89770d1228ac4d387810ef616140238ce70f8a084c5e48bbd19be175200fcc090012302c60680051822) (ReplayFast.packedGroup 5 0x92c002800f00a615c40e982f100020e7c71381b503d6002a00acc090f8e2d541cf80170399003660680010e06000c5418027181a006c001400b8012302c2b881d316ba092c1b481d117020ff4006809d072e108447c40018496002400884fb09f2003c1b48c0d0a8614ac2998c0b05de002c60487c700022d741cf8589144e070c0218239153207445c083cf07fa0272000c00918160bbc00885430a6614ac00783690002006400e83d500462ada000c0151f36002c6048e2d1b4a27b47218e951b7208cc6058c0d0172003c0088ab90012150c38182ef04961f1c5aa81b100062a0c000836909f213ec295801f1e9207fc7ec814f1cfa035c06e891902660f64027815b2056157480d8d2503fa01bc5ac8793004a3b0408c80850b1e20e2012cf491fb2000c5418c0d004e40ac00a8f9b001219e411a816d170a31e401c8fd90aba00547cd8e7d00062f045e38bbb014a0e14051810901ee1bbc06c8a1508b614a2011c02b1531007e6048b550f8e12946df80070fee00f403686928017302c1778011001214cc2a1824b09f613e400783691c4e002c5ae867f005e0e7c23783fd03d602741e78e808017003c0048e2718160bbc1dc80110e062ae4022800315063034605800b05de003c1dc80091c4e00442a187030a6614ac1258e9509f62ae41b4901b0efa06cc0be801f004a00cc71787c716aa00b433b80410eea0ad418880b3006a209c41984a7187e01440cc810707fa1a6c0348023158a217c23540339fb2000c0048e2718160bbc1dc84711c86047c4f68c0d1b4a36e403d814f1cfa035c06e891902660f647a48667002a3e6c0ff806f0efa04fc09d813d1506248c1258e952056157431a823502da0efc3c980331cfa27b46d28db91d2a302c7a480031506002471382ef077200547cd8bc10076000c5e085f1049600241b484a507f205146aa803f175500ee7ec8b8518f202941c280a30212410448f816f180a25144ba8ec1142a07a2019cb8518f200cc052838501460424820891f02de30141a985ed0d0e00ec7604045808a0044004852b001e0092022c0031506002401c8003142a2c8a01ec00318da2c5c36b403981c60d4c72a8a5b0dad00d600187f3158900ce0018e29109200ca012c00906d212940a28d55007e041a00fc77d00061af436e80708023003c00f8003181a009436f800906d22a8460581d30ae21f7c17b8549073e30240d8855912061f1c44e8b6b155e005c5c789570d5a00445688062803f000c60680250dbe00240078369002a2a0c3818c0b03a615c43ef8549154230240d8855912061f1c44e8b6b003e2abc5c7895700221d2c048828b07e2)) (q (ReplayFast.packedGroup 4 0xda430184f909f600340008005801200540018eaf001e302c00980530ae2155c3878011055e0da40148b8f0f4e0bfc00280fc802b37c46044013829204ec0a0870f0006058c030800315061b5a008c9df04e1003e00780110006002430e80290e1e004c3ff8b3f155e29fc3a740138012187460580030c3600a42ab870f11e20da41d3885300c2210c5c787a7097625645b380128023003c0048c0b037e1c3c478842b00221b24536815d04620082008c0091816003c3ef84fb09f22ae400381bf08560004014801100122cdc59a8b3f0ffe009c2ab870f06d2000c5418a8d009617f41f88171001a29a45a884e30f5a30c419d8199073600dc3ee826305520d740c289570dd601946118cf8802300240078e27181606fc3878075059210ac3ef80070052214c4218b8f0e1e23c41d384930a4e002427d84f91572003c2ab836900062a0c1f881711aaa0a6c008833b01220a9c18d82630ce2027c40587ad165630c40cc827f00e5004e53f8e0d03950046293839b00d60eec01b858d04c6027c57f400f9be23022006c3f901cd002e0098c0a8003002430e800900021c7a002c4bb1aa90006004801109f213ec0068b5d000600045e58ab9001e303412582f115f62c1c60581d311ba0af42978015181a004400484f909f600345ae8c0b0062) (ReplayFast.packedGroup 1 0xc0d001600046058c11000a000c00385ba800b00140008c10800b0024006861d0c360012006c00f1816004c00a80090aae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a00800900000004000a00000000008004000a020000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a00800900000004000a00000000008004000a020000090000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800900000004000a00000000008004000a020000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 77, 85, 87, 102, 115, 157, 159, 174, 204, 207, 219, 229, 231, 235, 250] 0x40008a00800900000004000a00000000008004000a020000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

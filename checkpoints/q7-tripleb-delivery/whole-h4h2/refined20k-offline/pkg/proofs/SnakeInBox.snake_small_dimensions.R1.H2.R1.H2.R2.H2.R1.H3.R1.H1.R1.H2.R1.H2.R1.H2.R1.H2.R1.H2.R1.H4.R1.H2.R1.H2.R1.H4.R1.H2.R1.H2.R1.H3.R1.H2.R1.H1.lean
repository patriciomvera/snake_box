import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1a432825) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3746688d)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722c454889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc54831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744d81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c31847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ae324638c3)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a432829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc778df)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e61d439853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd219c32863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21a433849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2844e81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1021c43786d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1be35c6789f)) (.fork (leaf 0x16228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1be2844f897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0x18622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x4e01c)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10a163) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4b817) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x102145) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a433865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x102a03) (leaf 0x12a824))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b234464889)) (.fork (leaf 0x10716f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc53897) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12b826))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4768bd)) (.fork (leaf 0x17e2bc5588f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c428831) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722dc53837) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0xde19c2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722d452895) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac2582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be27c4d897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219422825) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2744d895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x14224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xde1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f87d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x102159) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61dc39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10615d) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2e45b837) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10d1c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0x18624c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x5a034)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da39452865)) (.fork (leaf 0x110197) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x105145) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14620c11803)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d236464889)) (.fork (leaf 0x10a16f) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c48821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646a859)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1ac3184b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235469895)) (.fork (leaf 0x12622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xe618c29833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722d44c839)) (.fork (leaf 0xde1a433863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x1da1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1161a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1121df)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc4b837) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11219b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x122814))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d452895) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346284d)) (.fork (leaf 0x10a175) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b44682d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce324638c3)) (.fork (leaf 0x10716d) (leaf 0x120890))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc51833) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21c434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10914b) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10215d) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21a433829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43d83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110a1f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021c437869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x112a23)) (.fork (leaf 0x1622b45288d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xda19416825)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61b43582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10c163) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ca1d436865) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e63ac71863)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be3646b857)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c457831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x17a2744d81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x10f18d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14227c4d897) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b2354698c5)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x2023e440879)) (.fork (leaf 0x16e29c4b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4e891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101df)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f19b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x73066)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0x102175) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234467891)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232462889)) (.fork (leaf 0x10116f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xde1a433827) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4c821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0x130830))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f879) (leaf 0x12c828))) (.fork (.fork (leaf 0x109159) (leaf 0x2023c470881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61dc39833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac33863)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be344678c7)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10c15d) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5388f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c437831) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3786b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462895)) (.fork (leaf 0x18628c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6d05a)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x111197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x109145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c63857)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x18620c21803)) (.fork (leaf 0x10e1b1) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d21a433865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744681d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d86d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1622bc5582f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c16f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x132834))) (.fork (.fork (leaf 0xce19431823) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xde19c31847) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844f821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b435863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0x107163) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3446784f)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e324638c3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1141df)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11519b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2944682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x114a27)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a3144684d)) (.fork (leaf 0x10c175) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32045ce8c828b9f15d467e82ba8b7f33ec15dcd01057516ee6d3877b1b510fa61f48b788b7326ac4d98b868ae315c464a447988f23f4a2dac4791fa115d62ba8d1c8a03140466044e989d2333a2d9c89b138625f22d6cb750be2167e5ba88030f8d165625a84a7170916461c7889b130916266fc88071bf516163c481c9034615ee0f9819c8af338d412c8e3289cb381c6fc8bc91bf50dde761893d1d890c8e1da84e503450bf61be8bd106ed0b8e389871903310b2611c822884d7077c0ee819484cf1c8c38e8198845f234c5498910817f099c2bc832305fa09ec6ab82e3045e33a405f8cf105920944682422f859209441358d091a3e08bc69c457984c63602133cd931b2215e41338d828af309ec6a982fb06420b6e1318d7e84f70b6c2bc85751a3e09ec1358d0a8af334d42ba8d1b1a2515d613d8d07057733a413ec26119d909ee13080bf19e5098615d85750af209ec13e857104c115e62808cc28aeb13a4668457199221704649452f9c8207ec72145299cfe07cc740451b9d1a235c747450f9e860ecc7a045079f4a2a6c7d342c39fde08447f842a39fee08547fc426b817e33dc15184e904d6335205fc2c30a0e140405f450789d2334a280ccbd16ea17d465f44fd9ce60a8473844ed96ea2c0c36b87c289d3332c04f8ccc89cb225448844dd937e26e45c344d9900620041da44cf8f922dd2266c5f1136e12fa263c8d3098b2a4c54444c196ea2c143e244559f1211547c544bf92f630dc4c144b38942204c1f644a38f822dd2071c76701c61daa250c81710360ed2152c32d0549127e5428c19151902161a280850695127607080e70ed1124e5bb854106f512365088b78891726c44db81a28907094c0ad83d888f33f345838fce88db36b46e144659f72080c7dd4463978a08a222cc1a308af22544c244539dce3bea219cf4d04023d3a210cab1151d103e7ec840e883f2ddc19783768807100c7f1440f88063f820f0c1e116ea20043fd437986f22dda205ca89187e2a1a204c909185e241a201cfdd040e3f7a1fbcb4716c50fce5ec837887e31fec61187f287df0ddc5bb43ed926e24e45c343eb86f62dda1f4c89b160228421f1c43f179e11021ecc231178e08aa1ebc81107690eee423884d170d0ed649d893503450e9e2d1893b12190e7e4d0839e8747047c4c0839f934a068a1c0c0f501ee067208fc97d023e26021b6cfff201d0dae1478e5a86d30a3c72c4365851e395a19ec28f1ca90c8e12f8d728643097c6b8430f84be35ba180c25f1ad90bf61378d6485f709bc6b142f984de358217bc26f1abd0b8e1388d4685b709c46a242d584e2350a168c2711a810b261178d3685470a8c67242c38546338a15dc2a319c10ae61518cde817f02fc662427b84f632d2157c27b196509f613e8ca684cb09f46524261992e09841328c88855b0984642414196da0502155c96316ee0e841bb42a78ee22fec3b742a586620652147ce4f039e3942138cd3b035a34f2137cd590de2356a133cd49176a352a131cd7502d635da12fcd6703e235a2128cd271a4a33ec5d78cfc845f08bc6908d12845f0a9415382a319ce09ac66c828f199209ec65d827104be098c133826f04a208bc806900b189508be1178c5884a30944633426f84de31c2133c26718fd098e1318c8e84bf097c64f427184e232b2153cce919f10a96151826b017e34346878cfb19fa33a467a8ce519ae331465e8ba5197d09861308c73035231d2130c26118ed0a8e66d81ef19b909ae05f828f198d02fe15182a504d609941308c991936324c6438c89190631dc05f8c74854b09f465442a384f632da147c28f04fa09c4655428f84f632e213ecca103ce328a13dccaf035632c2138c25f04d6327212fc26304be3232131c26704c631f2133c26f04ce31ba137c26f04e2402c8048c4884e308bc62b426f84a23192135c25f04ca322a12fc26304be31ea131c26704c631b2133c26704d640248038c4684d708bc62a426784a2318a132c25f04c231e212fc26304be31aa131c26304ca401c8028c4484cb08bc629426384a23182130c25f18d20984131900320023102131c22f189d09861288c5c84bf097c13090052006310a130c22f18a1097e62f825196da316a117cb69189908560048bef001508460048bed0015081e0048beb0015080e0048be9001508060048bdf001507ee0048bcb001507ce0028b97000d07c60028b95000d07be0028b93000d079e0028b91000d073e0008b8f000506b60008b8d000506ae0008b8b000506a60008b890005068e5b78b6b170506765b68b69170106665b58b6f16fd06565b48b6d16f9064e5b0800a82c32d5c0054155967a002a0a8cb3b00150536561800a825b279400541239196001a090c8c9000d047e4628006823b22fc003411b90e6002a08bc705000d0456381800681ff1bfc00340e78df6001a072c6f9000d038e37a800681c31bcc00340dd8c46001a06dc61d000d033630d8006818f185c00340c38c2a001a060c5cf000d02fe2c280028163001c2bd80048157001c2bc80048147000c2ba80008143000c2b88000812b14a4004408d85760012042c2ad000901f613d800080ef05540024075829a0012033c12300010176090800080b7047c0004059823a0002029c11b0001011e0558004805701dc000402780ce0012010c02b0001) (q (ReplayFast.packedGroup 6 0x11c02c807502820254046880302890d8e28c850b0d6505160a281a306ce26c41b146fb9ba2376211bc73300bb2ddc1c683870df60e741f7869b0d662c9c14f8519068a0d3c01586ff00b6017421e8439012a12d42538595046e1bca350c7330e561ccc181c6a116ee0e2c4e186fb073a0fbc34d83030d662dd45938b231632146433b88010d511cae3a78b750d422ddc1c589c30d9e0e741f783030eaa2c9c591872b0ea51d5635986a7034622544c289b1069e142a3a9c5190ced1cce3818b770716270c39987398d0e2de2399c7390e651a9e06686a68e7302c439c875195621d3e5bb81f116ea08e42f382290e4a1a3437180e316520aec3a4c5c1013e14641d0873b81de02141c047398e061d3c3a481938766270c2ba86b30e721cec2738b4703262dd457b86ad0d5e281c50487f71006068c355811f125a17ac2de81988e9f1c0c2ba87490e66127655881f10a320ecc5ba8801093a1d363648252893b1b8c15d809f0cea02143a5838101de1704071849d04ce17ac260474b940e176a3a4c5750e0a1d0c38187050aea1cbc399474387ee1c0c39dcb770716270c35984e716ea1ce4356872b0fed1ce63468b748e6f3c4c2458f148e672ddc3008b78819b037406689808e5f07c455886e30e5e027c15d8b748e5f14640428675124e170407783808e57201435443f7955a0fda38ccb750da6211c267470d930a036c4be46018716270c347860101b616ca2edc88f0bb515d62ba870596ee0e822bac5d9138615d4381cb0516e915d659486b30aea2dd237fc2d905a6065237dcb2916ee1acc34d86f987de0e9237ac1d303aa0652379c24904551b960ad822a8dc33cd44e18f368db3397444e8e5e8d9f270c22c46c982b608e411543e996f227cc54986d507d108de11e823717091ad636485ce8d672bc461f8aee8d632fd448746af89b20ed4353c6a70fed1ab604f86a70696068c22bc9b108ad1aae44a811d13091aa640187ff03460c8c44a8a97152226144d48b868d4f17c406389808cf3200433c46a58bea17cc06746a39e163c7a350c30b06220fba34fc23909051a7640181a28d370b64169826a8d332ddc2ec8bd306f11a5e6ec8dec8d2b168c349ca990d23242c612890c8d1f0ed40d18897045d15d60eb85750d1a11641cf8c01130622540d185ff900617fc3fb4575980e2b240f0845881ff123407f85748d1b1b8c345c8010ff11a2608b80e50ff11a1e549868591361a0e48480c1122111661d1839f0be21162340c89b162225f233fc5a5153e242233ec7250591078637181e08cf72c442d946798dce1fe233bc439068a1bc404f83f08ceb0a844cd834482f305dc0bc82a48ce705940ca45bf96f215d42df88970daa068a338cb0113e62bb2337c9f913f60662336cf691ef50da67ae8f3906d119ae78b8f288ccb3bbc78146619d923b7a306ce9f1d651826304860c8cb737fc70946599baa37a232bcd871b3d194e6c38d988b0b1e040e085848ca3213410889bf15422c3c5ad4367876e0d9a190c26106410ab61308d17055a141c69646158c2a11e2327c6150c3119367c28f968c8f3e147ca46459ec63dca321cf3109d119067878f248c773c3c79146359d7e3b52319cec11da918c67608ed68c570d9475546299c3e0be2313cdf71c1518966fa8e0a8c4737dc70640bf817e36ea30ec0bf1b710c8668b860684c30c841308cee864333ac68142fb9fca0a8a16dcfe51fd509ee13d8da2855f09ec6d040bf84f602fc6d2427d855e362a13dc61d05b60c8417d827d04f6355230ec2af1b1d186e1578d8c85473fa415144039fb6100a23ccfcb08f118667e484788b6b3f1c2da46179f8a16d230acfa108c9143e7ce85708a033e6c28044e99e7e13a21b5cf3d06d510ce79d84330a1e3d1a219c4331ea50d967368364867b39a419e430f9cce0c3a306ce6306010be671882f885ef38bc17b42d19c5a0b42304ce290571181e69582ac8a0f34541b6cceb19fd099664182648587320413242a386da0a8c1618ff485470a8c7fe436d86da141c1618ff28a0f0a8c7fd446588ca3edc2838fac88cb11947e045718ae23ed42838faa8ae311947df45018a023ecc2838fa88a0311947de44e989d2143c7a544e988663d5a1b5c36b0a1e3d221b5c4331ea90da61b4850f1e890da62198f5086cb0d941b484fd1cf90da62948e8a86cb146c74c433d867a0d9427e8e7a86cb14a4744433d8a363a5a187c30f067a13f473c433d8a523a1a187c51b1d290c06180830f09fa39da187c5291d090c0628d8e9285f30dac17c85791c7d0be62978e4c85ef0da417b85791c790bde2978e4a85a30d9416885791c750b462978e4885730cf415c85791c710ae62978e46855f0abc187827d1aa20be2157c2631af90ab6156830105ee0b446a742ad84c635ea132c2b909d214041578265055a15c2301c6d916e9180658085908bfb2ddc2fdc3330bf30e8417e45f784222d045ad43f7842a0fda0f0c1d703c117be1a58bcf0699179e1148bbf0459178e3e38b748bbb1f145ba45db839e221a1bfc37f16ed17661be8b7682831bc40a040cf819e2dc22ebc1a90059173e0d686c68b7f285c5bc457594322de216ac7c316e90aee40083f084fb0b5413e8d2f04a234c46898d17057509f62ba85bf0b9e15d4674827d1a0633ac15c84e90a020abc1328571055a) (ReplayFast.packedGroup 6 0x283a519c863059128be2e08794921b145c4b74845921a244241fc8451b4e20e441f8a2b9b062f046d44a1587162852514cbdb1321252e588894a94330b5c50c4a2790fa284a512caf318722bb2511c9f3144523164f988c4921b2fcc4864a239526127a510cf1d086527b607a89ec943f37646f986fa943b2a6c54c81889433235c4604a178c061cf6121803d0e7a060a50ac9c313c9251e74d89468f6f0e3c3db4a1396ee28461d088a2941f19cc24a8488941b2a7c49949fb960219bc57649f991ee18ea33fc9c10cfd275643a89d493d70b7c4f5499b91a6266a4f8c2a5012927be2a08b76928f3abc1bb894693db024c07749eb85ba279e13582c893cb1c3442d8984937b26f417d49d79052194a4eacebb13a73b444dd499186720cec4c849d191c2177222ecf8908ba3e2a4e6cb770a821f924e5c88d06c927164468846937b23c416d49bb91c63bda422c84511cd20e641c88e6935f36cc4724913855a244a4d5c9a116ed1ad638486b493530b340ae88ca9027204c0d1448d96f22a4c44d848c93430cbc29e898c933b03744c347e18fc22dda4cdc9f30fb921760c2885d131126464318228931b17e45bb49898486128a480cec31d8a117c48049799c3622424bbcb770a8e25d61d082a505f925c66d888e492df0a9444c462793e6189a4b6cb050f4a2bb23f0c2c10fc1258e3bb8b7692bb23d432c49578a0216d447749539d9a23b4779495191ea376c6f643f387e62dda489c5e30bba090c489494b91362a4c4a544a189420f5a06dc38b15262c4433d85910bd6228406d494d96f2226c5498b110919252e36a8a1a928f1834330493f92822f6449f494595f21aca4a0c9c906f124fe4e483ea896717cc2594937938224ce44d8908924b2a4c4698a8e92471e043c481a2923b2474490c5f316e92476381847b08ee0aac24985b316f1246e15283ee923321f43bb49178f2e2c9c359491593822042489c603031124064a181a28de708d437948ff8c2e23ba47dc8c916ed124e5bb83a109251986442866091ef2214229482999d220a247ac8bd08d91f0645e87c111e7372c6f148f1917e100a477c8bf081d23b64428ee291cf22f46e448e5917a371a471c8851dc910863908a93169a27cc46984208967270434043d789660f5c1f648e190021a72465c0350f6123261d0841e90f71b4443d48c5960621ba460ca9313e62a12432c8651d5d22fe7ea85191fad22f66de87991b7d22be4308f808ce705b433948ad8cb61822451cb7706fe2f542ec489799d2225a450c8d911b6066244cc19501360d1244bc8291a25224e1688e031c2d0b4642682d08c1321343044891909a0bda446c84d0c511ec602485d68df7381c27285890df5036e06d897712ea216a22fcec312923b1222ec45f08ba1ec2445c7a10f4a0662426ce250486388a41cc84d107222264438d9c907320e46da48879b4e36a45e18d94910b3b6c43e8ed891032dd458182d490ff08e4231c463045521f61998b768c4f2c0418746238c4e188c6fc8dfb1be22f246f2487b96f22c0c246430f95da308c57a42d185a20c3a422c8451b69213641c8db686cb213436c83651d5921de4268ea890eb2134753424396ea21441218b7088b71c8433e44559f123e2c22a845a90e71ef432b487191362a4c48443df87be0f840ca486f8f3e2bb2276cb750be6212c27648699e5a207a429c959160a1e5c3d146b58dbe1ad2251cb7509460b5233fc89b0cfd206e42988208867206c795843290cb3b0c5eb8ec48cd719ac1b4486382c6059c0ca44a3983a128a272ce0909ca37946f6445b88b62e12430c8171edd1ec63d881e703391e9e5bc81990cde1e9a42ec1870c07180c5bc485b92221a0c09081a290af03d404980ec8c2b0b0c30a48538dc2190a1b4c7bf0dc20da2280c2c30a0110ce37084328f7b1ef430d46098db21822187c6d9061d213636c833c908f1b6431548458f7a0aba41fc7bd04f920e63de827a90531ef4128c26504a12096161864e90470b0c28748218f7e191240fc6e106d5206e3df8f5e902f1efc7b048158306009c0c4481183322024447897c901b08e40b481829013257c4b081988ffb17d45ba47ef858e0b340ca47eb82c60b2217ec2fd16ed1fa646888d503311e663cc8b748fcb2ddc16587e187160fce1f983ea8fbb2a4c54647c18f7a187630e87c10f9f06ec6ca47c1855e02fa3dfcf5914163d6a3decd4916f2180c6a542c395623ec2132c2650e662dc42d382c28f6f27245b847b38be226dc4bd47b194be29740d147a7912212322dfcb79034616fc44b812312211e8e59486b2899f2dd440086d5099d17de54b85f68f2b00d42eb477b96ee0b5c3bbc39d07dd1d7e21c8441052e01de03b819c8ebb0ed40d1889712211d5659386788ea71ac4488409596ee0254190c5d907410ab65ba85dd181a178a128c32104a20ab23a7c03d0b4a033a39cc2e905d6060a399c2c3007a0992350cea31d6d147653f8a7915d906ee6d381bb1b5112ee78983611e290256381809506ce0254010cbc516ee075c11c822b0d6614741d083ef00421bd403e81f716520d121b3c239046f08b412741459ed63df204ac70316ee0e2c4e187390e662ddc11b82390bce08a43508059955612ec5ba838700b21a344008b29073a0a7c3a940598d9e0e7414f8363068a0d3c21c84430cee))) (q (q (ReplayFast.packedGroup 6 0x5e2091c123146a2de2091cb7916ee21fc0b18a3b160a02544ac8a93113628541528698812b2934091823916ee1e5c0aa88d3091a1c9422d8a3709de244c04a448d9562234c39c8b77024611760b489f1148505562788a2882472934793879710f6123438e872310122c143598b231c1e365436b88970e4a13344bc83771d5e1c6431a894d1ef214744298eff0bee1c3c6c181551dd608e42318de511a616245bc8f6507d2180c4f98a93113619c474d89d50e9e2d043c289b91036048c4a888930d42295c4a988691e0e22bc326845d0cca251c45687a79b9e2572246c8d31562123439cc40b15262de20aacd9502a912365bb87e50e720ccc5278a6d091a0fcc3d34a4f96ee1ce43cb8a4916f11e9e5bc83e9149d1ce65bb83a107de12365bc8ab113e620a424689248c072de45498b0311a62ac411c8b77071629ec38787250e46116c1f987390c06014c3d381ab0fdd29ee4e6840a8cdb27e43364a4f9386226c582867b13ca17ac5274a598cde0e9c0cc4a4f91aa293c3f44a579dd6291c3508eeb0d46294c52c873690e727b443988568cdb206c336494d960a202448b466d8d46191c434885d115e29cc52b445d944205143368a5d0cd6117453c466d929a297430a89bd123a3d943364a798c2a24744de4a5d9f262972539cf9114b925367b68f7c923b3e644ab485d9f32294230acf990c291e1647b8a54829b05344d5894c829b2de44a68b71029a16e64ce85fd09db12cc5ba414d829a29c21efc96112d905e614f839d121905365bb8b75129a0b2c5b88541127e0aac2f98b05023e26045bc83a10a82253416582ab16e20bf40bc833114962c143cb86b3164614742f98ab10c4e2d0448e83e108de0f7c0a6879709d9053652d803513f621740a689230f161e142dc491d96e22474507894c94e32ac44cd4a5b96ee26a44bb44ed96e213b24a6c94d16e9275e5bb839d123525365bc89f316e22de458184b30be627044a689610da22284517887081ff1a0c07f487384b2275a22ecf8d1e263c5425d89b708b91b5e36b887290f72de45388a5b0b7f1e5c4f986270b7e258443d4a71949a29be4ce874c94bb3e644114a5b949a1a7a52ccf0708be254a52bc9d1137919b63368f8e94ab3c2c3204a539e163c823e0c7c10c4929467e1882493a33f0c47f45bf8142274207fc0ff0b7d293e33783a6949b10845bc4a4b96ee0b7435a49d59d363abc1bb89d494930cbc1998670946b1e7c5a68a34948f3a8c522ca171435290e5bb853911f5275e2e089d690e721cc520c4dd1b051ef66ca87bc9437274c50d8a3f90ca3ada517c59b122921ce4398971135e221c0aa49d780a21d9a3dec7bd1b3a26bc26e8d8313ad286e76989ba942f21dc75e4a0d90ea058241fc83f1bb9225e41f8dde8f8320fc3e04873912e21ca4fdc2cd145d27c65ea89ea8d6b1ad45bb49d1814627ea4cec54716ed23165a688c48e331c64707899d137f377c4e58979099920a655884c68f7b20a43de412d9bca1624096499d8f8224ce6ef862292272de45728adf12c2257c43dcab104ce2492276c4ed16f11d3e07f89e4891b0b2c44d8471090e29d45368a7d16ea2c443a7848d0e9e090c5ba8b11059611c42438a6d14fa150c49d893510f61d3c1218b7516220b2c44d8471090e11ec24082df05ba29d45368a7f14fa150c5a6822908c608ac3cc826b04b2045c4998b75126a24ec2a1824311c208ac12c82290f3229b453e81ef0be2244c2ee8603142e205420489c3128a14645938ad10ebe204c04a49458d66289a499c3b50eaa252c08a8a5f01ca1a241f182a715a204ec4f8487b96e219fc49b85f3107a169c0c18603107308a43cc89d0891b1a444228b71142e1232409c05b05491d3e5ba82cb113611c42438a6d14fa150c5a681170e9e1f8e5ba8b4d168e2d04243854309421f8c5ba8b1105921e642d684cf07691f8e5b8879714711d3e3488911108a270c5b88239007a1a94164880d0f32180c440471990721b5e3de88968d6b0e8419683ee8bef2c644a244dd9b2a16ec0a844cd9b9e287a1ddcb770f6e1a621d3c87b16f10586318863310ca3aea0aac8970ca505466ce8970829b1dac3f1876c825b37c470341239b4e36a43c2878b170d046e3fc80c30fe1045e3cb88d3160619fc5b8812d138626fc4dc811b025a2c0c26683bb113627cc1d3889b0dae286c0a68123022e054436b85f10bb905460d18a5b0e32137208dc6910d2a054458184cd16e20eec44d86d713e6286c0aa8161007a1b5c08d82390d4a22020b0cb8714a623820a8c03d0dae08e435285dc822f05340918155022e204c26e412d9606133433f83bb11361b5c4f98a1b0d0e24cc3a98123025a045c0d185f1133904b644d8b030dae27cc50d84cd02a21ff45b881610bee04b42c88b768bef08e43a741619606058444d86d713e6286c09184cd02a217c40d18a5b029a2e1c44d8b030dae27cc50d81230e32068a1ddc9f3168e2c8c57b41618ca205842fb4151829a261c3e68151025a0eea266c4cd11a6257c4b082e313e62a545588a88899b27bc4ac8b7712be21f44b083a1131a0fbc45188d705be0b743db8a9f11360e9c506859d101219bc44581ad032a02642f784cd0d6a1d7251dc16710fd28d64f98a3494732dd458285f30bc528de12c885f045527ee4af89fa946b2c0c5124a0f8596) (ReplayFast.packedGroup 6 0x2b125a5cb71107a17cc331438f871e0faa5a2c25b009203a21eac3d5032914d610a85350ac5164e0d488d50b7a164a5a1cb7101f6034259ecaab16772a2c6188a82859f0b2c1678b3995622a0a18dcec306363b1259bcf13134e3c5259ac9ad170d2cc614f8442965f04fc2204b2d952a2b3a3e3cb7515e21f4c3e34b2b8be2270c1914b1f8a7a08ca58ecab111ba2a0a4d1c9a3133e2e1a58dc2850896105a58bc8db0b3a242258ac6ef0ecd2c363938729033127d625c89f4961306a42c94b0796ea1f2c60787c68f871b443e146e78dce20043fa4afd81d62ea407843259d860c947624afb8792052a57cc6ef10be1fe2573cd251a4e2b8e35e86b703452b7675e8ed11da628fa489c6ef10be244a56dc1a303de0672163cb030f2e2bca141c1cf058e0a0c13f4acf951630cc5424acd95122b74543461392c217a42f0411d823a184c25f47c596ea177c07087c48b8b1dac07185c503452b260e58b84958f3c4c4da8f14958b2bac61b8af295872c944fe8aea93eb0a7c21c48df93ea27dc0cc437b96ee0e941bd48dd91ba237c0cc4955889611340ce494f929e25540d1448b873e0d1c2454ac1936226b44db81a30f062e1a55dc44d025e105a55cc44d025e106255bc29708962ace2218bb708792abe14b835b068d2a8e091819c940323645038a8493ff28044ff819893e32c644f84aa187da242a497c0c7125d21b643680ea953f2c6459183ec953b2e9c0754a818e1e2ac453dc8d30815296612980ea94af229c0d14a4f8e121bac3634a4d95622a1a51acf89089e3e2a50cca9911a61c5c5434a15964e1bbc3f849f196462e1a3d6c7af0f5a06624f1c70f151d17362e68603034526e63b38c170ed124be00381a2925324a4617892692271eac59387f0919b15042a388c795321c3c55888c391a62a1a162c25304610afe16282bf0329052e209841b0296112c0ce48bb895e12c43b348b396521fc2363c1ad0f421b3436348978f42220e5828aec8e2706b436687130d8d21ee4958c2d125d20fe5018a05033105de29d81dd02ee089a3e0c3cb09e5198e3318b708f7b0ce419d81948ccf199c5b845f58bea17cc5b880d707010cd619b833503290c6618b831903390a3e1478e5284bf097c6b5426f84de3572138c2711a7d1ce65b788b28db72dac36d45a996d616a2040cb69010101565b680548e032c142f987cc8dfb027437bc3af01d10186074806101d9002e5038a09033100260058b6500111b5e5af800a8d8b2cdc00546c393c6002a003c8cd000d188646380068c3f230c00346139176001a001c8830005184638080068c071bf400345df8dee001a2eac6c50005174e36180028ba3188400345cd8c3e001a2e5c613000d172630880068b8f177c00145c58baa001a2e1c5d3000d163e2e880068b1b1734003458b8b96001a2c3c5c9000d160e2e380068b031714003457f8b86001a2bec58f000515de2c680028ae7162c001456f8b0e000a002c0070b0600122b6c0070b0200122b5c0070afe00122b4c0070afa0012000c0030aee00022b3c0030ae600022b2c0030ade00022b0c0030ada00022afc0090ad6002a2aec0090ad2002a2acc0090ace002a2abc0090aca002a2aac5610011154e2af80088aa31574004454f8ab200222a6c5570011149e2aa80088a4b154c00445238aa20022290c54f0011135e2a6800889ab149c00444d38a4a0022268c52300110fa62908008878b135c00443c389aa00221e0c4d300110efe2688008877b0f1400443b9878600221d3c3c100110ade1df8008856b0ef400442b387720022158c2b700090aa615a800484f30acc002427585620012139c2a9000909b613c800082a709d4004414f84e600220a6c26d0011052e0a980048293053c002414782960012091c149000904660a3800481ff046400040b5816a0012059c0b3000902be0578004815b02b400240a981520012053c0a700090296052800480e701cc000407180e20002036c06d000901ae035800480d301a4002406580ca0012031c063000901860308004805300a40004025804a0002011c0050046001a00fc005003e001a00ec005003a001a00dc0050036001a00cc0050032001a00bc001002e000a00ac001002a000a009c0010026000a008c0010022000a007c001001e000a006c001001a000a04acb75029a2ddc04a899d0a7a15045bc8a93144627cc44d88db11b20f7c52c409596ee03fc19780ff1226025434c8b7716f2226c54989f307d20e9c06d40ff87d2234c04a860310fa03fc5a6877b0dad03fe301887d16ee0254429839d1dfe21ec6ca81230b1237943e087970472383c79387e10ef61a641dd8eeb1d360e341c3896112be271413380ff02c61fac1158a3700a6373c41f812d12f2283468986f304ae1ef422a86971126291c39c874f95561bbc593840b10e61dbc08d87188e733de45bc8f6515261a1439b866c81ff180c5bb809510fa258c37f8b77012a180c42987e101322c1443e83bb0ef60e742f786d7187e03fa36bca2316f103fe5bc8a9311361ecc07f46038dae180a38cc58514391b5e5bb8095160a245c14f87970d6614645bc8a931136285434c83f3065a0cc437f8a3300ce016c1858438824702545bb81230e422d3436b891914322de236bc1230c0723145bc412396ee048c43f8163147602544eb848d85a6)) (q (ReplayFast.packedGroup 6 0xcf45938519076609541c5815b13860e341c38b7517821ab411c83f104561bc41238b95035e110219ecd95017d0bde5f787fa845f2ddc1c589c3076a068c44a86ab023e2614487892d0caa1b0c01e85bd0b520cac1db85aa817f2ddc3008f670e6e2c9c28c88bf07660fbc1c589c30dc23a6c1c683871dfe37947ac8dbf1e4e383c5ba8dcf0b122f043568239045e0fc471186f1017e11ec243844104562fa205fc74b1f621b641bb8eeb1d5e3b6c7cc8a811b06161c13e82af1b3a02fc6db8b611b9218946ee86291be218ac70386351c36114c17b863b067a190c75386451d763b447728ef71e163c7c796836b1ec23dbc5eb8fc315ae2b4c5468a830eae099c49685eb0a3d1b762ba87050e861c0c38285750e5e0382354cdf9101e37ea31bc6f114620a8422445e1876a068c35589308a3f23ac4be40e195622ddc300851916322c8c1c589c316ea1ab4354822f07e224c449386e9076a16f42d685f112fa13044478c0d01c2066436e85e10a3e192c31b4bef818e17244c04bed95322a125f5c29d08710aee37182ba97d3092412b8b9488931414224843c97c724ac615892c97bf1b340cc4a8195322a025edcda70f0236a25ebcf79146a191c7c08f910a1d2e562248b9497ab1bbc5558b1517a7160c3b74bd1955208e42f385b70cfa2c525cbcb6d0c7e190c796864506d62e5a5e5c09f06892f261508bc3868a0d3c04f80470fe22554378843c97631ffc5d846b183460c8c44a86b09783200c0d1880509b2270c35486ab0dae24c2117c6ab034617c44c089b7069e0a82089c89b045d04366938d25021a044c0ce4bbf8b9e06625ddc29d1565095612a84b704291b2e0cc86cb0b9d2ed612980e8976320145c34baf9dee1a8a5d5c07b16b52ea678f8f2c8b0f352c0988d48815715a405585870b892e9e1298175044d298e5358a630ed52afe0278abe87830f045c248a5876a068c4528930974b0b8c5424b9d952e268a5cdcaab16292e5e3238f610a1e193e7b78f811f21143e327850f0806185c16d840f05f52e562238b8483c3075c3468c0703c12e4e12a8b8497232e346158b8f8b6e2ac44964b8d8b6e2ac44954b8b8bd6158a5c4c6d305a92e0e22384a908812e061138bbd0459260e1cf81a3112a260a5bfcb71138216945b885f31096197a5bec25301d92d4e4218b348f1b079c0e4878c96a3093c0744b3f83b607643c74b39954a2a445464b358e1620da38dc1851766062a38ac59b16111c4638f871b0331174638a8711033103762e880dd03f52cce2ce8b0896630f3c1e68194965b1c8459c48a783460ed445389308dab1b542ee4adb90761c5c41b43d58be2178c06e898087a70f4c1ea4ac1806e255255fc03102ba175a54ec29d04fd0f9e0978188827304e41e343e587ce0f940ca49e183022eec0c149db836606dc0ce49d987420e0a4dac71715322b3a4a4c24d0472056c11948b9807206dc0c348b78e2e2cb23c7c2dd05be065231fcf210c1f3c1c303ceeb1de515e622485050885152e7b48f7e8a933bbc784428f851e3aca297ce9f1d7114a66ff8e188a3709bc6f445079baa37ba131c2631b8500b60168d9e89fb00b46cc430185722cfc78c42b985722cd478242b9857215e477842b9857214bc77042b9857214a476542b9851e146c75a428f89fa0ae4180828f1cc913f627e8ea085730afc15c8b311c550afe15f8ac11c290afe1388a9d1c0109c613789b51bd509be13785071bad09be13182711b89098e12f826f1b5d097e01682631b3500b6130825f1b11003e007800d0352012c15f802c86570ecc4ec43298656250c4a4832915b5147e4f0863e89f72afc45c44cb966622da264cb330c1d0ede5a989da84d32d443c741ed84d207b2045c2690115017e134805e81130edc044447989961322146c51f051907462a581d08727152427d436d8a920e4a144c5490511020e2a4808284c30984303836d1a31119623284788c33119430c4b7b9f0e3e5a5bccf871f292dbe7b18f7496db3c447924b6b9e223c8a5b3cee71df92d967748efa96c73afc76b42f99c420be25b0cdcb1bc12d7e6e68de285473f9c1514b5d9fce3faa232cfa308c915c67cf8570967f3c0459aceed0af33b74297cec70a533ac428dce9d09fb0a3c28d85291cc213f473a45298a523a0a28dc51b1d210a3e598828f0a5e389c2bc8e368a5f14bc7224b319c222b066fe8a9d9bce26d66e985079b8209c66d5826f9b2e098e6c2825f8a0e098c12f826f1a9a34a4138426384c635e20b8c9b5158104960d6817102720492527cf131e2a2b1c59a45e582d20b222f0c1ab0bca17823e5ca9911850eae2858b3086fb0df41d54613835a0f3c095812480f306ac04b807889b706ac30944518356026c03c404d809201345588766863b129c1018451063a136a1a4c34f17520d223e4cb750f9630043e4415783e2113409a81b3025e055a467ca9d01dd21e65028a4e83f707ec43c4207840e2cfa2adc1f3119d0846108855a81a7034c5b8465f8cbe2dc232ec65d16e109fe0e7827e8c17027c5b7860a878f06b4092420184020f1a383c1f10e0d2d6e0d5807881af035c5b840d181a22dc206ac0d516e10af60f982bc96b3080c26d406f83ce01ba13bc1fb04ed1b6e1088b5a8ac706ac2f04215842a158a070c13101c2174c36d4b57849e08ca5aacb270f56) (ReplayFast.packedGroup 6 0x3c2630cf1b086529660288a588c531de43144c5f9a4e34940804ba99e162ea440f453f8a7e2dda62ec8d315362a325cfc18b173e062262dc7f718221fd2589cb1316e93166226813700b1315e12780ec81ab03545b8411184ce2a0a085cb95021604444aa4c5585620672629cde50b1231466f68e02989f12bc21f8bcf188509865b88cfd04c1193e40b864e989b02cc2f74c4b8eea1b8c3b746a98b521aa40d148199bf220646fd41c7847206120e1c1c3038e2e12624c09916b5311e78f8f911e5a3e0440f8860988b0a7c1a44c43895e1102620c09f0ac530e65948af69547062440a8aa2986b01144674c27907a17cc32f4495892a309a619c045033930be3cf8b0515ed30b63d58b2715ed30a60f3835b0339309e01d8182984b0e0457e4c23960a0b522efc5df0ed91b9e37381a298432a645474c1d84b21fe260cc0f904ed305e0348065030d21065b88841006e034260ac131030d304e41d88410309303e0998165078d303607580a701d1302e42b8c0980c202140ce4c0586ee3b32601c0ed119e0244022895498032c9c5754bff819e02b40684bfb8a821a525fccda71b5207040e4819c97ef0ebc5fac09d068905260c1814903092f5e37886ef08792d3e07c80fb17091efe09983c68e6702340ce46e19ef2191c412840317e23e047c888230c2e103c5a78b8e8dab00d4322c16703050986130880e8c8714f4338460183e2068a27ecb050e55114e36a897e85870b0c30042638b0e36545b8873319fa13f42368a3104c50dae16186e10f7e3af431884530c76190c3228bd71ede3d841b58f2d1e3e3c2c77b8add1dc918ae16186e10f7e3b4c7728ecd0c552fc61618bd68a1f0b0c287461b8b0e186a157c587055d09f62c3827c805b09942c3802c84f7161c13d428f84ca161c36c828e8a37161c132851a84e3161c13282708573099436c858705712dbe132858709f90afe2c38265057d2d862c3826504c5097e2c3826504bd09862c3826504c109462c3825084df161c132826f1bdd2d7e30e8b60938f18745af44658586119230cc2c30c3115c616185708a671efc5b744e98dc23ccc27445158c5a18bc0cc43a9938e1b6a12ec51509560ea412e853304292fbe5b880f7006e035a5eec62d0c5e002a5e9c195054a0a741a2481d82de05cc0ca447388e62a6c2054819903a20640d14bd1875e03b407580990096065206ac0d51732034a455c8ab0bb50d764bf8c2513010ca676183291d890d561aa835d17092f2659386ef0ff12cb65a68b2c97873a6c7514bc18806185c2078b8e8fe71fcc60e87f0974b2a645d24bab8a8e14f45624b9791a62a2230ec5870c392e3e7f682a2971b029c05280d2971310e421e855517291d460b3875096f705a4590c4ad091128c62dd8d8293ff1b8c4f1c7810edd1d0e0b387428083010401785d6897b12f42578a8687cf06cc1f342b3856a0acc1a5492785420a7c475c93b171d22c649680e30769214659389fd15ed203e69380fd1a49202e14f839d069d1d5e0cc89ff0dda1c4a3a8c04b0e8700c42eb472f965214641a7472b913a17cc4be46d597fe2612267c4cf17fa1b52372c4af09111b7e48789110b4e2a6c0c146d596ea200436a46dd9532278a367c849109e0fb230fc90b0c3e2422365c5a702ce175a03dc19904ce1b7c03d46b190a21b92357c2d50c06178a345cb7510962e2214dc29b04fd170e5ba87c50d1503062e180c10cb91ab64aa83e28d57023c5d545038a061a9e27a84f28d2b08e40b4822a8cfb1dd437182a68cab0ed4358462b9dc63be47858b96863f0c7c0ce43f796420fda314c775034518067c18b7b0a1e179e7c88a3480432ddc01083208bc33df47c645ab826a11341f145a99bf2202c6fd4197832e1c6a2bacb75100617c415643f18de20fc228fcf071e3512760ad8367833a276c181c0370e350bee49d8b908327145c14f834517ba0d4205fc1a9032901ee00586ca80b310f45e6844080431c0c02c836700b2008202ec09d01d1016638180bf16ee01640f3805d032619f418186b3047208a4116839d07de2f5414f850b0606079c5e1838d070e01ec17d4287913a2da414342fb82c61bfa16dc2db05f50ede58a86ef17a50ece6d387891b5101ee0f3807b013e22cc378843d17d101ee5ad80bb00f62554221830901dd0c0e0f38b29164e0e7414f8519068a0d3c0238955087a2ac43788bd30ecd064e11c85e680bb2ddc1ce83ef0d361acc5948b27053e14641a2834f0056011c37f895500b610f202cc0bf16ee017411c85e70452064c02c42558dc61dbc30887fa845f2b5c5698a8280bb02fc02e4193817e1cac18180bf817e1c0a0b8c6e30ff218443b740bf956202fa070c0310e3502fe12a8b770716270c5ba874d032602fc0f3893b17a216dc5c88b8d171e0ecc0b886b30a162f2205fcb77138609545ba8239032608a436783a107de121c540822f16ee2dd43a682550d9e0e846ca80bf01c108be35786a70346178411786ab023e2d1c49685eb15ee16f400541938e9a09545bb838b1386064c1d081e7127616dc5c88b8f02e21acc2738bc911622f2c50a417183ce2c9c59182a10a320d141a7804712aa10f437887690ece16343c3890f1216223c54b826702e217ac4c0433d92761a5212ac0b10ea2064e38182550dba064a12ac70315622ddc2ba86dd093a)))) (q (q (ReplayFast.packedGroup 6 0x260c28e86b30fae22ec2db869d023e272424947a5823e03340d147a18f421e944084cb188f611dc47d468196ea1a044c0811f0826106c575813112aa17740f388e097e30a3c3304b658256203247fc5810cb923260988188917f16f43b348bd91e223bc16d48858b1a1da2426c4331f023dac7c88f7d0c323e34478857105b623fa3e3c4f509ee2e1236cc46b08ea31e43e3847b0db211dc1558bdd169a213457688fa909b20c436c47c796262c0420946d996ea1b6423d847705551b6641e879f169a17cc5828721106e2ddc23d84770f8e232202ac5c100a9193e45e8cb08b0f22fc4428a351f32141c32c8e0316c90986674826088db221445f864e880722fc2014369917e2e845f84301917a33a42364265910a33a445e884d06d21b64132858706023ca2370c8bf0dc10b0e45f82c28c57221445f862a86d7221445f836a84c733a445e826296df22fc5f8450f917e143a5b3c88516cd00b6674802c851f33a445e828e8a3733a445e851a84e333a445e82708573221445e8ce9109a0ae25b0cce916dd0afe67488bd057d2d7e67488bd16c10946674825084df22f4674826e91e722f45af461d917a18744794b079382169c32f4983960e260a3dec1ad0f79333e35783a29977047c65d45cd823e17321e3c12b078d003e01a800e9307178c3e48b13130533363c18766999704c416a43c1882e0f04268c41309a2105a5e0c8bf0c322f02664ce051ba2196259ec9fd1679331e32c8cc58a520b42661c12b004d330601d8c54997f27f45aa4cbd95362a1262ac12b17bf126c0c143ad816601ac62a4215875a08525a5c23915360f9c24e49c7917a37244e344e59be61392579cb4d13fa2bca333c66317e6199a2e6c7b91696197c2c585cc8b3316645ef4cbb85aa17342f14139825604e265cc89519450de65bb838b06f1329e2b285bd194d32de2a085e4996b01a40ce4af58a8e14f457a4cb38e422cf25d6c34d175a0d3a658cce917f2317c2364caf849e2e02656c24f02d208e429d82329957276c097818699532ddc1d2837e84bf33a4689880f04bd329e46e8be2994333a46504c819bb637b46404ca590ea3aea651c9c10be625ea650c2511a25327e55589e9151132761c383ea82db05b40b287bc98130e146044aeb81262baa322c0310c89326e582879706c50a461ad89b105211eb63d68362993317040774c97807a00ec4874bf58a2e2fd25fbc29f0a2e2fda64ac0930bdd324e150892c96cb14a432d82d10c1221dc752863315ba2d92575c3610bdd1e0e023878289d713c427582288f0725545eb46018c022baa0fdc78303f531c63778a3c96cb3b945b28ef70c763c2c40d8f1f18e21b8234ec59f0d3932462f98c8c991f04f430942f9909a0be2147c84d051d3236582897c8c03307c57a42918c02067213fc29104fd322e2f182d50cba16042e64119824604640c446cd96ea17cc3664c89806e07240e34c63813a315a088cab10221011e1a7804706892e3e285851915e527de582895915dd193e7518ebd15ba18c47728b651dee18ec785881b1e3e191c434864f0a1d209601d880c8c2f20f441b440f93ee318a201cef31e1a2db440d8647104a100c5c7840f0c2e208c7c88f8110c221a478f863f190f2cdc77f4c8580a22bf260ec22b08c63072641c4bb0e6e079c4aa4b498f562d245918af08b470ed419185a30d212c3e2db8b0e990338146e7865898ff096437482a6864b10a47bc431f9d863b14192831e930704c420945698ad215b44c14c7d96ea17ac3d282d48ef316dc3bc876a954f01d42214a8f84860b52048c09101e11dd65488aa7151d1c1e36988010eea1c1a5c8c0ab172131ee37685ce90a31e5c4284889957a11ac5454817813a0e841a246bb96e21aec2d0865c84f7205c444827b1b691c56317871498f32dd43cf8b050be604c441e82d498ef0e0c1c68c75870e2e12639c1b9036a2e122f4c5e90ac52c2e5c388051616178a5f0cb75160a1e5c1564061874201823a2c9f509720a7c5f0843a8d9b2dd4582884b0f421b323a0c7410e8a0b52638c86910c131be6c186571b6236cc0dd8d950ca51a7635781a28cf32c9c3cb86790d3a1fe2632c2670ecd303e78d8f1d166e3bfc3324c0987122e1214cc011002e0a9414c839d06891dde5bb832d0eed14ce15283a11811009e20b81890306009c4aa44e989d214ca410c4e910410abe1578db4902f09ec6db4533902e14ca5d0c8171ee1207e797881e8f0f1cdc3c38783149d237e46f8c6483c31e640f043d587aa2dd25b4c39d16ed225e4e08896965f25645d049cf865e2dda420c83d1081190e2a38642824f049c60748ab91a222aa46ccb77073a0b041bf44cf899e2dd2358c83d0d611d2e46c874a8ceb146433a450d8a1a2cba27ccb1309f11d5e0008756905f0754198845087ef273c1fb4283879a0cb414e828282d71e640b5882f044d01fe3fe8b6900fd02063fe80808caf186c32b4c6d84b2093c3f94c6b9532187a634cb0515e1225e2f9889698cf1684487489791362c444c346cd8d9a0b522ebca09112d013e0b9804f0bad31960cc82670dd21e4c6314ba392b22e8a631c6d10b9d30e64fe8baa961f1de43b646db961e1b6a3b8c58f0b021dc25d1c00b17432c143cb8c388eaf159c2b287930ead1f3e0768ba101dd11b612f8b6108da1f3a078c0ed1746) (q (ReplayFast.packedGroup 6 0x1e644e08b750be6234c55e8b0509c61534212841b1526225c4f984cf131a1f74249811316822d1c4d9454d96ea2c144e085f311a6142c1a480470966106c4aa81e70bb20ad408f86810d3a2a6c2a68243159a2fa469b49b393660f5a69bc72504552ece4e08b750be6234c2858abd09e62c145c0879704b215541248bb3084a249c259811f11c21a742ee8243026208a420b872508e52ece4e085f30a160d241a280470966027c1ae811f05760d6c4db835703461f1c0f383bf176533ae3e3841a97672aec0ce408981120202318cd27020e3492161cf67146a336a147cf671b0609f413d89c711ce3774311888d1be2381c70d889106ca21dc75d86311da2238c5b38ef71e162db440d8cfb04a23654329864f0cb2196c3048ea51d6e3b344768ef30c7e3c1c434886105863dac2198c0f1e36198425d878b0c1a2fe474d828f0936349c6928abb020e204220dc41b176610524c4c131131131062f889b706b92df6589897c8197360c180819f19fa032c38d49d991ca33aa2a9c3a109ee0cbc11c883304a631042b18b1f0336012404f871b04d62df405e8b4f13b2154c03e834489ef126427b8d3698832ed44198c409a73094c1194d37871a090410843c181f203ec1e083809a6b225449a890e99772c4c65d4d33969a21ba616cb4d185934c60cc857318c90f5e5ba83d70d9e178a441c5470a7a220a585c39d0d36107a360cb05122d1afe1bb8cde84172dd42f986bf0d822c2c5ba419782b6082c0cb4c1d983a090c2f14be597ca182264fca93193d34be484871a8273056409c4d2d813a096c0744d2b80e6033a66ac1b519a934a65d08f809a4708d41194d038c1233845f2c95d0cb5104620b8be50821193e67d8d831a0623d40f9864e8b17162c32f43c1825e0f02690c23917bd347e60288ec9a3b3adc67a4cf791c63adc67b4d1b969a2af44cd4d198062065268bc9db18e60e640234c478742311a68acf131e2a34461ab8d0f86be2e1266eceaf06ee33725efc03b17bd187e74d8e0f194231bc4728de51b0609f413d88e71bbe37c437d8e1b112221d4689861e8ea306bc6ca410f821e042a365c2d90ea1187e74d8e0f1b0609f413d89c711ce377c311888d108e270451a8eff1f32012c02087510d961a4430f893b1a06332470b82d11d462b7475e88e30c622d9c77b8f0b16da206c370886110d233a478f4d0d8016342e1338b3a88471094211844d0e651b5624d86d49a0b059c0b182a51a0a218a684c355068d341e0b3816312dd2a7654e819498772a1c61d8a829a0b1fbc54e4d0399f62dc46c188f506022f6c5734d0182c6323a67fc09306c20d1a44cc29f054a0a6c44c4cf98b0a36a267bcb6719b633d676688ec99e700ec0e34c99813e3262678c3670702334a484c03d00762422677cf131e2a20441af835703850c5e18b82bc988f02641a244939382124a60dca8918362a32233c4671f150ca677f83290bbe3b4431d88e310363bdc3238f0b188d33b647a8dda99d7376466f4ce99e263c5425d829092af0b6c4ab4ce79d4a3ada148c9b70521339632c88ac99c710cc7518f1b1d6e3c1c4a945b3960216ca670cda71b522fe40f7892299bf3bfc6f886fb1c36224443a8ded1c0618cc75d8e171da20b444718ea316ce337675b862a9993376c6644c47988e143a664cde518a637b46644cdb9dfe3be45e04cd99c2e0b42399c34f008e1cca5e0cf0b16da18fc40d88690c8e21847c08f9110462f0266bc355011e0d3215fc2bf0c1111a604c80e888cf119c234819c93d327a42634493876a124a615c5a11215156e1cf88a503460ed461588950ab5303e77a8f071dd6303a66ac23f0309334e04987ce99a3178c2ee82431191076638b8c208273076409c4ccb8da61f22658cb0510a12c964fe8b4d164a30ba17bc80305ed26964d2835c993b0e6464e4c29964e1c0c359486f960a21ba268c4d10cb92cde608876a8d172dd4425868b05730f540d1426584ca0ae477f8b370cd530864698c2096431ba42e74a77934626023d4c41b082e2c4c66545e98f5217a24f8c09f17151b665a78afc8cc7365436c458b8b16198a45ec79716e91f0e2f98b110f85103e38e86e9081d17a630285e88db32d8436c48bb88ca16d445e4811897606743c5cf1306b63c5236cc8f514620c02308c9c1076a044a2efcf131e2a12ec61487368b67226c4be45818c22177a268c5810b1e1daa23ac9210db232c43818811138211ec23b82ab0f321acc28e847d157a2c84121822b04a62dd423a81310bba33446694475964211ec23b82ab10221e64658846b0e061acc23e86d904862c8c45d8b1916ea1b3c424884b109e08ac129825914ee147455e818909a211ac23e8abd08f611dc155851d04a6096462585b708e913463b5892b0f1627c4361835c89271a442d0832288eb11ec23b82ab138211d4235847d092616cc08f84d1004d2c86658846b08ea1c0c408879908f611dc15586b30a3a2af44c18b2108d611d438188110f32260c5ba89c108f611dc1558cd38b6e047c4704b2199a61f4c5904cd388ea11ac23d847d08ee1b92625c9ff18960622268c1ef03450fae26883c118120e6c1f54a7794ee29f45764cd184560964590c7d70ecd22ee23a846b08f611f423b8b20902332c436c847508d611ec23e8477170208a412c824316ea2c142f982ab0f2e) (ReplayFast.packedGroup 6 0x3d9c7bc8f2719b623b47668eb71d4a182432d8659083902065b88239157a126c01d8abb17fe033c17a81fb06be02041e1808708f2130a20ecd13101e0c021afc23902b62adc1b342ff9b0609f413d89c711ce3774311888d1be2381c70d889106ca21dc1bb8633146a3d9c7bc8f99053e12e41ce880b008e36540fd86531d363a8c56e88e316ce0ad447a86590cb618242978c0511da3c9c66d42b59b4e36a45fc81c506a60d642ca429197b60ecc39b8f1e83f7126c1c5803b05822aec18c82f4832f15345ba879716ee190c51a8f670a5a151c2a880411b0609f413d89c711ce373c6ee86231c1e22342c48de51be2381c70d889106ca1b047bc8b051f863bfc7cc85f317de23946ec8c531c2e0b4443b819706620cb47938eeb10c60ddc31988f705222ddc0cb8eeb1b0609f413d89c711ce373c6ee86231c1e22345ba85891bca37c47038e1b11220d942a6879717de23946ec8c531c2e0b4443b8fc30d82151c3218f671e4e0ddc31988f7065a0cc44318b050be60d741b7837517b228d40208f7919363bfc7cc829f09720bfc6ca8d1319fe094432981fb1d363a8c56e88e319b63bdc4768f0b1d9a2db4297881b0c121b8432d88610cb221a447a8d3f1e3d0a467578ebb1da2238c66d8ef711da3c2c7668b6d1d6e206c75186e11d36218424d886915763c7c2ef8cef100233420fdc49b001e0bd455d8195007204ac58d819c832f383c5ba85891b0609f413d88e71b9e37746f28df11c0e386c448854d0f2e2ddc5f788e51bb2314c70b82d110ee190c51a8f670a8e271c311888d06ca1b047bc8fc31f32065c0fd8f27032e0ddc46989c116ea17cc2a6879716ee190c7b3852d0aa201046c1827d04f6271c4738dcf1bba188c707888d0b1237946f88e071c3622441b28c9b0d822c147e18eff0972129c1ce830b0626202c6ca837f056a344c775835d023e3104128835f06b633846378653170a239447a82491bb2161c57e8103102207c455d8a9b092507ee1bb8e9b1e4e3abc3198ea315ba33da0cbc37711a62dd42f9854d0f2e2ddc3218a351ece14b42a385510082373c7078b050d662c8c58c86c11ef2326c7e18abd09360a0c55d81fb1d5e3c9c1d08291176e056c12981970542109420b87a902561b3c49685c108d21552148cd8304fa09ec4e388e71bba188c44685891bca37c47038e1b11220d9431a89c10be6326c5828f991b2a344c1288c6f0ca623946ec8c531c2e0b4443b8ebb1da2238c5b38cdb11da3b3475b8ea50c12196c32c88f51b4e36a41d981c906ba047c5758291083a33822aac1950fde1e5220ec297069107ee5bb8b75050617cc2a8804119362c1414f84a71016311c46c8d0505e60d74007835f032a302411a8c5483d32e0411580731a09065e55b849b008e112468b819d117200e40988a8f030901062a68b75160a1e5c3598b2316321b047e18abd14162bb45a08b7711063514198832d10c6065c4318eeb16ea1e5c5058b7711063c9c20e8f89085e360c13e827b138e239c6e78ddd0c46383c44685891bca37c47038e1b11220d947bc8b051dfe2af47cc85f3138212cc648811f13023d9c1e78b3106ee0f5c0f48f991dfe383c3cb888311a6360c13e827b138e239c6ee8623111a16246f28df11c0e386c44883651ef212e437f8ca100820c4c6ca8c6f0f2a194c4728e9b0c3e376443a8a9118a6385c168846d1e2612ec52782910ffe1ae40fd41e99d5e18d447b81e909961fbc46544cb9d3621d475d8d4083d30ddc6c1827d04f6271c4738ddd0c4622342c48de51be2381c70d889106ca3abc31a88f71e4e3de477f8f991b2a36740f488d3111e2ddc3f787950b8224ac49686c30656132c39c41e99d3621d42878bdb13b1065e5b88239059208ac03381e30aaa0a940f4803108f21c6c0cb83c509861b2a6a2cb750a9a360c13e827b11ce373c6ee86c11ef23f0c6a28b750a9a1e5c5058b0515da2ddc4418f27168210747c48d8304fa09ec4e388e71b9e37743118e0f111a16246f28df11c0e386c44883650d662c8c58c86c11ef23f0c77f8f990be627046a18eaf06ee0f5c31a898d1d36044c43a8f671d763b444718b671a8135161308c6f11ca37647078de50b12282c20e8f890f2e2ddc4418b7104c231bc4728c9b1b0609f413d89c70c4622346f88e071c3622441b28d431d5e0ddc11c8f27085e3e644c68e9b19be3d9c1fc83f50c8a27765988c468997132c4ee41fb909221640fd4d438616258a6a0c62b1d6e3a8c69ec2d11c2e314c6ec8d3b91ca2fbe6378ca093b336c44ec450f9d763b444718ef71e162db4315881b1d6e191c751850f05a23e4470b8f8118a621846ec886911ca3c7c6d887871b5115365bb853d0a9a2ece0eb8cae959b0e2c01d88fd12061a944be49579ed6208c7be84651f1a23c44ab46818e4a30722a6cb770a9a2dc411c88d30a7a0cbc1e58681053a2b343cc81df10c60f645d94acd91a614f45ba8d3a8d032ddc2a683cb07422af45ba8b711a7a138c197853d11a61e64566841b0472142c023834f0d021ff45f784228d032dd45828b71047214f4197835d06ae350420d84f712aa2fa401b80f704560344392847313861a02566c23915262b34010872504b20f626a0c67b0bb134fe3c58bf89a7b234c29e832f1a772e043cb8bb384b200822a6cb77065e14f41e583a11766))) (q (q (ReplayFast.packedGroup 6 0x22544d8898683ef0e043e741f5801634ca0f4cb9519d503ee50583cb1a65010607d8040810f08e40b18cc080830f2c3e3814a804b2ddc1d08b77004a2dc4020808710fe145c0b18167013a32bc0ea8bd2810f2af45ba854d16ee151c0f4802516e20104469821f010e1c9410c847315760e840b38163054a145c122829d10c6026c60540878a9a01040128b7116ee2dd42a38abd03d2083c793837711a63abc0438f790472098428b8fc31c1e373c7cc809d049e0e84074823110ae07d42e081d503a60a8414b892717a624b45fc893d126a20640fb424582ce058c0ffc2a517e907f62c48e0283ef360c13e827b138e239c6ee8623111a31bc4728dd909ca386c44883650c6a00c438d819f1b2a194c47a85071c06385c16888771d763b444718b67058623b47668eb71d463a6c24d838b059a0bd20fac0410a2e00945bb8b7104720bfc5ba854d008200945b88b77157a0ae428b821f010e14b42a88239160a06a4018800b0e3617ac0fa8b750a9a010428b8b77157a087c043852d160a09141ae81ff03fa0d1c1ab8b8883eb08c41ae81f703ea0d1c21e844906c20d5c0e1895485ff0bfc28b8bc5191e0a940ff834485ff08c40ea81d303ee2f4a15cc547160a0c3a10fc547160a282c187420f96ee010428b829f073a083c0b181671a0e0f34148420f804a2ddc5b88041043e0e7414f8517079e0f344b7820e843f08e410f8bc5191e0a44107c2d9041d087e11881d503a61bfc148820f86261d0a043c547160a27f457a896d167628b43a58266804b010428b8b77041e07540e9802502ce218c152829d102d00960208b750a9a00942f98b0508c6021a107c041004a32ba0a9cb75023e1e8435782b8804b15445ba854d160a065c2f980410a2e2af417f8799178a07540e9820f043e1acc5bb852d013a0e844698b5101da2f4c2e08313004a1c6c1e2815306ba1b141948347054224b449486d707ad0ca61de8d0e85ff2dd42f980410a2e15345828abd16ee151c0f482ff0e4a058c0b3821916760a9450588d308e62aec04e83a106ba2bac29942ff96ea153402085f3160a093c11880878486021a148c517053e0e7444c82d312dd07a62eb89f30fba25b4450408796ea1e5c35987df0bc502061508738808315347e18d8304fa09ec4e388e71b9e37743118e0f111a2dd477f8f991bca16243608c9b0f2e37c47bc8e071c3622441b280410102021c5b88261047231bc4728dd918a6385c168887705223d9c51a8b771e4e234c1bb81e916ee3c9c7b38239053e0c443f0830b06263a6c3bb83ef07e632743a18eeb1d460cc4152838d06d6218c3f5805300b612ec115802700b22e241fd814d079e04ac20a8ac1031507a67578cdf1d360a0c1c5803b07e6033c16681e904b2008419882a510c63302148ce0f04721e5c3608fc3157a2a4c5bb829106620cb443182c9045608e45bb8331065a218c17f8e9b1d46360c3a886531dd63c9c2c4827d04f6239c6ee8df11c0e386c4488877138e188c446836519363bfc7cc83770c6623dc19488d316ee2f64196833110c6226c5498239053e0c2c189838f07e632743a18d2f071a0a940a6805b17110ca67578ebb1da2238c77b8f0b16da3adc76688ed1de618fc783886909d20da42198c0f1e3619847898f150f1618344d88d0285ff2ddc1c5803b07e60ba43f7805303050a4611c828f91a6008420582591a6d021e793854d16ea3bac1488eaf1b0609f413d89c711ce373c6ee86231c1e22342c48de51be2381c70d889106ca0ddc31a88f7096628d47b380810d823de47e18eff1f32132c793854d16ea2c143cb8b77010e3bac1488eaf1b0609f413d89c711ce373c6ee86231c1e22342c48de51be2381c70d889106ca0ddc31a88f7096628d47b3832d0662218c2f9808100821b047bc8fc31dfe3e6424d8abb1a26328463788e51bb2314c70b82d110ee3aec19488010d5e130466882430262067c5ef828e85232dd42a68b0516ee021c2598a351ece17cc4e0811f1dd602040208d8304fa09ec4e388e71b9e37743118e0f111a16246f28df11c0e386c44883650d823de47e18eff1f3212e425384b51b2a3c9c148832d0662218c24d82c10de60dec0078389054a04ac1f542919d3621d46508c6f0ca623941bb8dd90c66314c47b8e1705a23a8c2368ebd0f1618ac6708be50a5d021e0408d8304fa09ec4e388e71b9e37743118e0f111a2dd42c48de51be2381c70d889106ca15343608f791f863bfc7cc84ed1ece28d40438e9b10ea0a440408d4285233abc1bb8ebb0c663b444718b671e4e35020cbcb41152e213c1d44087931a02060208d8304fa09ec4e388e71b9e37743118e0f111a2dd42c48de51be2381c70d889106ca15343608f790f2e326c7e18eff1f3215445bb86430a8e3d9c51a819704c231bc4728dd918a6385c168887706ee18cc043833106ea0dbc7938eeb11ee020474d8ea315ba238c66d8ef711da3c2c7668b6d1d6e14bc40d8eaf0c121b8425c865b10c2365432c88690ca60a4447a40879b9e383c5ba85891bca065c1308c6f11ca37646298e1705a22dc42a6879716ee190c296854700821b0464d8fc31f320bfc7578d8304fa09ec4e388e71bba188c44685891bca37c47038e1b11220d941308c6f11ca37646298e1705a221dc1bb86331d763b444718b6716e233f43cb8643146a) (ReplayFast.packedGroup 6 0x309c5b842d1921e30c448342c3920a23a420542418e4a099c1ec860518d9087e182830901d106064e08a970301083e47a85068303213c36d410d8a7a2eca07ec0fd15f901be41185011175009655e8b75004a2ddc107821f1a66346c582879f169a0d8c5058a0713fa01bc5ec810d095212dc55b88d30472056c0c08cf1089a106a086cd8304fa09ec4e388e71b9e37743118abd004a083c10f8b751a66346c5bb806f17b2344c1288c6f11ca376427282f9101e1c8451a89fd1ef23d9c5058b4d1f863bfc0868425052e0a7c1a08eaf11a62a1c54d8abb082e0e0463c80ed04c60874168410d957a2dd40128b77041e087c6998a0b1a3601bc503810d065a0cc443182390e422d345ba879f160a027c04988d3150e2a6c013813102560a940d48d0d0bd6158c4138c7c821b009442f8b7700de0cb41988863041e08e455e821f16ea34cc5ec8721140e1e7c5828363169a0b0c5bb806f065a0cc4431820f04722af4012821f16ea34cc68d8bd90e4228244fe8a0b0f3e2c141b18b4d025604342f588a1150e2a6c130410d86ba33fc557810d12aa09040ce42c3854a06a40188d0d0e3617ac4ff835d091616dc3c4876a84c3009c20b8857084e085c3094241826610f2086c1e7006e122c38d87c513c501be012821f1a362dd469989fd140e282c3cf8b0506c62d341078b77157a043425484b7156e234c037842508360e840c0c23902b6094c67888571576055c5a5849909aa2a1c5a78b0d106627c43e7406f821a087c5ba80251a6627f4505879f160a0d8c55b820f16ee2acc0c08025043e346c0868b751a6627f43cf8b0506c6282c559844d156e083c5bb806f07420e0429085250a46135c2118413006e31e4068418180de0e8424c838d0482011c211821113b600dc2008180821b009410f8d1b146a2dd469989fd1ef21e7c5828f6714160d8c5a68fc3041e2ddc6c1827d04f6271c4738dcf1bba188c77f8abd0e420b0c4698a8715362aec16d8425052e0a7414f8417021a3abc0958c791a26098413183a1070231bc17f88e51bb2139417c82d085b7009410f8d1b16ea34cc5058abd0e422d3410782c311a62a1c54d8abb1ece1e7c58283631f862ddc6c1827d04f6271c4738dcf1bba188c77f8d130742205c12883451bca31bc04f858910be37c447282bb1c0e376417c8c531c3a22441b282db16ea009410f879f160a0d8c5bb820f1a360b0c55e8721169a234c54383a1008e311c54d8d33141608e44b186ff02c6330a16dceaf06ee18d42ef89fd160a3e6411c8eeb159a23dc74d8f270c7621d440d8ebb05b50b461bb8b051f3208e41278de519923bac56685890cb2387474d85291122211c43a82d10c6a3aec75188f71d6e3c9c31542db96de3b4443088e3175e21a2161c0250e42087c5ba8d331a36282c3cf8b0506c62d341078b77157a15441618425052e0a7420d84d711a62a1c54d8abb082e04ac1d083c1043a0bfa161c0250e42087c5ba8d3313fa346c505879f160a0d8c5a68fc3041e2ddc6e78eff157a344c1d0881704a2011c1a28de518de027c2c4885f11ca0aec6ec8c5311a62a1c54d8abb0bbe0b6c012821f1a362dd46998a0b157a1c845a68b77041e1e7c58283630742011c4698a871536311c16142db9d5e0ddc6c1827d04f6271c4738ddd0c4637c470382f91c3a22441b286351536203c51a8f67160a3e6411c8225004e31e413186590a520b4443b8ebb1da2238c5b3863b1dd62b3477b8e9b1e163a8c78f8eb710423b3437088ed05b6218217fc85718162bf40ce8099007e065216dcef30a3e207a161c239044a1b2c013812b0dfe2a7210fc02516ea1e7c5bb820f043e2dd4012832f07962d3416182db065e142c29584df083632c4212806e85b713dc46984b709520e842858cb100de0a84212874b083613d45a787cf01260b6c3928b0d0bd6154a16dc4bd15362aec1af42c3804a2d345ba8b0516ee0e84107821f065e0f2c2858abd0e42234c5438a9b15760b6c5fb8817013a0a8414b85ef18160e0462082590586233a16dc21f004a083c5bb83cb157a1c845a68b7516762b5c29e88d3150e2a6c55d89fd1ef2344c1288d8304fa09ec4e388e71b9e37743118c6f11ca376427282f9101e28d47b38eff1f323794629858910be38740b888910bbe0d9417f8425053e105c7578c791dd626841bb863504c63a6c47b865910ea18ec2948ebb05a23b4475188e31d6e3bdc7668f0b11da3c7c77988211e0e191c78d881f10c23e047c8882308ca23c416d88ef0b6a14047c68f7d1ed63c9c21942ff90be2d343908b3b15ae0e84197850b06920d1404f87f30fee1e0c40181e7034626c41d0850b065e2d343908b3b15ae217c1a2809f0fe61e0c00e8037160a08e417ac5f506b901be55b84b7176e12a41d08349089210f468b8b4f084600dc021806f15fa0ee41258b8885871704458418783122e640c342b9807a1a4215acc6f11c907ee14f839d1016011c0fd82b5063e3a6c47a86331d46196456e865b11c618245b382c30a5e33d2122cecf11d9087e68d8024841f00945ba8b710be620f44e0821f16ea00943cf8b77065e142c5ba80251a3603ec5b889c1107a17cc55e83a1160a31e416a85e3041e105c54d8c8d0b9a223c31688d317ba2c34544421f9a662c143cf8bdd05aa17342f1420f884a108c1a481e70d3a)) (q (ReplayFast.packedGroup 6 0x373c2f98dd918a6336443b8ebb1da211e42958cf51d6e3a9423e88f50c9e369c6d4864b0392108c3d44429809a2ddc214830b123110a623a8f99009a25844af8267051e2ddc43e8abd1d5e234c1bb840b15360e842ec847304b207b65c0804d12b221f44c68e9b146a3bfc5bb8fc3078610dc21a84290692311c20b841b09a604ac29384f903c607b427f4473809a256443e898d1d362ddc1d08a351dfe3f0c13083c39c1e37946c1827d04f618745ba85890c4a271431a8dcf1bba37c4703897910ea3aec76884791ece3c9c6ca8d9d1ef218ac75b8ea319b2314c6ec89af05eb194c650428f809a257c4b08abd08ea27cc5ba826707c212c20f0c9f3098d05f613083a0809b2af402684ab098a05f454d81e10e422d341e18a0114120ea427b82f516e1078655e804d095613141e5817d117a13d454d828f02fa131424d84f5153601342558abd08e62ca45ba8b050be60d94469840b03c21c946088759183a13645f1447396ea2e0412c849b16522a6c2ff855306710a3e5b8847304722af445e84f1051d11ce164872511a611ca19cc8d3092507865ba81e10bfe124a0bec04d02fa0f2c23542418b4213420bec04d098a037c5bb817d16e213d425581eb96ea234c2b48b750be61c0c55e824103d60c2c18883ef067613844318413131213aa120c8d30e062dd40cb89c10be61e5c59482fb07b20d7466783a3111e090c37185c30482102c4358a91067115a63908b4d165a20f45ee8328898b013423544b191421312255c79308d7214c5ba4339933e2dd42f989a3176221242f141eb85a60ce2044ca8d08161c8c005404d804a11dc01284b10f263bfc2568be709563abc026816908ea11ec2358b7104722ddc16481eb007620941c585cd17fe014c039808903c507ae5b888bd18523de44698e0f03d605a445e8bfb04b208e45808a9311360fcc28e89c30dae27920f5cabb146a3d9c1bb8d8304fa36546ce8ca10ca626bc6f2827b1bbe37c437d861d0c4625e417c86351d3621d475d8ed108f205a45b882391f862dd46e78dd918a633647518eb719ea11b478586410c7e20843238eeb1de63c1c79383f310d20e3443083031e362132044c08903d511f66f2856884c310dc50a8435179501360128793169a1c843d5847516e22f9c23584210e060c3c5bb86b308fa11ec42f83a104c2246c11c81a90c8a1d0c005813116ea01342f587d70bb916a66c1827d1b3a328432989af1bca09ec6ef8df10df618743118b5f1902119c17c863511ee3de443a8ebb1da218ac4dd8eb71e163a8c320881b16de21844348f1f09761e2c2ef8bf90b52146c662448b8b821532130c239025609821ecc9c119210a8e24582a285eb1e4c55e82f515361c8453d42f596ee05f642384f502fa107c11c8b750796235c34d822d04b226443cb802082fb207c06f879307962dd442388d304722aec0128abd09ea213c12c885910d62e041ec8725160a102c2718a971522106c20989a3089605f417a481f8f262dd401288d305f6207a427c7970aa5211e469884709ea23ea423c793004a2af4185885f0e422e445ba87b5103f207c22ccb0508b1207e27a881993860c7a3f9c26b0bd11f2640382ac8f8f071413b46db8db62dd23e2c7890ed11f0e2f9883d13051ed642f87910aa50c0e4088cef06051e8623382f88f3716f438a47958b0a061206fc0df0f2713d43c1c47b11f51dfe2f889a48efb1bc445f477783be07743c7475198921e3a3a5cf1b103d1ce60b4887e8dcb21dc75d46e19e3a207a0edc1db00f11b6e2f9883d0d5d1b5e48489ff0309154e37188010aa51b0619a8c488d730ed445285b717c51a2e3888bbe8cf724240c1466784d608e411946618f2223843e4465b8be620f4251461f8a0e07f2304c711033216f442f8b148b23305416a40df9a36037a2a9c7fb180e1a32276cc5319b10f963be877f170d0b6e5b889c10b360b6a06fc025157a13d45bb86090c3e13b41978b7511a62c440ef87990472196c392822b04b2078401083e50d9600c417d8553073e037c2c885d88cb72a4c205461f8c122a4c55e84f505921c9453d460996e213b22fccb750f3620f43e145e98472056c69c45d784a2194a2e6c03b0716033a2dac26b163d15a65ba8dcf0b1233922aace9b0a01154e06b80d10ffa19ea2a6c09901dd14ae2368bc08a5322a41de45259e1a3c7a291c04312a9148604e87ce84030e1c100451f9b4e07146d445018a5e347a020c0f501f203dc02044f78c5a17a227ac53d16ed135e67c8da689ab218c1ec441f96ee0e7420f433986720a6a265c7b50b990d965bb8bc716150be617c836489870be4423448b91e22d7223cc8e316cd11b64718ef8855f0abc473427b84f6239a233ce1d1121119608f868a884f0cbc2fc4425983e1e82156c2ad19a101ee445807a87731ca41dc432186422dda20ecc9d16ed10560eb8cac881f2c1c5b844018ac2329a1fdc3c902be124437242e191ae0b820f1c79903c504e61ed813887d714ac27b43e18f26103a1e6c66716e10f0e54d8888824f0f8409343bd92be1d2a007c167001d0ee62de885f17350ea658688a1150d0e265a780ec86f703dc61a436b81760dfa1b4cb710cba15a457143578c0a2e2a0aec15d02b206521a0c4671f110ca642f8791106d0c7e5bb832f06410c167018cc485ff075c1278b1e85b7) (ReplayFast.packedGroup 6 0x9ec6e78ddd1be2381c30e86251c1e25e417c84af1f3212e475781bb1ece28d41798b7716ea2c143cb815b0936067c0d7c15b035d067e5b885f3033e0e840f582ce85e73a6c1bb88750c663aec76884790a5633d475b8ea319b2314c6ec897104c3195c65041eb85d60bcc1bf41af833e33ca0b5c04d095e05ac0f5842f009a12e425784bf11a63c9c6e781bb1b06328432b89711bb22dd42c48de504fa09ec6ee8df11c0e18743128e0f12f20be47cc816b1f86214c3cb840b15362a4c7b381af146a09843648f79064a2dc421885f30d621ea225fc5fd03d72dd402684af02d6009442984bf16e201342578b75004a214c06f8b7711a60f2c2058a9b03d511f65728adf150510be5728adf1675006600d8019003a0d9a1eaced108f105ae026847d02d612bc217416b809a11f45ba84b9095e2ddc29e8025097e2dc4129816b0d62234c5b889c116ea17cc5ba8b0507aa1abc1ae83b51316263c49844c584861a7225fcb770a7a1d32258c8ad0b122dd223ec47d12be2584133447d88fa2dd2255c2a5004111f64298797160a1474012447396ea146c1e2443788ee13d44298024878b1624456416b84a605aa1dcce9b06ee3a8c768847919b90b3e38d8c15151d0b0e5b882430be60b52130ceaf1bca3a6c35f41fb83be2e02038c6ef076e19e2026c071009a13d20e4cb77070e0e6c2ec41c596ee1e3c47d417f899218f2026cabd009a25844af807115ca2b7c685843680e307140bf804d00e225844af8b77186e0724112821d0426151c1d08711157a126c3d5885f0586234c6868593081616f438a8827120623f447c876b16e216b464b88570f2907160bf804d0bf905fe026896100e2257c388895916ee1eac43e885f157a11cc0bf84ad179a0c2c188831304c22d344698d0d011216f438a8a9b18ca1dac5b886f11a8611241bf838d070e16540e28225043a071c05e8afc82ff0ddc7578e9b1b0609f413d861d1b2a3674038804d12c22af44af871108e60b3c23b8b4d1a1a16f446987151942194c4d78ddf0c4637946f886fb098618d45b8885f0ed631940448a9b07723e6421087ab0aa225647938b7710fa30dc7e18225042614b46448b711ef228d47b38eaf1d363bfc55e8de50742108c20b8b751b9e07ec2c48dd918a6119c43a8ebb1da211e42958cf51d6e3a8c662865911ea369c28f83c502fe2e141c38b4288e72af45058be7172e30c459643c1870e2e52167c071009a258455e895f169a234c21b8d0d0b7a1c4438a8b7119fa0ee40448a9b1f3210841bb8e9b157628d47b38eaf009a256477f8f271f8636544078eeb0b52344a0fdc6f10ed62dd42248637052e22c40f785f1100606740e082ac83c327042cd840880e301c445e41c9939a11d45b8407180e213d40268071157a10bc3c1417d87162362038c1c916e201345bb895912be21f44b08239157a07840be8e9b0b9a00ec1c589cd0936021c3fe80d111a6099c205890311fa0e8417e837f0aa214b42a387ef059e01c450584bf0bde0d6c1e0417d83c207245b8804d16ee25644af887d12c23f0c6c1827d1b2a36746508653135e383c55e817d0aa2150429685471f32099c469842916762a1c7bc8a0b15362aec0fd417d9b0609f46ca8d9d1942194c4d78de504f6377c6f886fb0c3a188c707897905f20ddc43a863303c228d47b3804d12b23bfc793887d1f86350c7578ebb1da211e40be843117ce3de47cc862b1d6e3a8c66c83c396ea314c0f6cdcf1bb105f60f088d3157a01344b0895f04ce11cc2058a9b1f3221f44ac8d431d5e28d41bb8b771dfe3f0c1e1817d074209642ec81ec83f737946c1827d04f6377c6f886fb0c3a188c4bc82f906ee21d43198a351ece3bfc7938b7716ea373c2c48dd918a633647518add08f214ac67a85011d6e11f475788f5094e0c2c0fd851f1952141463a4473809a10da0f0c04d16ee257c4b081e10a82151c13388d3118107860268abd03c210de23d82aa839307240268abd08ea10ba21ac259170110be4b0895f15ca2b7c68541e192c2257c13381e0885b26c465c428f99b2376462941c9809a2af41478f6708ea07242178431085a3de45bb83cf14163e644b0895f04ce256443e8fc316762b442a38b47168210d41ce8919068a1bfc04c443596ee282c1338a351dfe3c9c7078d8304fa36546ce8de504f6187475783771a2626341d08c4704a23a6c1a28b310ca6027c0d48eeb135e06646ef86e9164237c431187f50df6271430189790c6a21d447b8b751b9e143a214cb27187107260e4828f009a25844af8267157a11d45bb84290a8e343446d840b15362aec54b8a9112b20e84689859b16762b5450489fd0a5a3d9c77f8f2710fa3f0c707837706160c4c2c9837f1dd6360c13e8d951b3a094432989af1bca09ec6ef8df10df61874311897905f22dd46e785891bb210d442c886b10da293c062864f0b0d10d66c1827d1b2a36741288653135e373c6ec8b750b122f346f2827b1bbe37c437d861d0c4625e417c8267157a34c40b886f10bbe11242c388f50c9e147c1c385948393360c13e8d951b3a01344b08abd12be2ddc214854708ea343468982510ca626bc147826711b6102c54d895907422cec4fe8f790b363e64793887d1f86383c75783770b2637946c1827d04f6377c6f886fb0c3a188c4bc82f90c6a3d9c51a8eff16ea))))) (q (q (q (ReplayFast.packedGroup 6 0x49411181d503a62ddc286412593de0e5c5bb825d02d2093411982350476049409f861307920fec3c7809707362e546274125824a20d443e89ef12922dd45b88bdd10dd049641888270a760f744a48b7516e22ddc213833b0be62c1416a8131024a14363c783fa884f0e5c29d816916ee09741268233046a08ec25783dd0a1a2e5404e839b96ee0e6c45183a718ad107e5bb82d7083d0e5e4fe8b27072e14ec41a816916ee0cbc21383970f75109e5b8862f084e284447d82dd05be2dd4135845f185e08ec40481ad09ea1d441d380ad01151eee5bb853b11f61ddc2f4439793fa1eea045c39100fe022c1cb47bb906a2d521e9c19507a60f1a3cec0a70a6506360d9812f0319173e2e786c711911ab61e486ac88a725fc22987fd019d176e3f485da862727f45548a8286230c4c18880e8858f27cc163479b853e0ebc1a847958de204fc3f84793825e06cc0c34783901221ba37cc29f0df11d664bd89c306fd1d4e5bb89748e7b17045a84739848620f411442af855e369c13d827d14550e464e1839089971eec26545b18aca16c20eccb4d03b11b7e3a986de88c3159423041fd96be07f20e2c53b038919863308b748c6f158431b4325864a2dda38fc71f0f351c564ac8b24866f0cdc0ef86aa89ef0b6455f416b92be05aa0cbcaff032d0df64ad84f680471edc1be401f8046007c5fc46f98a2e0d1a375c8f91d351b5e28b8ab68d930a844548bf480ef106403b81888d7f0a5c09b83808d530b4c16c86f505a61bfc4318c8e8d1f2a64387840a8d170274030443f88862ee421f466f8a821ce21fbc86707ed01de40a80768c7b2dd458184ce821f18f45ba410b8dea2d5a084c10b021e04244aa465b96ee150432d465f874a014460644a98792150416b84a88cb70b5c30f4657876a234c615868e8c7b17b42cf463791b62c3438a46338b7a2ac4494462b8e2e2fb230fc6f916ed180e4b885bb056917ee55384388bc322e40ce45cd8a722dda23bc4770339052e0ce8285029507f60fe8cd88b931ff416a42f3833a255417945c398462dd2102c13f04b60812137c1b3036e276c14b826e8b6b1e7c0cc866f0da21a2a0e8c85510ce268a0e6c1d1039916c6375868a80eb10e422180750e6516a62488b648b27090c11c865e814b02bc052834a814f02cc053834a89ab08e426a4587873a156e14f80468aa304c439e452b89a6040a287c3550bdd09be3998ab283fb328430d8d9d12e2376c13781fd16e90a7614e8bf48a131e742b145018ffa0d72063c5c9018e0d7227fc2a5188d13d61d0878f01321f3a275c93b18cd134e07a8cd289a3344c4078b6089931eac60041498e36052465a44c796622aca25fc52d0a6e2e12125c24f0dea2e02081c955172a010c125810301d512a62488b7a88ef255414a844283b3002c0ec4461907e31ea22fc2530b6910de4698aa0886317c43e64247848e2e4a217c6d30cc10efe3cf8b0501f10ea61d28b7687331e7c634427796e227041d3828704ee0e421cacf79146a17821abc46116b10bce09a8c42851b04d40d84277851a0e5210ac509042909d66288cd8847f09cc13a8314812303d404841e9826a113402c41b590fa258a0d7cdcf1bb2187c5ba416b940622aa07ccaf1187a2bb206fc25b013a0e8460540cb8cb62dd2026ceaf0c6a2d8c7618ec508be3aec4a188750d520106701846680072af40b580410196000c0268961169a2af42578b0d1862037c545404181f2010427a419f94162a0a07cc04d09722af40b58b4d008211dc065896112be2c34541800b01f20ddc55e816b019630dc0cf8b4d008211dc4b0895f161a30ec51a8f671ef23e6475789591dfe3c9c7e1804d037637946c1827d04f618745ba8dcf0b1237743128df11c0e06d45868b4d157a11dc5438a9b035d06d674d84c30c6a344c40782510cae25c46ec8c5308ce21d475d8ed108f214ac67a8eb71d46331432c83010ad233f207cc2db16e9032e020843716e90106469839912b2032c5bb832f0081037e5a68a0714120ea2020c2f301962af40b580410732037c02684b7077e2dd42178b7709322a6c60d8a0b06420e1c0f481b5047e03e41258277100e0d5a217cb7105b613dc1a043578f22306c5a68b290816281c50483a90c0a0d5c41587f68733234c55e816b01960bcc1cc80248083234c02043b984a611a2020c0cb157a05ac179839900810b6e5b8862f05b50e664b0895f161a11f2020c39916e2032c06f8b7707d60bcc02683cb15762dd425b84a9004a2af40b58b2500820ee40f481c909e217a21dcc24b047e0f2c28583a115fa2adc0d38cf087330bcc02684b911a6032c06f8b75157a05ac3c883cb004a07ac27b883d0be6200440184d90f522f8c227855b0b620d065a68ba2864b0e1c1cc88a283d71f0c5ba40cb957a05ac0268b7503d60bcc4298b77004a0ccc5ba8b05033e12e446985891bca360c6e78d1b1ece3de44298eff1f323f0c0dd815b1942195c4b88dd918a615a45b8823900322ddc7578e9b1b0609f413d8ddd1be2381c23388751d763c9c30e862509860ddc31a8d130742094c407832110ae032c1a08659198a0ee20f5cb7503d60bce02684ae83d7214c5bb80250bf5067e3d58b2715e505ae0b584f516ea0134257816b086e3f0c429879710fa2ddc2a3842913363de47938eff16ea16246f28d8304fa) (q (ReplayFast.packedGroup 6 0x86c3db825704920e8441e8b71078214ac204807108c2154469a40c3906e16b406183b50a86095c12483a1078214aa2a1cb710a2a31e43748c7f0b9e1b7c44a89228a57083410d825304b2110c1f182970de204646368c650702326219bc33706bd149e1218a3885870b2416182288a4304ec30944f39382166c2c944ab96ea17cc2e14419883212ac3668b70895710645728adf12c2257c2588b770a7a05a41ee8491095605a45bb853d13d617443638b748957122417184aa8963234c5d2441995ca2b7c4b0841889572af4610448796ee14f447d822905ba09aa20cc8dd15621b72138c2710961105e55e847b08150ace4e180d2855b15fc47f42a9892219cc244416d855210620b2cb7702ca05b43fa417d82fa2dda149c497030d09de62f86310af62b9a061c0c3169a234c419831284bb1e4c1c0417f81323124273834a82731af435b865481872dd458280c30b8e2d3442840c3818605ac2b281250811030e09c8b7504ba25640b58199107e05fc5ba8b050f561b6c06585d50f562ad442f8913024a030c03883b7125e32e20bfc7ab164e2be448988030c1605fc31c425d96ea20fc5828c2c827317345bb88fb059605ac288832f0742228c59f82dd16ea2c1404e87ab07a21a9c2798527027215942b381ad140a1bb43c787510ffa124414982770b9a13cc2938b75160a1eac0af8715040a0974159880718e60ab213bcab510be1c442d8842b052e2c5409885c101de02ec2da8277082d04e65bb85cd11f62cfc0b5832f0742228c16e82df0a2a2dc42438521017604e43a84487881206ac0ca8673027a0f4a204cab50c110a4e1d08c4706a225644d3835c822b19cc1e940e5852609e41a3403f833a0e0401f88ce8123093c04840cf865e14aa039c2cb113629b453e854316ea1f8c12180730fc6090c5ba8b11059611c42438a6d14fa150c49d8935019e1f8c1218b7516220b2c44d8471090e11ec24082df05ba29d45368a7f14fa150c5a6822908c608ac3cc826b04b2045c0728b75126a24ec2a1824311c208ac12c82290f3229b453e81ef0be20ab42ee81310aa2205420489c3128a14645938ad10ebe204c01040e5876a1d544a5811514be039434483e3054e2b4409d84aa819f2dc433f89370be620f42d38183026220e2039c691122221144e18b71007a2d345b88487059608a406780730f1e045c2d447e396ea0b2c44d8471090e29b453e8543169a045c3f18691122221144e18b71047200f435282c9101a1e6409888808df3024c05387ce81e302741d780f101661be2061cab512262f2459386ef076e030c0b88a57147918362e683dd09e5091667a824510ca1832275c9c109d521ee1da887b156a16dc453486784f6213e30d8ca0826f04dc226843c909b1bd464781948ef31de46088b0e8a8b26f42a282a2908f0e8407646c78dd21b1a420cf13135a3c5241ac95907311efe4e087be906326a40ca482b890223ea0e5c1cb06a9092e51d824a82430bf41f788d7112a32e4090890e858b056c162482784f20092412c34d0692027c28c87f08e67287c4bc4663822a03943b64523889611341c083a115fa215c29146538492348a327c6630cb1127e2cb890a86f3235c54d8471093d0a56378885f0ecd098e399844284bf0a54225843e802b32846c182b506f2097c6ca86531a26193c00a8827005208f46898379101e098c5e382171049005615a826b047a0de46c1825f1b2a194c5ba8d130c9e203c13181dd0029209618f80c515f9005641388d316ee00544124827978e23ea12fc2b506f2360c0dd88f5104e2dc467e825e8ebb200426c875c904f1c1415a823d16ee088c0ee81df16ea0cbc1f788d3104b1e3c2b4481f913a009a202c3fd080a061a3fcc3b50ebb30ac3ae423d9c1e08f466c47f596ee1e3c1f7427384e609e41a747e9847a119a1bccb751b9e06bc0eb837882530f3c09447cd90be2cd2229c9851386114a3e1cb4d13fa32ca385cabd095e1c2c3b547c18a820aaa1e0c38d078117261d08c62829303445ff814881ab21042e480d48f7f169463547078dc61c1a3ddceaf016b0ddc68e40a9815202d41a546698be619a2313caab18e106de3d58b8e830b0cbc1998b4d0c4d00e601c81b703091e76505846f197904a609487be891f123c23a84888cb7166c438427f850209fa2f1c0250885167e0cc87e90e3d15be43e865a8abf06744ed8037038d110609b84408abb145c5e94535833a2ada295c50b0f81143609d83e28a132c3441985eb12b61814284442784b2094c5ea43b184d613ca10ac55f0aba165410a423d83ae0f0a108c23d04210e5e127805c85cb07741e3405f80be0b921bccde50b12331a030c09900c10b5616f82dd05aa1e3a092c39713de0fec1bc812504a62ddc16f82cb0b8e235c1e484af106220b441a83330b560e844ac8c3712be289c1d88b770742094c1e4832509a60e345ba82f30a32144c5c7852b14d2002c627856f0de20e6a1d8cb7117ba14545c781ad0f1e13d404c879c87371a4426c87f885e70f2425785ab05e50de65bb839713de0fec16583790742094c1e484af0b56134c5ba8c9b05e50de65ba8831106a2dc45ee89c10c5e209c58285f3030230bc2cf86af0bc6054c59183390d762a445d842f3956e0bcc1c0833b80862bf216ac13b07a508d65bb82cb06f108ce1d88534824b) (ReplayFast.packedGroup 6 0x206402b870d16fa1ff414485e50f3e2ac433989850742142c197885f0d1a0ed41c882df0ea2045409486f10992027c4ca834507a2324a2afc58d12aa2f5c3b443b18a160cbc1ee85cd039e290c16f83b0891f19742e58c5a814305ac2e680a101462ac424781d90abe17342718ba68abf033c090c1df0241123e2e683fb05be0f74285832f039e0ec42e683fb09220f7425785ab0a162adc19784e30002057c5b886ab05a907de1d081f68003028405180011626248448a42358b9a123c02b832f046a2dd4165894109f908d611a8b70891f123c4e68b70891f0b2c1ee85cd02d2123a2adcb750f3e12aa297cea50a5d0d5e204895d18be135a0dfc1bf06ad155e4e085b28a9f124440a44e19dfe303a26fc50b0ab512561ea8a3f08f10f462e0873a8723137c27083ee86f70984520436d9b2a12521a1c3a506f5012e02586fc86770c1435042b796ea17cc58285a10b36054a0c9c1930a01089e022831483cb33b451883da83c707545ad41738a760f4424440f381ee0cea064c8d70c5502165a68cbe805f00bc197833301922dd458280f3026a0212079c9170e890326064832d066200bc40e8253065e0ccc28c80f30a8e18045ba40f3844e1e645ba8b0506c5032601784b9141627f42d580850e8a01441d783431769021625c829f066201441d7813b0192013e37f8314805f00bc1978333009e0cbc5a68333141627f44fa851907322dd2027cd3316e900be198813b0dfe04ec152804f005e094c199832f010a1eac09a8b4d00a20ebc381830f06c6282c29a8c0c819304ec19782a50dfe04fc129804f02e603cc2a380c907e503ce09d82a50dfe013c017825303520cbc19984b9053e01441d78703061e282c0058a0713fa1ebc3d684770f46024c1a383ad01e5032617682b70a8e0fcc113822b0192153c0f1839106da079224fc3b5093e0c8a130c26112e226bc44382f48aa3094c11344039dd63de4201414b9572052a2a1cb750b12224a295cc130b210b3e24d82ce8a432fe44ae4507837625c2279c1bb12b913764ed835306b231ca265c0510ded132642f87f0862f0a1418b427599da09d224ac1651b3a26bc26e8d830bad030e47980c282e3105c20c8623025a05c206ac0d516e9121e401875c805b0594016446d9da611b223cced308f111fe768846c82c321dc0b0446790ea3af2157c2af1bb911861578dde88bf0abc30e427b84f6377220cc27b1bbd105e13d861c86030c042834409860219621edc3011bb506f62b581bc87a72eb441242d582b6157a0afc15f05a90f0e3dc84ca86f3218c426433588fe20aa10ac55704290b9600085da859b1c24363429582760a52119c25704650b0e1ed82e482b3056429042b591ae105a144c3311891094605086368483235438f41bd8c521b4c3a341af9012220a0c6c3a11a59030e31180c282ff21f40be417791a62cb2041c8671c1e020a0b8c979139501c603889cd1501030e39989ca80e301c469d40ad941627cc58d407180e2383c6c1827d04f6020e05689be80e3030c6c1827d04f601c46f28ca1056a020c1e187a08187030c0b48239092a360c13e827b1a26094415a8ddf015a203c6e78a1f05f2119c0d7830118f233f2061cb770186234c5a6872115622a1c37583a100760e2c11c86a511a62d343908ab1150e240c47e8b3b1412323443e895910122fdc5fa85bd1925030e0b884c30186360c13e827b1b9e377450f8d3a82e3030c6c1827d04f618743118dcf1bb9030e433861d1b9e377431189c50986383c50f80c3169a383a061c1710f56210c68982510c3613743e6812501862dd2019c03302e60b343d8417199fa328430d860300fd0596128861a824f2d344f988b681872d3441d87910f9a1c5c5ee862d0d8e2c72056c61d1265022e24d818c810b2d344fe84c88107377c6f886fa80ff344c407802c80e3379430e86250c4616246e88ddc80c333bc0de81bf1a29015e5bb80c30f82030c248808b0ade1734038895916ee0e844b0895f10fa0b2c16e82df02ee015c5bb8071018617340bb895915b22b945748adf186e21f4509885f00c22ddc061877680c310540938b7705be0b741d0809f01321fc40b286f107a5015e5b8859f02e206b40ca806108d2026402a80ed00ae0a240418085015a01fa042c75102fe090404c83351892139c042424189c602cc1438afa824f06dc1d080ed181602ec093875082e305c40bbc1fb02ee1e3a0b8c5f90b3d022e061808b00e217340b88adf186e2b940db408b92b201c406185cd02e2057c5bb83a110fa26ac3e088a30df20b7416f8b750fe6117c13582db047620240d684f50ea20e9c045417183f62e9c090c1dd0389030e5bb8ae515be25844af853d11f6235c088407195ca2ba456f8b77186e25844af853d11f6235c038811102d20b7416f8b75090e279c1358b71058617cc06185d5101215f427940c395be257c4b0825316ee14f44ac88fb11ae2b9408882dd00e20b7c0b489e716e226ac1278ae904b22b645ba868d186e121c12185ad09262a6c2f9887d074217643db84191562030c1208b7081871a740908cb90b36169c5758809059e161463f407192c2257c5bb887d0a7a0e842ec89ab11f6106456c8ae515d22b7c61b825311ae0444388820d04361edc127825915620de4240847b02e2142c5ba80c304a60964388824f1562))) (q (q (ReplayFast.packedGroup 6 0x1e2c4088ce913b61e4c49d871b15360ae2064c3e50f0d02e641d80b1000a10ba03cceaf0dca1382019cb4d0ace00ca024c1e906cd00ce02480b900921c5c5a68b7100f22ddc43e80330a2e037c4698a99086226d205ccb4d0342032c4da40798066012407d86d716e21c5c5a6809d1532234c25e8b770b5607da024c0330342012441e8b050f3e2d34093855f0fbe28e2024cb77074200cc04e825b0a2e04fc5a68b71031a03b42918049019221f44af8961053a302c58681b3025e02e437a83a1013a056403c855c817302e405b89e1031611bc1e840c984b6148c04e83a101da145c09f80fb00fe1b5c5c183e304ba07dc25b849902ae08241c44033806602365a68566809f0f3c2864033809e00cc0d0879f160a03245bb805104a6023407e40c996e22c1414f84b90e2e1e7c5a68051075e094c074809f012603cc4aa8a99159e282c5048ab307c614641b18795101220b44698b32811b2d34028802f073a0a7c25c8bdd0192157c5c78a59062a1cbc3a281350759013e5a6856701c206840938b0500662ddc1ce829f09721e7c5a680d50abe2e3c397804702b60144129808d053e12e409a813b073a29640288c47075a013a046c1b1087602344ed416f8e420ca2070cb4d0ace03820aec3cb075503865b8803316ee00bc12983af00a227b423484f7047212e42918b3107c616ac09d849d0dfe09fc0ca4033969a159c0d0803301c2032c070818481972c145a6879f17ba2b6c5038a090e2e20f40658a390fa2136c00588dd0b322c22070c1a100660384093cbdd1412282c41e879f169a2c142f98b770e0a049c12889151012136c1cc87db1471049e582883d0f3e0cbc02b850b0a7a1be40658a39100e055c1af858d078503865a6879f160a157c591803316ee03545c785f3107a0e840708127032e234c4e08b3902b61be436d8a39021e2ec424986bb15361a740f98d3513b6169c295412796ee0e845a6879f160a03545c786f902b626a45a6879f160a2e3c63c849b1172049c109898c824f0e841f38189033a09bc14b89dc81c300cc5bb8b4d160a03540d088d304a2094c11c815b0742134c5a6879f160a2e3c63c852301c21e0c39383b103d22a6c1af8c0b0c8a026459840d5865e0ccc187403382b600ca03fc3a109a62c143cf836301f6057455b8043034d00ce582803311a62dc40d0879f169a2ddc1d084d304a603cc291807f0e2e2a644da84bd141628242d583e30a6a1bc428c836310122ccc2ce882d073501fe5b88b7701aa094c2918a351ece0e842698eaf0b12379467e884f082e189403f8d130a0e106409680331d36130c1bb8635101e2d347cc8d8307b637b40208ca507aa3c9c0708fc3080633d475b8ea3060a373c20440e184720e84197850b079614f41378bbb01c21fca06ac8d3169a288a019cb7116ee00cc06a822502de1d4a06acb7716e20e84269812701aa20ec129852301e60e2c3cf8b05030a282c1748b7716e20e8426980d5169a061450587170b562af43e542e9833a0a1455b836310fa17f41bf821305d60ba435287a8816b3a9405a4185969a26d206acb7100660e2c3cf8087047200ec24d8b05054a15cc38d8b4319aa035469581b90a0a12fc2f441278f3e2d340938b0313e606145c7815b01a9069e0d385ab033903564d480d5052e112c62384c6811708e401d808a8b270ddc5f84563852e112c21d41a18342158c5bb83a10b821e7c5a6818d04a603a404f88d30eca2a0c56a85928ae70a0c41845638e5206843938808886312f450585aa83d31e4c54d879d097a16aa0d0c79f03421d8c5a6883d16ee07a43cf8b050be61d8c5a6883d074215cc2e08727086218b448a4431960a17cc3cf84310ac624520f4c837034b2f740bb41a1969a159c5b88b770b820e844f681a104a603cc3cf8b0501f60d8c55b819d0b562af446981e8834317045b88b7702ba2dc45bb85c1074227b45a6879f160a03ec1b1875b0b620d7a0aec79f160a03ec1b18ab70b6605745dd8523034a06845f545b38742026423481f7034a16aa2d8c7930b562af425640d593b62dc41c5803b093630543c9825d01a90e7e1cf856489c30ddc4e9443389c210ca2bbc419099a1fa22b9c5770ae620da06ac0d50339164e3b084c88acb17ac4ad835c877f0efc2b2459184a62bf22c6c9c90bb1150e1078542848b0914779457f9b3a141a2bec1ad0dfd15ee2c480408ad70e942b586fe8adf33d4236456b805603a222cc95908b107a638b8a99169a2a1a082c1e908ed040e4aa81050205159e65f81cf969a015c65840fd8b4a27045bf80fd039d0cee4ae833a877f25841df4565907e2d52218c09f17690336066843088df282c2378a9b159d12b654d88c287232af4256839083cb36541b68b6103c9157e562805715ed100e23f84028a7312443c940f995e203e428c82f287a3069c1f143bd87962ada0e5cda71b52147c0e58bf887631c9c54243918e422a0a172c12d1ba2287a11acea308cd073e41e866882532ddc29c841e822b094c64240a38a7a1542000c2350762223c02b800116e2138c58980a1065e23442e681cf074220643868985022a173440c83a1111e015c5ba850b065e23441ee80a315ae264c1728aeb0542227c3648675013e1794558885f05760ed40d1890f03ce16dc2af4115822a1b241de411596ea2dc42e684e31626) (ReplayFast.packedGroup 6 0xc438d89db09ba0a5c2b18bad03360dcc3a140199416281c36b8ab113b6006403887ca8033006438d895500622eec37a40d39562041c1af40cb875a214a038c7310e5a31f4171402b81b201c41d6885301a61d1409a813b053e2ddc27b839d09520a94023802b14162a041af402b80e20eb442980d30e8a04ec5bb84f7054a012414f839d068a011c1a784a9026a0f94582823902b60c3c4b0895f01962cc401582c9046214b40c784b1093a0d641a9808f048d032e1d68b0507ca0c3c4af80d310a601c45bb839d053e1d1409d84f7054a011c0be84a9026a1bc43cb823902b604141af87130195034e03883e50f2e2c145c78b7706c621f40ad8239140e2824254817d01963bac1d6885300e212e41f28797160a2e3c50585ab009214645bb8a0906c621f40be8e9b09523e6479382c71ece281c51a8eff1ef2383c40883cd1b0634ec13e8171083204b44bc8a0d11ee18ec40d864714a20a8c4e888231f2222bc43486a3148e034a065c3cd0031023e24b831c8117094c32f4071809201c44fe83db14dd01c61d68853064e01240ad82bd00e208e446980cb0b1237946c1827d042a383c74d89c51d5e0ddc31a8a351ece0f9477f8f79011e2ddc79381b91f323bac47b863b1036191c52882a313a2208c7c888af10d21a8c4ea897905aa04b2038c3ad00e2012470782bd1b0609f41938dcf04f604b44bc82f302b6214c11c80190116204451a8f6707ca3bfc7bc8f27139a3e6477588f70c76206c3238a51054627444118f91115e21a435180791a790c9e1f283ad0b7d0b5613e8dcf04f50af65bb808f150206e62a083fa811f023c06cc3e5014f27f41ed4087810e1fba047cb77075a2c141f3848507ca235c3cb808f14162bb44b0814a811f0f9c793837306ea01241b8808f06ee3a6c51a83ad10a612147cc8f7907ca235c75787970b12379411c815b1c1e06e46c1801904fa08544e28635014e3d9c69d8419025a25e465283bd01a713b40f640a7960a08e44f987dd15262e3c55e85ab034e029405380d901a600f449b41b987ce1214540408f96ee0eb44298b0507ce12141f288d70f2e14b429b837506e6023c1f283e704720dc401d86a5160a121446b87970e821c3c526408f810e1fbc0d5808f14162bb40a5c95f0221023e11c803b02b61c6c0dc849b19aa348400c808b075a023c28c8505179e0b1c6398cd712aa052c16a84dd081a0af2047c35f06aa023c1a542bd864e0af21f3c0490e990f960248a6e85873de47b38a3505850f6e5828797164e157a1b3c6e506cd0f467578e9b194a04941e141e99ed63e441ca81e90ae227442a243cd91a62a644b0880905c616743e5891f0d2109be7cc826e878b0e8426942b980f20ae20bacd13101e05d21e1cea30312062c16e42b98c760ae21dece9b1dfe0494751839b092a062c52a827e8773274415143b182ea224a101cd150406293a19ec8d306790e0e1c587ef07050eb6024869e87572004665439b86ee11fa1b3c37707a90ae640d83668297126c0a5428d93b60a340ce427f904209fa15bc09f0dcd09be32682b884b73dac137825b0bce294415b43678d4609fa19bc25d14690c067b5825a85e73abc1bb863485d72954783881b14a609fe323886914a222bc1518f9104fd0ba635182dd903621a4161c647115e0ae65288f91056f26f413fc82313a109be5d08b7884c72e847c1425d90c22de212dc8611f0509467868f20842b105c312420988be18920fbc4170c4507ae22f862283d33f0c30c41cf8f6e151c2ec400d801a1b020decbf3056d001600281bc837f14ec20f408b82b6022a0d0c491095906462ac8214822f2a5408b40b981722dd20c3c497037d05d6079830082db058c16140f384c20f6a024c0330092214a03fc5750ca90126019871511a603cc28583bd16ee0e842698b4d006625645978a0700fe142411c804881e72a6438b83cb169a2ddc46984bd01e5041625c810481e70e84269850b0b56094c0798534805b00b44b841259d360682076c0bb01d903e6594883481431b442ee404395622f8a019c03307921084021408d8132132a021c79f00662c145bb8541008620ec05087e5011a150454c82530742148c26982f30a322d341b1855f12c2289c155800b138611c458b889d12e61ea2050c033024a2dfa021c0a100662ddc582879f008602345a6854107f612bc248817504a60e8429184d3009e313c07c878f144e0ee427a8191017a071a021c033024a12440ba8b71107a17cc4e0840f079a162c0b68042814300cc5bb8541160a1e7c0508187039e1f944698a99017215d42d18818839f2dc4366851516fd061e5bb832f006615040ba849103d20b7416f826b0a0607ac192853907d6199c12381b9030e073c095878f0a160cda0f5c03303d20b7c16e826b024a015c2a0879f16e220f42f989c10b160f3465d80ce83d300cc2e683fa82032a642ba85a28087010c1298705020232ac0ce416d8be620f43c881f30cc21a744708131162605b40f541018126040407641b1975227520d3c19d052e098a0d0cea30f750636623819483173bfc31f81851e15062677f86411e163bac523418588fe28fc23640c9958e210406441279a4e1af4692410798ba1e4a07ec09d07422d1207dc721149903861e289468087010c083859081bf349c69286310d7a33a2065c0190976)) (q (ReplayFast.packedGroup 6 0x103c2768ea30312291c50b82dd04e21a8c2aa878b0e6e22b45fc81270a3506160218b7116ee12a40cb8f99146a383c74d884f037a032c20c81f7138a04b44bc8a0d086a1e5c2c48de51dfe054c7b38f271a2608a43298b810476095c6e78dd909da3a8c50b8495039e062c0c283c310d23de45e487ff07b62d1c101860f01a5073e2aa88ad15020c720dec15b0aa106e674d8eaf194a2ddc2a08f99133a3c9c21481819ef228d41de415f9ef228d4323818e82a72ddc0a9899d0a8229c20a9cb711382057c5b881690f2e2c0c549815282bf1e5c5b88b0310522a4c39281538e72043c26786568253057c0dc410d87de21f425940c186f62022021c0c1169a010a060c043018214fc65740c196ea0434060804315c214fc5b8880102d208a4293410d821a010c53e80c0821b010c0608b7116ea2b2c570853f02d208a4121810f076a2b7c5bb83a1065e073c08681a30b4229b4485410d8be6047a060c0c116ea010c570853f16ee2e0412c8ad30d1a04345658adf02c62ef45148b7711a62dc41d185f305f60d7430f86ff134e142c04c879a8183010c29f8b77021a234c5708b8104b2094c3928e0f16ea213c0658419025a25e4569868d1bca2b7c5658b71074203041a883d91b9e212c7b388951bb213b40948427083e344c1b441298346238406387f6821b234c5ba80430a7e2dc439c8b8104b22b4c57082530d1a03060218b7715c22b7c5658b7516e20cbc1d081cf07b206f42f98a39112a322c3d2865d0182163c53186908147150c2dd85891b060ec2021cb7716ea028c5b88043139e1e7c285810d06821832021c15316ea028c094804282a72dc405189cf04822dd441e850b021a183458981530842028a0a9c4910be6270402b8c7906ba13f40a9841103ce25541d08aea821b234c2b4404391a62dc441e83a30be6270449d82ad0085033e5b882db0301028e08680a316ea1e5c29e8b710722033c21a8552819f07c41ee853d065e142c0678b1300ae05a41be439182522dd45b8839116521e5c29e8ab1086a17fc46983b517c616dc1d1c9c108b10e465b88b7501460d4429e8057138213f40678b130a160cbc1ee816909222aec1bec5f31382047c27e835d0f2e214423a83a10e722bac34e81e7034d094654983ad0ff1028e5ba8e0f0252231c0518d951b060bd429e84351a26103c27688d314463d9c42780cb083204b44bc87970b1237941288b75014d09461be85531dd609421bec12911a6288c5ba8e0f118e028c6ca8d8305ea344c20784ed109e032c20c812d12f23d9c6f2836991a616245b88eeb0be6270402b8b0504a20bec1d14251824a3bcc7bc8a351d363a8c7578ca5030a3e641bb884f042a271431a83d50a7a3bfc0c4818b1042373c323831d115a251c3328f2704a1028e0ad80a286a317cc1f2434196261b6a0fec12703f904e65b889c119f6193c18e8d271a4a1b4c09c416d9bb22e9c065412982da2dd40948b7716e20d043cf8b0500ae0b6c41e89c10be60f6444787210752156c0a986db037a162c1b4865d105a145452c85d30ee10d061978bf682db2ddc086812996e22dd409482db02da06061be834082db2ddc19785f300ae2da442f883d0f2e2c140c088510e4205bc4698bdd079606dc14f8c450abe0e443ba867706ba26b45918bb082532dd40948b7116ee14f458280570f2e17cc5b4832f0a160a7c1ae89a7132a0d4421a88b30de223ec04c816d0dfd04a6094805716d22dd45828851083f0a7c2858b7116ee0cbc2c3880b068a027c5bb853d160a015c4e085f31702234c12c811f09fa310415d81a303ce25540ae8ab10d1e000a20bc63115ce07cc146440f99f6032c5b881e519da10366938d2518be1adc26b440396e217b4401848e87f7200c08d8af908690fae06081a287cf365417a43e580ae155a1bdc8a10cb5094678382510dc20dea1e6c46714350ba639b863b1ece28d448082e8827b3a9405a813c81a73d9c06943c5812631343e7406580ca1c6a082c7ab10be04121d6c9c906410e6e2d28692820f2674083437b915e3e44510895686e73c1c1bb8952811b094c046435f84f607da1acc31d11590c360c2860705d50c1e186830701d10d5e1d2829f03fd0d2e43e895917ed0c9e450868e863b36546c182f502f90ba64e982e886370f5424a831b178503c61d7829f17ea093c04e833101e10b8e1bc8013121904f61cd827081e3145c14f839d0d1603c4025831112aa1574598813d088905f64ae8a3102f9076677f8d951de63c1c0ec8c61019236a216ac62112f50b2605a8ef2857b3bac03c42719dfe062c52a82dc84b71cf43b3424d813a1cf43f687e71371091e77f81890cca206c510825a83d3093c34540df9a2633ec5b886a314a63c1c77980df016907666898cfb16e228846308665128e037e06f827083370a0c1bc418f9ece28d40f4417d99f62dc44ae8bdb08120d5c2b68ae6827f3db4131413b9d5e164a09acb4d1585041e79382dc820b09045588b4d03b218b45a940d98b6e1f12069cb6b18c2206c12d40cb909e0dea015cb29005501c659489f6803300645bb404984ce2cf200cc0d900320f12015c95915e10066582802b0a2e0124126823902b608c433783e50032234c065802b0a2e04fc024824d0472056c11881d510fe14dc296866f0f2e0f94441887d12c2257c5d280d31662) (ReplayFast.packedGroup 6 0x2dc41b28b7704461e645a68b05107a05bc3168bdd171e0a7c0fa878301aa311c2be82aa800b010c0028b7503ae2c143cc804b12b21e8a025c043000a2ddc5e281d300960d5a002c005005b2dd4429802c809f120c6ca4005800a00b61b28042800b2ddc5ba8b051dfe383c74d8de5109e162410a89c500861e645b88197146a12a47cc804f000a2aac37789fd122e10a479383db10fa25844af8b47030a099c6c1826108320b944bc8a0d1a26234c30f8a891dd62a4447b808b00d6373c2708dd9063a13b44568ea30aaa062c77988691e0e0234069400596ea12a47078e9b1bca213c2c48215138a344c01680cb08320b944bc8a0d00d6001406581ec800b13b4751831b16ea344c5b8802d009e383c254806b000a3c9c4ce8f791ece3e6451a85891bca01c40a7408d8192293c42c876e81172dd45828b710be627040218799011a094c08a86ff0d6206b41058a2f0cb901c677f830c80d7213c065841905ca25e46ca8b751d36119c7518a8109da360c17a840e800b383c74d8de519f6213c5ba8589042a271401680cb08320b944bc8a0d16e2013c2548d131dd623dc7938d951ef23e6477f806b1d4613b40f2840f1a4e349409382f50d6e0ba40028d8280d7383c74d8de5109e2dd42c48215138a00b4065841905ca25e45068b71009e12a46898eeb11ee3c9c7bc8f671f3228d41e68271029d00162d2884b15321c3c002404f87c201a4259402d80861e645ba839d160a0a7c0ad84b9011a094c028802f01160454016852d0a6e040c027856b062a01ac146823f05621cbc3598bab12c2282c005829b017d00b6045805104a612e40ad81bb1a263de45b880430f322dd42548f99146a2c147078e9b1bca33ec4278589042a27142f989c10d62234c6e786af04f6105c540812d005a360c4bc8dd90812283427688ad1d46155450b84951e4e0f0c0388f6680d327044b080c080cb01a4032407195262c0c31e810f0ff1010e5b8807116ea20f40218b4d02de0692021c071169a01c45b8824116ea010c1df80f100e22dc40218b7516ee124407c816918f22ac42f98b050482217c41e83a10e4204140b7862d17ba24540fa81b701aa06b437487c10f1e1d443b3847b188e026405285c1052e03a4077820d182e2a8c35640f9808601c407c8b7481e301c45b8804316ea2ddc120812900661e7c0d5800b160a2892038c07116e9028e14e8378811f33ec0518b7080e3010c42980f116ee01c46c188cd195d01c6078804300e227f477f808f06ee3abc51a8f7913e63d9c61f8f2716ee383c74d884f16e2098420c81f7138a18d465785411f32056404e8517058a1e5c1028243100e28e20accd9505ea344c0f4840f09ca25e465283d50302056431d881b0c8e294415189d110463e4445788690d463bac4ea415999f62dc47898f15097633a44db84d703f903c6021885316ee2dc40218071011e344c1bb8eaf1c1e3a6c6f2884f0b1208544e286350f2e234c4fe8f7913e63d9c7938eff02b2360c42588cd15022e9c0658dcf083205b450f84ed12f23a8c09282bd194a12540c5813914aa21a441080f082b32dc40218071011e344c1bb8eaf1c1e3a6c6f2884f0b1208544e286350f2e234c4fe8a351ef227cc7b38f2704c210640968979194a06f41ea8d9505ea103c2768ea3024a06e41e8818903163e6440d886902d222bc39c813902bd03c6694815e8147028c2068542811f010c429808f16ee03c2047cb7702b223347078d1300e2282c02189fd011e36546c182f5081e13b474d8ea3109e032c20c812d12f2285c79389f31ece3de451a8b7709523e6461f8de50b1208544e28a0d092a062440d864714a20a8c4e888231f2222bc434818b029d05665bb84a902b22a046c1415996ee383c74d8de5109e162410a89c500e2282c02189fd011e032c20c812d12f228346ca8d1309523e6451a8f7913e63d9c79382f5081e13b47518a17092a0f0c0a7cdcf039d023e5bb829f073a12e40ad81590116045402882c5011a00bc2d585790aa21bfc0a7823b0a6e0dfc18a83a700d631cc5c2808f033906f63cb82531c1e2e040a9cdcf051e06e2038cb7116ee01c42a0899d15622cec38e872302a506be0798dec82a717cc4e08425035d01c6038804310a501c60de8eff00e2234c1bb8eaf02a63d9c7938e0f00863a6c4278b7102d2344c6578ba7117a379439c80cb0b1210d46e7841902e205b450f863509da25e47518125057a329424a818b14aa21a441081391ed6098c0af8755164e1bbc1fd88d307b629b424941399b9e2dc421984ab128e04e445641bd80e22ac446983771d5e054c7b38f271c1e010c74d884f16e23e645408d8304c210640fb89c50c6a344c657812d17021e5c21a897904a632946ca83d505ea103c2768ea3024a06240c5881b10d20b0c3aa8b270dde2f241fd87ff100a21ec3cb875511a6065c58283db09262d1c5488a6b170e0edc3618cb90cf106165558879064d01c60c280430f2e01c20c2ccaf16ee10d40218797037a0e740a98f671e4e383c5b88a3509520a7c7cc81850e4a059c0b182a51a26234c30f83bb0dfe312404c8c470ffa17bc28c80af0d1a3bac58282291b06080c7bc86ef17aa10b433c422996e2212c2d2839b0f7e100c1f542039d3633ec42780cb083207dc4e2812d12f2283447b85891bca365477f8b7105ea)))) (q (q (ReplayFast.packedGroup 6 0x126c1418b050be6056c01683c5014204c409584a3032a090c04c80390bde06741ad88fd1945028605685e080a32dc402780050bfa14dc296808f1412258446e8a0704ce3c9c43e8a0b1c1e213c0358d8304c210646e78a1f12f2376406183a100ba2dd42c48797160a17cc51a8f671f323bfc7bc82c1069623646f284ed1dd60e140b088f700a2365417a80bf026204bc26088010bbe18ec40d864714a20a8c4e888231f2222bc43486a3148a3a9405040bf800a01745b88b750be62c140278a0b053e2ac4543849b015a004447e82ef1576000c3ac831515d630ca050c8ad1a2605f2028c29f00a2056c25c83150af20bb463982ce811f013c5588b75160a0c3c4b0895f1a1501c614f800f031901be0b184ff10c501ae0278a8080d32cdc3b6405d800a2dc42dc8a71009f2ddc5ba800505962dc42a0893f055613f41d08541000a0bf41988a4b07922dc423a8a0f0009010e7578366805b06cc3e4815680232dc44e0800505e20b9c27e887d06fd00160088b75019e001200ac8d312722a945f140118022010c0ee81df000a2dd45b888d3038a15a2008c043000a085c5ba8b7100662ac439088d3169a090441e816f0ad2217c5bb8bdd074234cc3c187c1035a1ba43c787670b8211a2002cb7100862dd40088015000a075c594879910022f1c55886e30d1a316c12c86050be628e429484c10d62099c03d80e70b7a1db2002c015000a2dd45b888d305f60e8a014c8d302010056027802916ee00540088adf15962b4c02184ef09e2139c2718b7503ae2f1c3cc8b710642272401685f313920e8408f835d09fa2bac20d842b12aa0d241a281e7136e0ada016c6ef1552234c549802d090e27a45fe8680802b3de4008804f15be2b2c02184ef09e2138c00283771d5e383c74d884f1b9e0d7c4e2863516ea075c13d812d12f232941ea8bc70f322dc40148f99032e2d1c5bb8f2706420e844e485f300ba3d9c5408a351b060054751812503123bac08f835d09fa062c40d8aeb083621a43238955115e079c7c8869d00de090c1ca84831ed6076202ec5f31382065c31e8611022626cc44b404f96ea013c053402d960600b2027cb7100861e645ba8005002200a402b804f160a17cc4e08197133627cc0898897155a157c36283d6809f28d47b38f27160a17cc4e08f991ef213bc27884e306ee3abc7078e9b109e373c1af89c50c6a075c13d812d12f232941ea85891bca2f1c3828a811b06005475181250312062c40d88690c8e22bc7c8806f072a3dac2198947115a047c1ae84fd15d6106c225895519c2079c4ae869d05ea090c027402980860484008c46b00222dd4035800506ee3abc7078e9b109e010c02e8dcf06be271431a827b03aa074c008899d16ea1e645b880711f322ddc79380691ece2a046c18261143e37644bc8ca50302344c0144069832e2c142f989c1133a190c4cd811300d22ab425080a080bb00440218e0f000a0ddc7578b750f323a6c4278b711bca162410a89c50c6a01c402e8a811ece360c130841905ca25e40a94071802227ba035c99d014d01764698b7713822674321899b15260b1c243811300d22ab458c86cf0da21c02014c08f017e0f9a008c46b00862dd45bb83a100d62f1402e801103aa0e84582891710fa0aac01480a2802300141bb8eaf1c1e3a6c42780111502360c130841903ee271431a804300d6373c50f8979194a0f545b8879916ea2f145bb80711ece37640ea81d31a263e647bc8a35017e365417a808f01a501ae5b88b751a2600141bb8eaf1c1e3a6c42780111502360c130841903ee271431a8f991562234c0cb8eff160a3794172858912f232941ea80c102d627f448b83db1e4e25845a3826710522a247b38a911b9e37642768ea3024a062c434806b1b9e360c5ba80430f3233ec5b8831d0812094c6938d250d62082a060c00506ee3abc7078e9b109e00445408d8304c210640fb89c50c6a0b944bc8ca507aa2dd47cc8b711ef203047b38a351b9e376427680d39e4e0f42060cb050be6270444d8a9307c20784404897c80e3234c0cb89c11446044c4f98829168e1c942508527045501ae45689471dea3c1c51a8eeb048d00465ba8b7100862ddc58285f300d6074c0ea878f05560e8404e878f138225f42ae889d002211d41e482a880d700141bb8eaf1c1e3a6c427806b019610640fb89c50c6a05a45b880430f322dd45bb8b050be637941728979194a0f5468983a11b9e37642768ea3024a06240c5807113fa1bbc59383db183a29b44018801067101c67bc8dcf16ea162400288d31c1e010c3cc8b711e4e21a4274807116ee04341f0806900e619c2038cf67146a22bc12e818f086604e44a3884b06b101ae0218b7700d603f452586f480d700145ba8b7100861e6458285f31c1e0ddc7578e9b19f6213c6f280710b1201ac4698b7516e217cc021879910961efc19e869c80d708547bc806b1e4e360c4e284af1ece098431a83c9146a10641728dcf0b5625e46ec8ca509da0f5475181250312062c40d88690c8e22bc0c78433128e22b412986b10d5e09dc2048d12817f03f41d0808b813a1572038cb050be627f41ed8a6d04a61ac435785ad067101ae58285f313821e640cb88d30d0e044c4f9893509b21a7426088490da22a7c0348aee809716f403d402d8c7a043c1284005805a2dd400282db0086) (q (ReplayFast.packedGroup 6 0xf8c14b86f10232016c3b3838109161e3a078c11b01e104ee55889fd00161df41f140e7846e092c0fc86b5065a01f440b40c9811a0324371876b0b6e1cda060cd950bae2c1477583771d5e010c07388ad104203040078f070dc21d2c3328f13097604ec62084d680972ac402580e280e72ac44f9882900e624920a7c9d50cd905165828b4d11a603ec54b8a9102ee281c1fb8ab110aa07441f685650802343209fcb4d0f3e2f7430b413d8eae2ddc4a68b050ac2245c0c282d71231041e5bb813d08f6041a09ec79700322ac45bb8b0507420aac12686b2820f17240f480f5020d04e64348f791ece28d4457826e82531134220402380ae2c143bf83b50d722f8c2db85bd08b20e7c0cc87bd0045049e2758cfc81c303846438c60824b0eec22c40e1944203843324121850a0a5c2f1411f99120672074c80f1a26365407e8893148e1e1440d80e9001d045640d86a310d2003e7bc8a35001d044e77f8eeb06e6294a087c1fb09a90436689880f0a35041e4aa83c90d5a1afc21f41058976177c39b8787003616dc153870b0de21ab205cc24f075e0e04601407f817215d403f40e990d21a8c52984bb0f163c1c5fc847300dd013e01480e90e62013a081cbe910ad04060658d9516c203ca07ecd1306da365426880f3835e28c44a8407f81e601fa07cc2750d4103ce2d18a650ef103c61da83230d2216dc44240e98cfa096434a40e78d46294c25d878b1e0e2fe44a982bf19cd037e05281ea81a711840f540a5814a1182050c0a108c100160028b74817f1a8c5298f131e2a12ec78389b709ae0cec4a940ad912601e2047cf0710d23184056406f8a5e0912035c06b190e01ba016c13f066e023c52e8a791f1a28d2007c8af04ba02fa002c02d160a003c4fe8005122e0f6c4ce85fc819f224c67140c19d5e0b22003cb2713fa0474313800705a902fe42e8a73077102d6180833710ba26f44e88a73146902b645781451f1a193452e891d0c2a0a8a052c84f0afe032a050c36d02ca15fa047cf6b0a9501c61ea8a5480df11e452a406b88f22daa02ec0f309c900ce298803280a3217c21a404f87562dd2021c4f30c9d0036009800c8073074c680403585f20bca019c257032100be41e8bdd02dd003e007802d93560012015cda71b52147c564400f801e2dd2008cb050f2e00aa007c85316ee00141418b75160a2dc43cb800f169a1c8463c8033107a217c194862d0c5e2f741d081f5101203545c785fd035a0b3437482250446087410986d5173e06541538099051207040528532801f2dc40278b750f2e00141418b050be62ac4008899d0bfa2634359833110c600bc0078131025613044bb8a5b0fde20043e987d7006a24fc3d280d9059d003e707884f009e01745ba8005050600443cb8b0516e226742fe86b3005e360c1308419131a0cc44318dcf143e25e46ec80c31dd60d8c7938589093617cc51a8f671f323bfc7bc80511bca13b40b088f7005a0014141898d0662218c1d085fd16ea1e5c24d8b0516e217cc14f82c1001e24fc1ae8b3109fa047c67f8b1b014100b675780790dca295409e8107115a1a8c25d878b17f2257417a8d95005a22e4408402f96e200144ce85fd0f2e2c142f9884b0e1e2ac45f0874109461f4c3eb840b0e6a235c3b9893f0b6e1192008c04f1562383c02e8b750f2e2dc40028283160a17cc7b38f99109e01ac6c182610832373c0618dd9143e25e4047803915e20d8c0088131025604bc25184c110021f7c3e987d70fb6177c2768161005e0cc415288630ae606a401a89fb00160b3c3b484db0f1219243d2402f9e4e0a0c51a8eff1ef201c4021863b1036191c52882a313a2208c7c888af10d21a8c15e401180ba2dd4582879700722bc40478a0b1c1e213c0358d8304c210646e78a1f12f237640618589009e001424d8283146a3d9c7cc8eff1ef202b40178f2700de0cc477580111d5e0bcc47b80511bca13b403c82eb1de602d4456831d1a2501be793802f1b2a0014047805d0936013c0568b75160a1e5c01c83631416373c0358d830742383c2c48b710be628d47b38f991dfe3de44c6852d0a6e3bac03780be80a300145b887df06f228e412186d4802301745ba8b05009e1e5c1b183a1000a0b04002849b16ea2c145b885f300220d7455d802500a101be5ba8797000a126c1418b71053e003c46c858700de272427e811f01432aec0ce802703ce1312028c29f19fe0c64113819c805f01745ba8b05009e1e5c0478e0f109e01ac6c182610832373c50f89791bb2030c5b88005093617cc51a8f671f323bfc7bc89a902b600b445c80a110223bac7938051066200bc0cd82f309da23dc15c405187420f1201cc04f011e28245038e0f109e01ac6c182610832373c50f89791bb2030c5588b7100ba2dd43cb85f3146a3d9c7cc8eff1ef221f44b088091e4e099c46e85bd150e01441798039018204c409784c11002177c77588f70c76206c3238a51054627444118f91115e21a4351807909da1f543ec8c648183013c7cc805d1ece2dd4035808f10fa28244048a0712c2099c46e80050bfa14b429b8ab1150e01446c18e0f1b9e00e46ca8f270742162424d8a351dfe3de40568eeb017f02fc5fc81cb192902fe130884f0832030c50f897905e623dc17a8eaf1bb2083c449807914aa037c13f403983522dc41d08797000a) (ReplayFast.packedGroup 6 0xa8447581a2805300645588b77000e08e40aa88d30096102c54d847d101e00a42c48de51c1e3abc6ca825900a221ac42c8c11146e043c0fd8d1303ba138c2778dcf02ca0db405080c30aee08f417986e507420e0c74d83770d1e2a4c5488a970d42360c7b3856f0bae3c9c18f88fb0f6e09b47758413160a0234035895302f6206c2928da710d2257445689470a920384016866b04ca199467e8eff0be629da025cb77000e1172014cbb3000f00645588eaf04722ddc6ca8589000e2d341bb84211ece214c77f8eeb0196021423080d3074200a450c81771b0628241f38f27009e3a6c026887d101206a40548019000e1c84558885f005205dc504804d101216f43b386f116ee2d344698a0710a60e8443e85d9071a06a44b0804b03920aac21080851432013c74d8f271b060f9c0cf8d950196034c2308eeb1dfe06841bb85891d5e086c110807d16ee0e8404e80a316b602ec2e4407d825a130c31a807d10c6026462480bb108d02a626684c30c6a02a414e810a815337946e78697008227543c280bf103604e203ecde5146a3de47b3807d04da112455d80030bbe2fac336851313aa00ac4a88040809b2ddc00380190842214c0428ab1169a00a450c872111a603ec5488a97009e3a6c793856919fa0e844078a351ef2365406580d308c22c147758eff1ece217c2c483991692020c0398de5025a010c2618041009a053a021c01901f900a64298b770742001c0428b0500321c845588b4d0342234c42f816907921f94525802906660cc406a8399140e29a40548007169a00645bb8853160a00a406a802f19fa0ccc5a483771d5e36540658461099a034c3f28e9b098618d4793880f0842021451a8f791dd63bfc3908f6710be162408386510cfa04146f28d1301fa13444fc80411036275432386a310d222bc0c78c611e0e254c35083051b9e010a054c0a902d22c144698019156208e45bb82df08f61e3c085812b0b52153c625803d0d2213641da81ef018e0fc435640a9871e12240418003113a32344f285eb0095020e04e87ed04b500a65bb87e5010a00641e4816907422c143908ab1169a0684469885f0f2e284c1f787b708f6020c4b0895f009600a40548a69001604ec2de849f089a112c3b581ef023d02a60e48a130742068442f81b7010e17042de8199035a2c843fa81310a9a02f4406408396ee0e841f7847b14261edc3f28085003210841e48169160a1c845588b4d0342234c42f8797047234cc2fb8b4906c629a404180a9140e006455885610b7a012c09d876b093e113464481ef034d02a600581ab0bd61fd41ae8c8d02562bac40f408784660e341e48169074208e43b3876b0de232241f186ad17d204241e080a90f8d020e469872110be20ec328833d0cfa19540668b2b0e6a1cfc1ae80dd086d013e4c68331010d001e3cb85891d5e08e45bb80191b2a383c1bb80070e1e1c94391871d1b06118c6f28eeb01960f9c4298b05129a20242308083099a3bfc28e8f790c6a25e4793804f066228d404389d50f0a373c74d8eaf0d2e02fc44988690d4213a44a986471e0e21744de89d114e634a463080e109761e2c290404f9e4e383c00c8d95019611840038725099a25e41bb8eaf010618d4391871d129a3de44048797160a14744298eff1dd62ddc11c8a37074208ac12b86f30e1e234c19081c905fa00841c687b708aa2754505830f14d6013c7b3866d00c202b418140878716021c1f940ad9a2a04bc149404f91360fe41fa867a800f234c1bb8e0f0f2e162400c8ab11d5e08e45bb8d951dd6214c5828eff1e4e039c6f280cb08c2013c041812d081618d44bc8a91152e2a4c7b380070666245c3598f79164628d40398dcf0cda1a5c0564007946a234c00c8ab1009e102c5498f671e4e214c77f83771d5e032c04186351dd6383c5bb823901ce3654230812d12f20e8417e89d50f0a206c74d83210f6e1a3c6c183e7152e2a446f28b05101e1e5c2c480cf168e01cc33686a31ef221a43778b27016a344c6308f0712a61a84449895101e60ecc67e80c50be6001c33c88e104b2032462d40cf8f0a206c7578313001e3de4434866d14a63c4c78a84bb1e0e26dc26b80f912a5032604f884680e7023460880c8809f00646ca80cb08c216245bb823910a6039c6f282091e4e0e8477f8b051dd6234c1bb8e0f15623abc0b48cb70d2a1f9451b86f304ae3a6c4e2863501e20ccc19889171ef213344bc89d50f0a013c53680cf06ee01cc23884810231033e1f9841d071e0e3422a8491079212242528d150d4621a42748647019e2ddc00c83e11136045c08d80da819f3d9c4578dcf019e063a027c8530fca3bac70780191b2a032c2308169099a25e44ea8b0516ee08e407380f10666245c1988797146e3a6c65b8de51e4e0e8477f88d306ee162455880d514920f2453481a1023212241c7804f0006227408d89e4819f1a5c067411b921227fc0e34119946a3de47578d950412383c4e286350f0a3d9c40d864702d228dc558847b0f1e04ac02d8dcf18960f8c34b8c8311261a8c350886912a622bc7838c61031d03c63cb801904722ddc0b48a370d2a095c37987e5196e0e8458288d315620c841f787b708f6120401083c1009e25844af804b027604645368ad101e21bc437783e282331204238847b16ee0e84582879700322ac41ed8b8f0886))) (q (q (ReplayFast.packedGroup 6 0x341ce836512c60a7c285850309be0b64169834505c60d3c5828057013e310415d84570346079c4aa815d00660052006c00116ee1a64006800b0f6a001c1e58387071a0eec22c81e7074a0fbc34d8503006600540ae810312a9005625383090029005e42f800b800e00041b2800a802b165412486d880172ddc003832f047208b412c88d307961e5c010400791a6001c00c80150002002c14f87b50f2e217c346851916ee0aec04f839d068a1b2c152812b09520a6419888630e4208e455889ff143a102a00ac00b000e1e5c000823916ee005443e81b50d320724169838d002e004c0b183cf004628dc3aa401796ee000400a81b5053e001c365885300161e5c02586ff0a320264346807c802b00045bb800b09520a7c1ce87e10d96001c4298b050f2e08e400c891706c6012c00b81630fd60f3c095805b045628dc016843900b20aec227809f0e0e0d1c0f88025104e0ff42028287102a1e040a681cd0515001e5bb8001073a0a7c01c80070d9607fa003cb770002002c00a8b4d00721e7c5828959106a28944c98a070aca01ec0d482a5000d00565bb8001047228ec2318163054a00544b1848c8017234c0054023853e08e4519822b0de6016c12b8076801700045bb80191b2a008c6f285890f2e08244298eff073a013443e80490e422d3442f8f270fc21dec34c83bb12c63bac74d87c314460e341c382d9160a25844af8f791ece28d4689880f014204b4261804f10a62ddc0008023009a01243f08e9b003236542c48de50412344c050812d09860db44078b0510fa1dec3e1829f169a311c0db802f1b9e33f434b864f00820c14506800a809f1bfc59881ad1012013c2898505036e00ac017805119fa134407e8041141a19b452383050f4d013e3e1829f169a21f41a2804f013e1bc42648ad500a72ac46854049809a21f45bb8001073a0064011879704721dec34c838d070e25844af82670092058c3f58067045628dc029805b053e1bcc12b80770e9d01260268b770002257c00c896104ce365401185891bca082470788530fc23a6c4e2887d12c60b4c34c8387071a3bac3bd8f27073a3bfc37f806b025a25e45068d13101e02641b68dcf0d2e224c523878500162aac64f80490dde04f42058f67053e2d045a38d831522206c623834d0bae02341f486a310d202d46308f0700de22b4327895d19fa00ac062825717a101de224802d1709002e5bb8001009a3bac4298eff0fc23a6c523809912be00644b08267160a21f434c838d12c60eec3bd8f27073a1e5c7bc829f0bde311c289850500162d045a38a3500ee099c58282391526226c342887111be0ad448887b310b625ec48481a30b36253c3fe80d703e62d3c0c3838080ef3d9c3368f1512d626dc42d8ab100ed002e7bc8eeb1d36291c4af896104ce288c5c78f67001628d4336805100fb09641834077952201ca035cdcf055d014678a873712d61a0c2cb8a6101560b42026cb770002214c1ce801900461e5c11c8b050d66245c28c829f00ee1c845a6885f118a21bc50584a9009a058c095806b02c61c8402786f102662ac4347840b10e61dbc54d8c8900a101ae1c7806b0de20bdc558840b10e61c643b7404d80020a7c28c8b77009901de000885316ee0e745828917053e1e5c3598519047212a403e81630fd6019c095822b00b600b4558843d08721a3c22584b5004a227420383ff07fa10141ec8077029a0f041088b8d1a1101f6000885316ee2c1414f87970d661464026406b8256058c3908239078e2ac421e8439042e1a3c205844b004a215c54d83ff00ed01461858476809f058c14f83c7087a10e410b844d08960c24612404d8d96012e15289d7188e1bfa016c4a7088e0f8a011c00116ee008c016891905b20b4c01c8178805b2c145bb80010072001c014402380022ddc4ac80150f3e2d3409a886f0732146401c802300531b2c15240238002282c62c803916ee04940f38091049e187c23b86ff012e087a00acb7710fe28ec0b182a5001b2ddc0008b0512b2001e1ce89630d52075404d819308a100065bb8007065e0064014872115622ddc00a879110be00040f887b501c61a3412a87488003006400a80291e4e2ddc46980070002203c1d0898d063e1edc1bb8eeb1d3636542c48de50412217c3908ab11d5e2d3459e88c10d1e15a4065819f1ef23d9c2858d8319fa118451a812d1b9e130c34b8635008232944ea8d1308120c14350806b12a6206c00681e705f623ac2db82a11999003622c87371dfe044c047400196ee292c0b4800711f60b7c333825704d6194c23d8471063e1edc19a83a10fca0c9400c802910be1e444698721156208e45a6805719622c14285807f00020f0401183e30886003404380ff052e17044f68aa2802b2ddc469801900521c840038ab1009607c41d0809d082a00b439e8015160a038c2c08663081608bc1fb8855028a2e74103404b800e2ddc4698029156208e40258b770472001c0b482fe80972cb450383a1063e0bfc12781670046028c026402d813a14441278c0a801b142c1d088d304722c7c329850304ae012c00680990a02311c2f789b1136e00b2026c1db012e03b2025c78f092231dc25281728053001c11c8b770f2e055446980290e4a116c51b84ef0043015c010402996ee001c11c815511a61e5c558804b08fa00a41e58020805b) (ReplayFast.packedGroup 6 0xd5413384470275004e5bb80010a7a267400480190a8200bc008802514123bfc3cb85891b2a344c050812d1bca0db4069800d1b06175c5118f67053e15e47758b05073a14dc296895508860f8c28c83630016202474d8f27098600ac5bb80010a7a1e5c4ce85191e4e00240058b0506c600644aa80111b2a344c050812d1bca00347b3839d0a5a0ddc00980191b2a344c1b680d31d36130c5bb80010a7a2824404899d00223bfc2c4800d1b06175c2a08eeb003e25440208007141a08d452380711036003c43486a31e2a33a44b4896b1276165c1684013833a009c0098099028217bc0a18279072613e420d402785a61bc411c839d053e1bfc431812b00b600c411c85370a5a0cfc1a98279004e125c1c48249097d00c61e9825910be08c2015c37f0f6e0e1c01589510082001c5068a470f0a206c00788690d463c4c78a8ce912d626dc0588597076a0b42010c87d06c617ec2218477088e0082017c29f0a2e097c21f813701710096000899d16ee2c14004839d053e03543cb8b8f00e9008e09181331a321c6a010c85701260924684401786e20342006cb7700021504540400996ee000429e8541133a00646ca8eaf15620ddc469899b1ece003443e800900763a6c0108eff12c2257c793811104ce343450485bd1dd6203c689836d0142034c00b80310b92027401280b703c5005e6f2812d002e16242618e0f0c6a167c42f8cfd01c603f402089d5194a01c440d800f10d21a8c78a896900a1005e1bb8eaf003236545bb80010a7a1504540899d1562266c004800d0042234c01d8f271dd6344c1b680d31d36271431a8d831ece16240508eff006e3794096801712f23c5467480e912d6049a010cab1133225944b38997004500260068b77000214f42a08019150208e44ce8ab113363d9c6c188d306ee3abc29b852d1b2a25644b0895f1dfe3c9c0888a091dd6002474d80211c1e08942cf871b19fa01846e780cb014a037c50f84c30c6a27e440d800f10d21a8c4ea81750af50086004800d16ee00044b08019156226742a0895f1a1a06a44ac887d074200842e48025005e0e840f48397053a015402f82e0805f0dac417402186ee3abc0048e9b00323654689836d01a6271431a8001133a2ddc29e85411502360c558899b1ece00344ac8eeb1e4e1624050896112be34342de88d301122a5c54882671dfe3794096897901d233f44e0859b1a6a005c7898f1500e625ac4db886b0b8a0b42004c01916ee00040068b0512c22ac44ce854112be34342de81a911a6044450580891522099c4ac887d150208e41c5828311f2240c47e86a5074224ac496897b06fe1b0c150811d01020b9c17188b509f6000c13489df06562bac004886b01c61dac09d878d12a900365bb80010a82267429e80191562266c7b388d31b2a1e5c0168eff1a260284010803b007a00dc0188883140e3bac006872114ce099c7078691035624ec6748025025a0132006c0191b2a2ddc000899d0a7a15042c48797005a344c407836d004200ec58288831dd62bc45918e9b01a602841d08eff1562266c7b388d306ee3abc205800d15222a5c6f2812d00e6130c31a89f9002e383c42f813f19fa3c9c021881b008200ca012c3a10072022a00bc3771d5e3a6c6ca8d1306da034c261863513f2266c7b38979002d008600c8d951a260db406980a1005a2ddc4078eff000214f43cb8541150208e44ce8ab113363d9c6c185370a5a3bac582888306c6282c02487250e421c6c707806100422ddc000853d160a1e5c4418a070032012413385eb06ba150454085370a5a00b411c899d1562266c392871b00c21c847078a0b06c63bac6ca8d1301423bfc7b389c10e56009401783a100721724127809d025203d401f8532805f04b402685eb16ee000429e899d160a2bc42a08a811a4204c426085c30fb6192c5c5402199fa00bc02e8979006a27e4010402f8a6e14b411c871b00c23bac0508eff1b06150429e899d19fa034402e810912f200bc01a804a809b25e46ca8d1306da034c4e582f3009727e400b403f955e00fa024cb77000214f43cb899d160a2bc459188831dd600646ca8d1306da034c050802d0742203c77f85890a822ac44cd8f6711a60ddc757840b001a2a4454b8de5025a01cc024838b1d36130c31a89f9004225e40208e0f01fa217c09f8cfc809300044ce801915622ddc2a08a8103421e5c4418a0b160a0d8c11c85370a5a1a940248e0f044a217c09f852b030603440a48131021207cc14b84c117ae0364470404980322ac40168b77000214f43cb899d160a2bc459188d30a82102c54b8a9100e6365468980a1074200340968a8113363bac1b68eff1b0609f47b383771d5e05c44bc863513f201241ec88fd002d0126775802d1dfe00645588b77000214f43cb899d160a2bc459188d30a82102c54b8a9100e60ddc75783a1001a344c1b68a811b0609f40b8863513f23654050812d12f23794407858913363d9c67e80fd112601e46e780c0806706c4007402f8472126c0908148805b2ddc000853d133a0042011c6331a1900864ce838b002f275400acf27022900363f38082800f1624000899d0032365444983051c1e001c086400b96ee000429e8b0502fe1aca003c02f19f900065bb8007065e002c0038001001a06fc3e1400d96ee000434c8387071a0eec00b80070796)) (q (ReplayFast.packedGroup 5 0x26740538b770002004c55e800314161e5c0124003802600045bb800d0472001c01b800b0006227400480070a0a009a004c00906de21f4196833107b2218c03280d080132ddc00080130a7a002c0068003113a26740088007006e007400d8009094e2c1411c839d0a6e14b4405804501ee17d407582491a22328c00b875880172ddc0048343000f004c55e8019000226745bb853d0a823bac582800d0472360c004839d053e36540108de5000616243cb80110412227477f802513e63d9c003836f10fa0cb41988f2706c60f644318cfd014a04b4005895500b22f5c6898023101e1b2c080819d054a01040f98827062e039417c8e9b013e28340748e0f0e42217c14a876f0ff6160c470400b971a0d1c1b080af01660acc4c2400796ee000429e801900262af40108797004a2824503899d002200340018009094e15045828239073a0a7c29b852d002a14641b189611012099c4508a8700522ddc000853d0f2e002428c800b1d3600646ca85891bca082468980a1025a130c0068d830bae0db44ce8f2700262af401289f31ece004477f84a70a823bac29b852d003e25440208007141a291c3c2881b001e21a43518f131a2a0cfc1248310805300a442b80930492143a014c1a9033a07cc13c8281069a027c04c8c5b032a218c40188e1025628742d7858500d10056000899d16ee14f40108011003215040098009073a108c55e8797004a27cc7b38eff001a000c6ca85891bca08242538eeb1b0609f411c829f0a6e14b4139804700b206745fc8147024604cc0a88461025a344c3658c470bae06544a882830082001c74d82f9148e05843c280291a2a0052014c2491831009629e8541133a0f7c685895f110500865bb8009007200a4000899d16ee150428b8009053e04dc006803900262af41ce802d008e2eb40ce882704e625844af829103523432009c02116ee0004004829f001a08e40098037004a0e741ba832d0662218c38d806300da0c52012c579004e00044ce8b770a7a00940088013006e079c11c8009073a0a7c29b852d0886202c084802b005e0114436402f868a027c21c86f10f2e2c1433b87f111c22b5444a89b108a500ae5bb8001133a14f42a08b0507be0c3c4af8052804f003401b800116ee08e4004839d0a6e14b402280f701de03ac19f82190e3601b410081c2804b004c5bb80090685004e009802191a60082009c8d3002500865058b77000215044ce853d07be2c14187814a802700044ce8b770a7a2c14004839d053e14dc2968797002200845bb80010a7a26740048019002200945038797160a0e7429b852d0026161c42b809306c6096412485ef12c2) (ReplayFast.packedGroup 0 0x65ba80050002))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1465, ReplayFast.get4 done.1 74, ReplayFast.get4 done.1 0] = [0x4000000000000000000000000000000040000000, 0x808000420a000008080004000000000000090009000000810200084000000, 0x808000420a0000080800040000000000000a0009000000810200084000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000000000000000000000000000000040000000, 0x808000420a000008080004000000000000090009000000810200084000000, 0x808000420a0000080800040000000000000a0009000000810200084000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 1465
  · exact hg 74
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000000000000000000000040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000000000000000000000000000000040000000 (by simp)
  refine peel_all [30, 158] 0x4000000000000000000000000000000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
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
    exact (j16.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000420a000008080004000000000000090009000000810200084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808000420a000008080004000000000000090009000000810200084000000 (by simp)
  refine peel_all [26, 31, 45, 52, 59, 84, 87, 100, 103, 158, 175, 183, 205, 207, 213, 218, 235, 243] 0x808000420a000008080004000000000000090009000000810200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000420a0000080800040000000000000a0009000000810200084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808000420a0000080800040000000000000a0009000000810200084000000 (by simp)
  refine peel_all [26, 31, 45, 52, 59, 84, 87, 101, 103, 158, 175, 183, 205, 207, 213, 218, 235, 243] 0x808000420a0000080800040000000000000a0009000000810200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])

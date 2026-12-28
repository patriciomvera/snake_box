import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128649276))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e638c59873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc8250)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc758723e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1171b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe2dbe24e)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6589b)) (.fork (leaf 0x2022043c841) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd5da4346)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x72064)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdfdb824c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1161ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd259d338)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722d452895) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x128820)) (leaf 0x1181cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xa213c2684b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd9dac248)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f4768dd)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c828)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 11 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5a034)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe95cb252)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45788f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120810)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe3dc024e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd7da8248)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf0dda256)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13e2744d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe0dba24c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd45a1246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10c15f) (leaf 0x121892)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1101e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1422644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x122814)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x129822)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141852))) (.fork (.fork (leaf 0xd219431845) (leaf 0x124818)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1161fb)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x12b8a6)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2344580d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe05b924c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x123816)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10915f) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x10e1b1) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12589a)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xf3de0258)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b859)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xea5cd252)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe45c124e)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4d897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd8daa248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb9d6c236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x10a16f) (leaf 0xf1ddc256)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12781e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043e841) (leaf 0x132834))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4b81f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xee5d5254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b235c6a899)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x16e2d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xf5de4258)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x87)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225c4a889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762744d893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d4598a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0x20220430841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x114a27)) (.fork (leaf 0x14227c4781f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd65a5348)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12b826)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x79072)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b22844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdfdb836e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd2d9e33a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15229c52889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12a824)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c71863)) (.fork (leaf 0x15e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba16c2684b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12581a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12c8a8)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd159b244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe9dcc252)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d432855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe3dc037e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd85a9248)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb956b236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf15db256)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec59893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe0dba372)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd4da2246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1111a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc6250)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1111e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e478881)) (.fork (leaf 0x1d62b45588b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xf55e3258)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746689d)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xdd5b3364)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122894)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63cc758e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1298a2)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2cc52895) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf37c)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x124898)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1181fb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf05d9256)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc59893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe05b9370)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x123896)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121812)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1121b1) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x142854))) (.fork (.fork (leaf 0xea19422825) (leaf 0xdb5af24a)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbd5732e4)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021c428831) (leaf 0xf45e1258)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a83d) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd1d9c336)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a228448889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xeadce252)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xca58d240)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x11718d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c1380)) (leaf 0x10d1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd95ab248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10c16f) (leaf 0xf25dd256)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1141b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe25bd24e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043c861) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0x102159) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22a452889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d53a8)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b235c6a859)) (.fork (leaf 0x101177) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239c718c7)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x85)) (.fork (leaf 0x1d62bc558a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12d82a)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x281430e80fd0c350b5e16b8a0486030c0450243318a32137216bc10101fe186206cc0d905ad0cbe49b8ac712690ca6324864d143d0c76717839b1c610c6e73c842d1cf50c1e74481611d150c0607a80f70c310bbe3fa82ee85ef27444fc42f58b0a2a7c2c342f38326075a178c5ef12790bbe3f9814a85d7152c54f854885d303ac0a742e7940a186c554861885cb0dfc536838085af04d40a742d390622b0441542498492283a167c7f902950b2e0b0844a8593281424f89470c350b0612b825102910afe414812f105d0ace0ab868b0b6616b2158c999130d0a6e50580e503650a563308667048d0a4e2e486388523055c2d985f50b590a263c18828850720c455b882e84e726bc3ed882884e31c8c3958a1e84df26644ce82c4849f22d445b814a848f20e4123424d862a0bec125c2b5056e0522124c22d1026091e41e814e847f172445b85ac847b190c552863c84731f643ee814a845b283c4078135102508ae1128227855a0aa40a4422584b60702111c2b305620522110c29f054a053210fceab1d75068e0d18cea843b068c674421b8346339a10cc1a319c9085e0d18ce282cf059c5fe421582ce2fea109c16717f108460b38bf6841f059c5fa416f82de2fba106c16f17d9082e0b78bea83ff05bc5f441fd82de2f9a0bac17517a107de0ba8bce83eb05d45e641f182ea2f2a0f7c175179107560058bc083a7060c5b741d183062db20e7c18316d507360c18b68839705cc5a6417982f22cf20e4c179167505f60be8b2e830b05f4596416d963e06140b68b10838f061458641c5847a28420e1c99909da1b0a0e0c30d05f506e62e186408353191c2da8620834f166c2ce8a1e834b33f43c28cfe8347337c0008ce083432f4c2db8bd4833f22e445d814a8333275c498413f827e188a011c277004609fa0c6ca050c422a2c30f417f968a2d1c0bbc4ef141105d65e28157178d05be5f18be50b9d05ae5e98a5117a905a65ff8c010233046450285f082cf2fc40ad8bf2817b2ecc5d88a4b1711027605e8b9c8017002c5d68b9d02ca002c0c08183175a02745af8b6f1702002c0c18173175a02745d78b95172e2e245be8b6d031a2d720b2cb7314922dd204ecb9d16aa28f45ab400b833202740c18b7103022d8c0bf8b5302f22d0c0b4816702d605bc0ba816500163ae475b8ad28017002c570416582ca2bba0bac17515f105be0b78b0682d705ac58b416782ce2c9a0b4c177166902760c1818102e605e40be8b85170e2dd45b78b5f16c22d5c5a78b3d165e067c0b68169161e2c445858aff013a2bf20cfcb1f0ad62c6a0ccc183030205cc5cc8b9b171206245c08b6f16c206365a68b4514762d1a0c4cb8916e6290c5ba4185830a2bec0a88afc830b05a457f418396ca05645b3418182e605fc5a841738302060c0b9816d02d22c845918b1b161e2c445858aff01122bf20c1c17d166106060bc8b3e82ff05fc0be8177166505fe0bc8b4082fb2ca40018b2a82f32cdc0aa8b3882ef059c0b98b2482cf05ac0b38b1482d705bc0b58b0482df05d40b78af682eb05d40bb8eb71d6a2b420bbc00b15bd05d60b28aec82e7059c0b68b1282cf05ac0b38b0282d705bc0b58af482df05bc0b98eb51d662b3a0b9c00b15b905be0b28aea82db059c0b48b0082cf05ac0b38af282d705ac0b68eb31d622b320b6c00b15b505ae0b28ae882d3059c578816902d63abc7568ac882d7002c56b416982ca2b920b3c16702d23ac47578aca82d3002c56c416795ce05965008ae2801727f456a400980122a24005416380122a1c005416180122a14005415f80122a0c005415d801229ec00540078012299c0054005800a28bc003415b800a28b40034159800a28ac0034003800a28a400340018002289c00141578002289400141558002288c001415180022884001414f940627fc50d414d940227f450c414b93fe280c50b414993fa280450a41459152002a0a1c799000d04de3c98006826b1e4400341338f1e001a098c78d000d04be3c58006825b1e1c003411f8eca000a087c761000504163af80028207179400341018bc6001a07fc5df000d03f62ed800681f7176400340f98bae001a07bc5d5000d03d62e9800681e716a400140f18a2a001a075c513000d037e288800681b3143c00340d18a12001a067c505000d033626d80028197136400140c9899e001a063c4cd000d031626580068187132400340c1898e001a05fc4c5000d02ee2618006816b130400340af890e000a056c4810005027623f8002811311f40014087800e11ec0024085800e11e40024083800e11dc0024081800e11d4002407f800e11cc002407d800e11c4002407b800611bc0004079800611b40004077800611ac0004075800611a400040718006119c000406f80061194000406d88b20022031c44700110186222800880bf0fcc004405d87e2002202dc33f0011016619e800880af093c0024055849a0012029c227000101461108000809f085c004404d81fe0012025c0fd000901260688000807f0214002403d80c6000201dc061000100be02f8000804b016c000402380aa0012010c0230001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x74c753436986d239842208e5686d30da473544398872397c2208e5488730da47344427884e39742208e52884f0da4733421d843a110c6f3421d82ba37d210dc21b0886379210dc15d1be5086610c84431bc108660ae8dee8427084c10c81a51a1108662238d168427111469242118422084c0d28d068427111c68a4211888a348a105c20b042206946824211888e344a105c4451a4107fe0ff820b034a340a105c4471a2107fe2228d1e8347068c0ff8461199d07fe2248cdc83e308740f88461199907c62248cda839b086c0e68461199507362248cd8839308640e48461199107262248cd6838f071c109809117b6082a0e3c169180d06160c2821103fe07c45ec418582d230120bfc1cd087205fc0e48185038e112a1f3c83b106e0f9c12344198c8e1062069c1570692035c0694411940a192c21342f782a21042172ca1107320b92114c00104620d1c114400980120bda26ac1550661134e4a08953126d06a60d48a04847f055c11f44d18a9a2a542a9445383b229640ee43bf8626058c1df8452899f13ac0ac86f310aa145a19cc8b70671133636d8a0a89971b6450544c98daa282a263c0070eb913163118a04858b0b1450744c380021d9a0afc15f12dd1306002879a897f058c22944bd82b2145a25dc815141d12ce4088a0e895f000411444ad9026283a255c00309a50dee1bd8a108953055c06942c38586283a163c2c7141d0b361668a0e894f056c2f3406582aa0192252c151004d0e0e1c18a1086f30de4508437f86fe28421bec37d14210fe60af83f88947055c2d641ad835a282a0d7c1af141506c60d88a0a891f187c50244898c322812243c6211409121630d8a0488e7058c4f9429d853a28320fac00913f1073e35c8a0882fb055426e4165940a17bc4a3861e812307d40488bbb176216645d9409188e6073c5ce8165039e2e74239809102fa2e3c5bb81cd087205fc0e481850896071c5848a33161505965c48b8d02ca05f2048cb7301222dd2241cda1073a368a240ca0909da26642db86b8828f051c50240a3848a09ca04fc0a3013e052223fcc350c9e30da23ec34f029106e632381b888f708f407b864b029d11e64288855143d11de4ad8939157224c2225c44b1639073e0e78ba486370c6c73f4475863639f2239c1cf174d05fe0bf8b48887310e45ac447192a624e2237c253141911b672c895d1cb511ae6a782a71aa111a664486e91915119e6d0883f1b45119632e818b029e118e002814c88c333140e88cc288bf325c64c8c89191631f45318c7488bb1b4c50543dd87ba283222dc27f146209ea22cc23b141d115e05281e288ab265c4c98a1e88a328444cc899d141e08ec1bd444f85fe29cc17c4299907620dc50f4207884a0dea086c3db021a0eca0eac5f50bf6052a0e8c2070e96282a0e5c1e903b106260ce819b0291060e27f85848303173431c417585aa20fc5074173853228320b7ca1106960eec1bd416b82a212220b3c6050bfe052a04eca0b0b8a1b8c36b400b82d6113c0b3816f02f22f840ba81d10396002c0b9818103062f045d88bc316e6062404e8b75176614ec5a3409d969a2d8404e8b751766155c5ab409d96de2d745b68b83172a02745d441cb83962df40ea80bd172107460ea80bd03a22e545d5800b1785113e0b48c0a82d7307c60e844f181a05ac607444f82f22f74106821503ef05a4604417983ee113c0e78bab02f207445cb444f977e073c5d28b9d177a2ecc5268bb0839f05e45c98b91031205f60b68b7882f305b40e58b7e82db073c227845102f205f4225816c88a305fc5a5444f88722d6a225cb1b09722c62224ccd1000e334a223cd0b000a3432222ca0d1a3209a468d44439bb622946ee44419422393c1e68e508637284418d443b9d36058c74e41d39d46002475241d183962e0c0e9843903022d7a0e5c1d1087605fc0e5443b88722d720d5c1ab141510e65aa850116ad10be0ac814c884f126431144198b8618fa20ac00104b2105220bc9cb128a24ca20ac2310451104e35f8a08873f38bc1cf8e308823146c2488488881f173c28086d10355102e28c851b02950a4e149814a87ff28244cc86ba81eb282407c80f50d750fee35b8a0881ef18e407b863c836706cc50543f7935e22b44c243f58c3a2812067c589019e0fce2c9814e87e3029419682fc80ab09fc0118a1107060dec02a804d02990ede1db83bf14390fbe18a83170aa1024e049809702910f061dc83c11439033e2c480cf0b090fb64078a0e87d710941a5841a87d3251c4a48a11047609da1f3c657143d0b9606d82e487cb082408481da87c719ac3338a1e859f1fec16743df8f3a052a1ecc5c902950f4e28f8872863739e473d831b1336283a1d4c641152218fa1cec84f1092053a1cdc79f117224ca1cbc8b1115e052a14bc29714190e2661d8c50870f17a414943858b2a165c19b4381935e1fcc1bbc78306eb20cc54d882c86e7205c507436d8f060db21b8c3a114390dbe2e488d886db26bc12788dc86d3398c0af8e6486c7297c0ec436184020bca1aece2f1c6223cc47a814e86b7053c3b7881686b3227c141434185fa29dc17c433f8bde24da19ecd731b1105766f4815d1bd50cee742833a860f0c1c747433b860e3a3219cc5e90b920aca19bc9ab134a287a19ac7450e7e1d3c1798a0a8667162c548858c81fb)) (q (ReplayFast.packedGroup 6 0x1a3e25b816a826304c4470468986220c12342c52f0a66052a2f2c9d30bc90596502864b0bde0592148c14b072e172c1484045808a00a2341c135025a20ca2f8ca05029607542d985f0805300a425240bf817e031c2c345858b1602ec2c246779366182a33ac5930936176c339ca930a9919c62ca8597143d19be50781c509da0fb21b9ca9506e519ae27c84d48cd31ca424f82ea85e3251c1784667879a2842332c5950e4a154a32bca05093e251c0ea80fc8b7b08cc32145b18296059c2de85b08c87090c25743238646223c50740c9805a1292062c0c9018a1522098c13111b118ee20e841a8c6f07a408b81da899b282c4d884cc8c6310dc20d406780e6019a2fbc2010bed18be323814e8c5b13fc414462b84ba09643084185878e05b621584be817b05b405e81848c5334bc6a141c38b6a1ca40e1417b986a05ec61b4627848e0dd4141878109ea053a2d8c19f0b61188e2e188e102021902310c83d09ea20ba30fce0f1c45179e4b989711265123e2f3848e8c0306042e686008c3b30d432e8c368c37317c63346199172186207cc4cb01f2117230cc76d0985184e1338261029118460c781910291183e0f4810903b5183661a8655186d16be1198148872b33b40e28cee87270e541c940d19066034441444a38b5e128a305c98b158e2622304c5cd12b60604300c0bf0c81133650586e30999104e07f84128b63052c2d884a28bfb36142fdcd991b5d019e03380648bef048c0eb4099808e0262122c245095d030606080b50b0d17d604d831505f6097412c818885e7080c179405d80ba28722f9c31105f517c624280c3090d17a64a08945143d05960b285e795460fd20bac175029917964af81f487270e4c50e43e583d20f922f1c6e5029d0bfe17f8a7505f517862f485ed0295177e6338c7c85d313fc41782bf05d2162a2eec1d714ae07722c4c58f153616221adca0f0492091c275835a8bb7126c2c985508bb3091c0a7876f0975175e2c884f50b1517561de810c8ba713ec0be43d187a20eca2e8c88b093e16ee27687290a9516e62f78607039628122d6c1e703f207722d5ca0b0b9a13fc4dd845c8b53173c46c426d934609b450745a7878600d413b44cd8b8a13322d2c1930859168638e85eb0e2d044e249816a81e3044c0a440eb81d603c4263459f892e05aa2cec349068e05222cdc27914d609f22c1c4e90b22153a2c0c71d0bf21c5a216c09b085911f61a6847c821708bc25740998052026408584a48aff00b42854527846612ba286c0e90951142e11d83cb04ed14261a98507884a106a216c20103d204240f1426d885a2842093c02b024e1292135c26b04da052208fc67f1411043e087811f11b114167058e248a07382c70f42199bfa374410c44f19b4e36ea277cd7d1b2d137e6be8d9089bb35546b544db9a5634fa224cd2b1a891116224844489b3323c65144d7991e32a2232cc6318f111866318c7e841f083c628416982d230b2226cc131859111e0b48c268887304c6134217842e38cc2868e1c842f085c2868e20842f110c10b850b1bfd110e2218e0c842f07fc10c85091ba507fe0ff85071b7907fe0ff85051b5107fe0ff85031b2507fe0ff84f11afd07fe0e484ef1ad907260e484611aad07260d284471a8106960d281c903fe085c67a41a5834a34b20e4c44d0392137c65d444d88961374652444b8882136c64844418876136463d443b8876135c632443b841e112c629420f83fa083c61e41fd82d207f4614416983de05a460a4027801e00340a880450582009a1b4c655030e1192198c7f509c2055434684fb0661058e39581631112252c4d089f285bf113416f416d82da149a0c2c16d174206142208bb883df05b40f7843b17450c6e1b4831a8a27144c18d451786d2145a2bec5130a2d15ee7158e3e8af338b471e45779c5638f22bace051c3115be7028e168ad3371c10e45679b3a36d22b2cd9f1b65158e6ce8db28ac335cc6c5455f9a9635822aecd4d1ac5156e1098d36834732bc0d145599962068a2abcc871935150e6428c9a8a83321c64e453b98b231ba005c00b189114de0058c468a4f2e840f7416d8a4e05b45bd452796ee2e3a0e9ce9303a5085674881d2841b3a4c74b41f79d223a5a048c0911861071e0488c2e801702440058c3282f3071c60b40918a4e07dc10a820d012205e45ef4527838e306a291c1c71831074e74a81d2860f3a1c183431b9cee0c6a28bce75063511d673984748a2b39c423a43699c9a0da2289ce4b06d110e672484388a23391c21c44279c8a109a287ce43084d143670484438a1637ea10ecdd90439086e6eb821a82bb37540ae84431bc505760ae8df08a1714242858dcf0886377a285c15d1bd914266dc85079b4a14166c785039af613c66b484ef9aa6118669e8447834a34a2109ccfb0425084667c8210841733dc105444599e607fa0d2c217088a111c67881a51a01111e2238d0e888b111468e41a39982068a0f8ccbf03e1073665e81cc889332e40e4421789be085c2248cb708c2331a224c44919a9137e65084dd991a136e63b84d998c2135e627844b9872083e61281fd82d230420f7cbb7030905a62208169041e07f45eb8bb503dd05a60b48c0288832e7c21dcb77171505fe585817e843f2c240bf41d3843e074c21d8ea083a7074c754421f843e110421d8e9e8883) (ReplayFast.packedGroup 6 0x92a3e4c9910f8f1a2c346814a8d2319fc34847c18fee26123dfc26d084a26321e6c3cd1421160e3ca8a8b0b0515d665a86cd196502462ba80910f7a30aa048c09118851ef661a8c3714ba30823dcc09b068114c611882768a5b14b4298814a8f6f20a455e882a8f6b24ec555893080470c3411d80228eef28244cc87290d161dda3d9c1890a1212a23d8cc0f089a281461f8c4102f6308422147af813607a41b1c36303b51eb618b84ac8f2f094c3cb47ab936e07d21dcc3b907a118e60b386388997074410084ca8f471fcc144479d92b618bc2f786448f3717344ad88d882d700e40b54799848e053c3c0883286270c4c50e4797861a0c0a0c0c74503011e5627485910aa11d8e24885528aaf076452281de8a83155c2a08c891916320463a8a6318e51d663d489328ddf14b4298819e8ad32e7435c80bc843b1d6450842198ad20862105c21d043107360e6820a838f071c62145758122311210cc6ef0ae9084e3778e1483ff08641ca817f034207fa108c211072a084c69c472f842234d2384c2111a65086e6e2821a8dbb029c3b1413f894204fa366c72f141101be03a806f0f521cca2dec51d0db90ed63eb84e50769098613082a90b7918663ed87088013257c00445b980fe1b32022c08b00890d5e3cf861884bf180c2dc412784be049a131c26306ad12563d28494852301ec14845ed896e17b23c9c7ef07691b163628a0e8053025c0144185863e0612226c52308991e460e8873d03b5117622e8a0a8f1f080c505478d8f521e9c0a5478b935e263a3c4c76714151e1e1e383c514391dfe452830304ca28323bec05f14391dee34389868ef302a417d47778b66073a321c499029d0d5e1ab86428eeb370c10d477392b603da3b8c7dd09f60a0a3b4c04709491d9e3ed89990cef19fc33b47658a0e02a417f4763815205223b0c49f094209da36ac32b0605125625b86d4822712dc36c8113092a09da36cc4b70db11d7e098814e89c70a7413f44d589c61352239c9a108e51d763c08609029d1d6e0e885dc8eb30df41c180dd079a1212318c1930c611c264cc867f0e111d5e148814a8a130d441a981488a0f141c284835102911d5619683048ea7029c032429180ee01c433d82908adf15a42b7475183fa083c1c4817b18410b6e16d8467141d1bce6d5815d8de636fc0ae474f8a9e2a2c2a8462f8c9618ba16dcda105b6368a278c4f104310f7e3d183de8e9721ec439426d84da2822389c52509c219f43894743822204540a4473392b6059c498426984d22832398ca0b18e611a438dcc7d19251a06502849f0d0109ae053826a80131d34004471992aa257c14c40f99416161407c82e88e2b1fac3f7814a8e271fbc27e817c8e2300ac13b445f9932117c6398c7c8e1f077c51f81d68127052404984a48bdb17b417b43719c5e38c41cf83708b6f32243658c8a8a6f093c29b40dd81ba16dc502470d8dde384a2d4c5a909511c2e274814e8e1326cc4c843dd87ba0f544d788e2858f283c1668a39058d1c1e4718aa511b91c16343899913211c0e508823b00a91c063c184c285e31e8417846ff859e264229bc9af1321037606e8a108a5f0c4415782fe876b14bc2e941958a6e0654505418b876a0f420c3cc35186e061c0c5814c87e716441f9426f84de08ec50846fd84760eec13b4235846a09fa071c0e309511bee02b814c8b431cfc2d0458b83a2080c2c545f3844e17ca37cca0f133219ba1b9ca0f06e612ca289c46d0a2515a635585688433087c35582188a1f11b4287415d8d560572291c1a10a4511161ca8444834b06841ca817f034a3512105c3950415112e0d0817f089632a2108c3950421156e1ca855a838f06840e34179834205e20b4c17f034205a2048c1a1012111060d0817f088107260bf81a1072a07246b5444782fe068422346f782fe06842258ca2841f06840bf820e83fb06840bf81fc83df06840bf81ee817b06840bf80bc887706840bf843b18fd14ee005853a8afb11b42be431b88da0c6a28bc46d0a2d10e623684388a2311b42884575843e15d22b7c21f0add086e355821a843b1aac6e4821c8de7087c70046ef843e380a373c89108e50eae1d583cd065d1b7638f86c68db7047409081488db3146c302816a8daf283c0a586c30eda0fb236ac51b0c0a044a369c12902560522368c6870cfe282c10081de8d93124424a8a05077a1b22367c45f18ba319a366c081096a033a365c6f50de2053a364c117028d1b1e39f86030e2d1b162598ab509591b0e3f387e902951b06152803104f91afe4ec84528d7b096412e81488d7704440e54599976616645d846b996e614845ba46b782461ac610081de8d53281424886818e521212264c203011a0772258c17f034207f41c4847e853b0a841518a1c84830884120829c891b12c4246816a83c319fc3438a0b032a08040f0445d89922abc22e45378d022822005c1a10a6e1ac461086ad0d52002a358c1c700151ab60bd8c0c843f37dc4598df8834328445e98bd5043e0684504421f81ba28120bfc6ad02fe128410f46ad940a087c01c817e8d5737341918dca8d5305e404845d98bb2283a27cc52f09f205f2352c08d0412183a350c08d022a011234fc1170d3b0f541d9469788fe303a34ac09b0be500a608a80288d27048c092893287cb02341f24691936222b44c845338a66))) (q (q (ReplayFast.packedGroup 6 0x1b344cc84ed101a054402c888b050e169a01cc217015a282427689990762076436681cb0d7222b41d683a7075e1f6c4d7805b0072222c1ee8495105a0cc417583ef0b62126c0e7870b01ba081a02dca09072901661478a0c807307640f586cd0bba013c03681cb015e016402d805f007209fc19182ea850f1a2c34686d682d70ee41eb82df084d02b635c88ad135e28241988395015a0f742548a0c815b085c1df83b1075e0e9c1d686b9115a26bc50489990fb602bc14380ad02d62832143c99113ae1aac1438a0c89530eb41d7895b092a052c0ab85c90dba091446c43ef8f8e12521eec7db0f060d5a1caca0b0cfe16aa143c3b907ae0e520b5c331135e148445683ad074e0ebc1d8895b07720f5c08786dd01ae12a42e788d90f061f1c0b381130db20c4c0f286c8821f000425787c702ce0a1c0b5868e815f10c431d40ad842e0cc44cc89af0136148445683ad074e0ebc1d8895b125e2834086804b015e13b44d78001095e09143e3828707ba2364056827f01f60fcc1f740af8dba035c25485cf1026043c3e380af015a18e431f81d10202077c1f986cd09a11ae61ea8a0c8d5707940fc81de8cd702ec2a4457591d623c450f45158cfa19aa0fdc8f3029d076e0fd81da80b30c4c50e827f00b20c121dfc1eb077d0a3e01684a5051e09ea258c4ff13761eda1dfc421077d11b628a833a872b0e54213c31304fd0e5602f839480b709dc13d805b0ef90e561898a1d00b20c0a16fc3d70539087e20e84211439085e504899913b21a1c3ed88ad135e2642097c12f0d721d420ffc2df0d7204bc0ff41a1825e1ae4258417f85be04bc35c857508da068410f86ab072a05fc10b842689bb0b7c26e41a5825e1ae42ba81a488971ae4097844a8ac30b7c2b0433d85be0cf20b4c6b902d1110635c812f0881111e35c84468a771ae409786f6841f1ae4097820e817b1ae405e4389825e0e2221dc12f0d7210ea183c12f0a75002e097800b18b231c2170c2e1060d0cee170833a90cb0b7c6b74863825e315a42bc12f18a9213e16f8d708b0322b44d7898f04da0dea099c27f06461604427827a818b0314123814f026612ea40bc2e304ed202625b86388e670bec52383028e2f0cb405282f88dd3170c081881289c70c4c27145e38dc6178a013c02d004d1b3e19182768bc3035c25445a786f603740e7409f813e0be2295c9dd0a561c5a02ec37f00ba018e1bd806306fd160618a85a6839304bc16f86b91a76072223bc8ad08ed135e26b81cc892729c413a445f8e7a19e42c0443f8442166a21ec49d029d104e1e5827485c33a044de8e8285bf359416f8d650fbe359a16fca0f055e359a16ecc8308bd0b4e2a78a8d0aa506de081841283671ba40df8a0a82d7124c056808902d60f2c13d41ad81ae1432097cc4b032a3132079ca0b18ea320436740cb81360c5417d40619b562022025c04b141e1f6c416404b90ce215c06587810e0e23cc170895b02621784079812f102e06540028869142208ec18685cf0f36256c506898f04a61b543ed87f305de0c0c0b38733114a0c9c49c82d3079a1404011827f009610a4215829d03f206dc0d9404b859a00fc1bc814d009606b4030843d05ba0b7c21f41b7836a06dc0a645e18f02215c09782ab13060c34506883304a6229418142e190ca032c3c088630e0e23cc0978871114a20cc3f980a91422029c23e82e104760eec1bf80dd14121f1c2f08117100212544368a0c90e3215c4318867061a0c0a436c28b04fd178625b8a050bc20bdc48786a890d325e441648678fee20b2432c8570f02218c09788650fee20cc452834090cb215c112486384ca2832065c12f0195008611d8509004209da42fc70d1c4d1c46190871082df277430184768237284411d816e81e3046c07840cb8f02032a42ec4d90889214e508823b10a512862508039140921660f5818490af1fb44164853884a0e0a427c0390a95212e11d827e908f08ec1bc4843991206f4645471b837e31746458c670e35210610180a50bb904be09781430e0d20b63c0870702860dd2047c32d011e0bf22f2c8a10bc920ae4168abf105520c60a587150985209e15c82f88e671e9439941fd8d722e742cc81fc83df1ae40f7481b98d231f43f440cd8e12351a065c0cd019620b240cc79f0f4a052a0f7c59903dd205e50585cd12b604c240ac8a509fe0b4a409c8df156e2382185c32706160bf22d5ca0b0e8a16aa0a3c5510a9e1d3c01c86cd028d0c4e1848312902307346498ca6901f10340ec480982ba383a1ccc8091309036e50880db07320de2406c24b0802202e06b837a807f0b1401f82cc81db283c276880a81a703b406941cd8aea07320ffc57503fd11162ba844483e315d40f845598aea15620d1c575034507262ba81c89017283c4cc83ec90132ac44c748078642283a400c47d07760eca055c87101560bea3bbca0909da1dda3ffc20103ad108e21184be872303bc1c847fd893e28123fdc9990fb62622158c7e305611fe628e871f0e2d186e64b845f08d2186a365c6cb14111fc62e186510c811ade35b8a3f0bed19b661a866d186d1fa664a8c5d08c91f863a285cd0dbd1f562628a8f090d037606e8a088bb3020404285d88e171c2c50747d393b6168634385a08f33091c3cc84f705051f4602683828e171c2c12447cf896e06023e5c0170022) (ReplayFast.packedGroup 6 0x45401344458dce1112396c3970e590de61bc8a108ebf0aac18882fe8aeb15d4718453b8a7611123a8c253062a023a3a0c299050515a62b4881a8a5336346ca410f8102043a225c2ab0381073622581cc88af064c10184568a4b1494294814a8e6b0c4411382fe87cf13d425e410d8cb60f9a067c3f3021a033a396c8190762052a38dc83d09750e261c484608e0b094c1f843a781060e9a37bc20303261772373cc5d0a751b3e15587968d93272c4ca898e8d7b1f1c3fd43d393ae1e8444f83d2817721ec28f80ba8d73064c42046a593761e0c457879a8d2b1724205468f941626ec27f87450b9a11722fec84f0bfa1dd233ec7b110ad19ee6ad88648ad30e9464943ff9396250c39686e686fb1af406443198ad207bc3528b88800b0e24002871b030d02865088383149e0df2013c0a1004d07ce1e48421063207cc25f405d81ae017215ec9d9057903d6504899901ea238407f810307fd10be54c809c874b11a463a437f86fe11121d1ce2f1c620d741d283a3085d06f63a181d8832f00cc209413b9912322c0de813a820f041c0cb465598ea324c3f486550b6d06fe6448c8b0b6e06fc0de846289b3322464581bf037a08821bfc50f09b10de61bf8a7f06f1105628484148cbb349c5068d3b08d60efa32ac61d071118ee47486708c7315a40f783e5171116a604d81ca808b15a40f780451711169e65581f08b4700d416445a1987e215a2c7c11101a508d614f82348b030da461b457389ca13e22b6cd5910c9155e221838889f319f427c44a78dc6129a2aac38918d1143e1c4846488eb143c19dc4750675138e6988d428527059c14944dd9ab221946c04337866e2642045c6010115131661a8c37030e056408944c1994e073213ec38918d231f20d6c25309c5049e13f8a3504f9022e311875e8087010c0458126832f065c0d6442793321a42201c9a1133e287a1eec8ad13b226bc38243bf89b613721d8c76d0e010ebe09b812d11bd0eb633d867d02950e9e03e824709ea0d621c3c83d0d890b2618a82768563275c15842bd93321dea0d9c2fd06821eb20b5cc890366322a063c1950cfe1e3c0eb403980720f54506405b818e152201cc039140a1ddc02d851b08161464456895b141a0f6c2f7816b0f060aee2b6857304e505ae3ed89af105a12a4310883d0ae20e041c3814a80b7016c1ea8a0c816327642d0405b941200e4502872901620ebc1d383230ec217bc1dc88ad11160c8c13f8a950fb626bc506882d05160fcc0e7809b00b5037e24c859309a102c601c8a0501621ca450440b1816206543ed8039140a0eb41d38a09090226641bd8403135e182a058c039140a02c43948a08816302c43ed8039140a0eb41d383af0762256c50484ed1332037c1ed8a0c81bf17bc06f83d51419037e1df88ad135e0f7415e82bb06f61d8406e84810aaa10441fd804b02d502c63ed8039140a0e9c1d783b112b6037c16480b1141213b44cc842707aa2832213c3bf115a26bc1ee898f13ae1a5418687610a9502c601c8a05059217bc3ed83b112b61b343908a8b03be07642ab81d101620f5450640b1915a26bc41684a90f2a175c058889f0efd0b261ed8a0c81bf1f6c01c8a05075a0e9c1d783b112b6109c2f78a0909da1ca44cc80df07aa283206fc3bf115a26bc1ee8a11084a0dec06e848108220b241fd804b029e056406f80550642016a254c1b9029e12d423d442787b628321f7c78106e90f7650285ef095a092441b883b0932085c2a58555128225142d1804f143e07443a0870e877f28142f78a09035216d448386e907f50ee650286470b6a13121cac5c311ea204a179c1d10e1d0b7e39a87470bd10a3e05282f2842f2814325849907e9081e3c088f3098104ce6108132807300e45084133888e04ca0e7c32310f60bf20b5c0df029d04ee0d9814c82670e2434b812e8227195432e814e821f0fcc2dc84b5021b2a6c2c740bb8f1a227c43940ad9912324a031c3f30a9d013e05d80c70c7900e60278039015a1f6c03140ad93322822031c195135e182a027c04f1419016e26884a100bd013e10b805b0762076450484ed13321b342ee81d1039600e41d683a7075e043434e87db009e037409d81cf07f61a2c031840b115a0e9c1d7895b070226bc37483dd048e263c13b84b5125a0c8c11e80c305d5018e02d83b1042e07643668a0909da266402780dd07f6073c09d83ad075e0e9c34e88ad0396256c02f89af0dd2012c1f9405f85a61b3c2a7404f842e016c2ee80390762076450489990fb607ac027805f0a36018c4d7860a80bf00e450489990fb6017c4d7860a80c71f1c1d883ad075e0e9c1ee806302d5017e1d883ad075e0e9c34e88ad021a085c02d81d9141213b44cc86cd0bba07440e5803912b616044d789d7125a188c02583f305a6153c099832305160bf202dc7db1412266401c805b032a26bc305405b941a00e4504899900da282c02f80d70762085c35583af075a0e9c1eb869d0772282401c805a80db19fc4d8860a80bf1b7400083af075a0e9c4568521135e0cc4305898f02ce1f1c495811305c6043a02dc8ad133214841d683a7075e0ec44ad8581135e24ac496860b00b61f1c08980630625016e00087830b521b7202cc86d060500e601c819314120e5201cc217075a0e9c1d783b10072100415580590152203202cc1d91412)) (q (ReplayFast.packedGroup 6 0x21a2423c8ad0f151bd62e282e886d330dc61a8c89191605ac37a8368832f08ec0cb45d182d6211a021c0bd03de2e740218b888a93174439484ed153e1522423c4690b6e282c0018843029908f625a864b047910f6502843d091d18e63ed852f141d02b647a80ac85e7224c179845c894f16d425344bd8bc6091c25e814e876322bc1d840978122071c0bc8523184218e4606402b812e00ac423489789fe26ec44b433f8776256c19f48bd832606542d5486384a6218a45dc5ef115a256c49c48b985fa229425847319412317439844bf83da12fa19fc3cb079a0cfc50248b7822a1eba247ca050bde18bc24748b58906000c0ba45e183361782458c25b01950d7e1af824a848309040a641cb8e86072a454c6db06c122661e6889107762842444c9af0f162ac44c2484f8d9a07a407e479582ba1e546d6455384b6008a0d0c4a10aa504ce0f78132825f06840978a048f5b1eb40e282768e3f283c03e8083048e1f6c2594603810a01f4041860288771b3438f81d8838f071c61a809102f2303c6068a5b186d0ede12a83b687bf213c50242f987be0be20e6c1cd141102ee3eb80ba841f083c21d484780222222127c20f113101e603c824e8b1b1a1c2c6436f80f60dba38dc8a9140919e638d8a0e870f0e1c507420d841a283a26bc67909ad1e3e39e878e8e17021438543b18fb20ec21eec7db07b91566007855884cf2634560898684530944114409984ce02621ffc99707fd05d60ba8da08b7f16fc33e4833861a15fa412c1930d55007600e8019030d208e136899908a2283c53e8846866f115419b47bf928e17bc19746fd80661bf210dc21b1b5636b42338d7909bd1c0e194815e8a4f149c50746838d06053a316c9bb0c591bf6152859a8d03056c24141338266155a2eac9af106509ae1f9826a8b1b27642de438388fa17521b7ca0503aa251c45a41759b460b6c0ba426b904620942c6405787e6053c27a858c809b390402b804d12561fdc3f6825b0fb6283c1128a11061a2b041c182ef02ae09ac36e8785141a22c41b743838dfa390202bc7f70fda1f6c5078a110fe628243e38e4104b6089405480a708fa0c34181823b077612541218a0d050a016408586d3076501363fa87db141e1fb45088e410fee089412d88ad061a02a4053847d04760eec56087f30f7e0dec1668383007e037402680570e06053445b8281006628140ea89470d02282245bc22114191bf636c849509421bf2293c22f058909ae13580a701521b7423e8526916b16cc340471784ca1c5a458c22f04c5224644889349097052436d804702e1090e1dd884a8453090c11446c793b21b1a2a6c4d10aa615340bb8323058922ae2d0847f0cf9155e6108a05181a11fc2ab436f9162256c1b7484d908a213450f4197854a065a454c7290771229e04d875e85e3256c45682f0913b119c6bc48998876130244bc89f0511202e4058a10912b00fc02a489394161cf422e43d592b60f5446c85c891232b0c499488f82920b04444c6db0ed1220e63380f31906186a2cfc5cf0b9a06aa2b4c4ed10f6153a17cc14b0d0a167a017c02f00760be221dc1ef0a4630ac2d08c69087615a450441cd8882073229dcc750a7515d62ba8e2e8e77227c39d4187830e281423f487f832a1a1c0e543d390fe1fb41e9411f832a1ffc08f8a0a87931b7430887fe82db0f240b644f3936213cc36f4881840618442ee487d87861a7a43ac8a5065a175a078c0f107860eca2a4c88b093e1522396c2390e5921ce142845a8fa31f441bd4871857e178a04fc24b013d21b619e85628b0b0a8c22d42e98b0a0ba2433c99906b5213e41d8866872314041c8878504e50fbe12383ef029d0ede14e83b704fd0a5e3438999109d0106020829690cf20dc123849d10cd06d60da829c90d3198c14c486787c60fd241ac4ff048e1e044dd883490cb1244268486386560bf2246c48d0295215e27d88288b7f11342d0847e849f093c38044a38b7e128a04fc32d013d213e4c58ac5130d1d1e0f78746903735742b0480d83d612fa3bfc85d08d22822307c09b0c1d1d1e22685a08c6f023431b45f58bea16a2398cc670e611cee27f882e821f043c0a7460389d21dfa275c2470cb60a6226bc73b0c06135a0fac89d13721d1c0fa420d911603b20e9c20d03a5135e38f852a874b06242d441cd89ae0e940e6438789d60e1a3fcc07f021d1fa66d5821a8fcf1b741b047e5822e1eba3e9c72f1a8d17f66ae85fc8e3713a438d46018b9a18043208651029d194e2e6813083ef07dc10a40ad8b86236a002c005015919463288653143d12f627584f709791ece12987548f6302f4221479b9aba1db23cacd8d09bd1cce155830d0e6506f615a82b70dba06f2358c1090d611e3e33c87f88cab366c6d7400598ea282c32a80050fd11c2e041807d0e1516062c08c34822730d40898c368eff053c12384bc8ab3005c00987b28423156410841a3834608422adc5590ab51df60d1855a841b0b8410641f785c207da2b0c84f0ac11dee4278d868edb213c6c241c7838e218a048c09110c507c665681f08dcf310442b40c5818a283a10ec0a104390a1e55882868b631f1c2d840c78d0e031a2ecc0870bb11b4629a87d28bcb065436845738fca15ca083c353020d14562708514868f1d342f2413f81ba04fa130c34704c10d5e3f38356804f) (q (ReplayFast.packedGroup 6 0x251c4ec82b3073614b20d1cc9f0346169c22f8c5d18d5011633e804504221cc40f840b180862e7405e80930a4602442a18c5d18d6117c10885a703e2327c39886d10cf9024e049802907a6349a04bc5410991024e0218b9d017a1604506809b062a148c048809303260bfc21687cb056e025c05881e10136024c506875f07ba283a0f0cc9f11aa068c2ab84628163026c0498a0d0ebe283c0c9831507ba14d2049c2030b02024c3f2851d0161024e4568a0d0b0200a469385bd00862e7405e852303c228441e589470b7e00d42f7825301360c5450782ad055208ec3a182810f5e0bf44ec80b1051a0e6c049852c8407010c5ce80bd115a28342de820313b222220f0c091057a1d9c64f81e10f5e068c08485a7069214aa049c157012516fe04d831505fd16f604d83150fee0bfa2c0c043173a02f429180910cfa025c63685810d0e27642de4581993e068c2d38c5d110514d60f4809b05fe1aec0de431983d2237a101cc9f0a46024460685bf012e31b40d185a718ba220a0c8c6ef0161010e4568042811b169c0d140438a6a023462e80291a4e0c6450886d1060e327c4768c6b0a82068c2d3845f1106080c31b8c0d02f216fc1a486b70086064423e8673141914d60478a0c899323740d143198bde251c18c446388c6169a18cc9d70f4224ca046cc0f02f202442c68c9f0b0200a469383d30a6a19f42c68c9f181e05e40488a0506321ae404684c9031e18ac3b38a0f116e17ca264c1e909910c6663a81e10346169c0488c5d18d6320464b83690b4230ac18c8c208b03150c0d185a708be317463545358b1a327c60781790122025c63681a30b4e3174441452b98da03ca25cc0bd0a45118e6368c6905b910b629185bf069210b46064029805228242c6445f941631cc234865e803b05ac00e866d08c5115e372826a85ef08dc22d4029805205e40488c9f03c21df2014ca0d04a600a20f0c00b0a8231746354097801631b42a0402980521634504404598da320430d40298052148c048800b193e1df42a08c5d18d500a604b80bd008a117c4ee8c0f0bf228340148b9d181a07a4504878f08ae282a04bc097193e0bdc3be404588be147c5068029017a2e740468c0d03d2303c50485ef008a02c464f877d05ee071c61081e10f260f4c15888291421117e50680bd011e2e7217bc00b0cd61502014cc0d0052042461081c700160bdc6068111181e046405e8b9d011a1cfc39083150eaa023c113852b13ba283c34d869901750bde64f877d0a8231746354045896e1ea417b402984ae00a40bc8523181a04540224029801a095c25c802b1842156c22f8c2b0052045402288ab18da3174441402984ae00a418a8581017a1c145ce44b988be002c12b800d0a8231b425c853504ae12e422f800b0a8231b4008800d01320d243a188f08a6b281401583488973004400681790a4630343a1804488bf02440e3817911ea3082014c25708be1a8422f85230122002c12b8581001a327c0158029004e308425c8c2b0a6a22ac63685410ab623cc07946a18efa148c048800b001a1504636867d00560d22335cc5d18d5117e12b845f017a1a845ce445f8a3e095c0068a05181a05e4048845f0122002c12b800d0a8231b4015834888bf1df42ad8c9f13ba00ac1a48c6d110603cc22f8c5e8a8731cc505800b0a8615042348c5f18d5160629180910016003460685bf18da15042ad82dd0056155c634406f915a01ba29dc58108891106220853a843b1f5450240a181421ff410e40b5816a19aa3a9c31504b60bf2393ca11141e08ec155889488b328443fb87db08b2225229dc77f0a7511c63c3845a80e72504238406980d201cc15681910ea5131e39384c686ef1f641bb407980f60bbc03c467b806e00d424242b1833e0ac20e0c013001a089c0e044db8cf634ec26d4829918e283a403c8611051149e0bb84e5100e149a47ac099181923ce44f818291e32814022867c91db02440e381790a46308418c8c0c884f275c213467384aa048c45f40d38c22034c0a445518ce61542475c0bf096a19122e3c6cd0e3a0772159c5c705651b2e04386ca85e3275c17848e794220f2c507823b10160c34419822711290e361c681aa91c712d42554881916e2202047c31504a6023a46fc11706c50d26610847f0691237644185a681f7040407d863e91ab1b6c3ff48d386460bfa099c13308c923463c188308d031a040ba48cf98ea31f21e7c1eb079e108a2aec55d1a76351a221c1ef0885001600284c08e971f5c3a543499856168204fc717056a027a06ac34901a923364d787db1321232e08b80a5018e282242bc1f9040a2872071c25501c51d3632584aa8cbf320464b46598e721d3450f41838e8a060a301cc35186e196432f8a1e807b1b2c01e42bf89fe227c15f44e9829e178c27b86de87cf1fbc42b424184a60c34113822f02161e5c14281268083283411083e100820902135c4e907cd00f60a783f309ea180a012c78104d50086507823b14fe008401e80250589210e2c9849b0a99118e42184630b6d1a764c989a70c1511461e5845081c70eec34e40d581aa038a464c3cd077624e23fac7f50ba5231e19080350a152316504858c9183381c38648bf87760f6c1d9405f8342017a3c9c4e10f2522be1dd803907650f9e2c8883d07cd224e0428081010e26ec1f74869852a) (ReplayFast.packedGroup 6 0x14242644003941e284411d8321118a2834015842501f2064c35b8201140a0ff4453889f09fa1c3c45682230a8204943f689af00d61a64163800104a20d4403989390eb20574283824512b21f1c03b84350baa128c29b8845000e000a0ceca0f118a03e40c98201140a0ff450688a70f42251c13a870e83371fac44b415d941e08ec01588a7023a1a4c111854104d21e341a8836081f3026c4628a0d005628145058291141e229c50880f902ba1c3c0eb820909121fb20aeca0f141a229c091815c81f3283c11d8a0b052226ec27f88a7032a066c0ce8189013a088c1608001046603e43c64275824604944484233941e08cc160827501f207521feca0d141e229c4eb40f989f203e429383fd048909d61288a0f045e000419084ff059a09d41a88177048a13e42ab882a8913282c27f889f0911155e246839c8913225c342824c86c3091407c424d941626ec37a845c82c728144a3821d139a058a060c2010136155c1b084fd0242093205fc0bf01821222168c8710995000e168800289f31fbc27c448d8d0a123227ec11d03361c3a239c8790e5611ca16cc999115a1f1c4664295940a0a643918295090d0b0e16c82c2800708ec212839d05b2000c356415d8fda275c3488a0d135e283c2128125023a0484111827500d60c8411d85410582142400082450dca179c3d482910eae0eb438a84fd100e0572372c9470cce2252356c787099115060158a0f04461b9213aca0f06420b12018c031054a09d21efcd950c4a13720b4c0bd0d5a05a21cdc57b0a81087650283df0b6a21a410e406180c20e6a2bec17d03ed15e62bd846d063a386a2b3ce0f0735156e2fd856f0eea15dc42f8541838e38e40fb851102f9140e2818e368427084c2bc4517842638a2236c70d0af10e6e3868e288677366c6d8431b9b32159a170cd991b6108561cd8540838f39b42be417f9cda145a0bece6d08d905760bb817c801705fc0e381791856110c3738c6705ba169c066879b1b3236bc3ba870d1c4e31f44088d2f1a8615b46c08d951b5605747078e231c7610e419d800b0a82156c216833d0ac615bc2bd831b042a0b8474c46f191a2052a1bec00d06f913ae41b84ea812b004c04a4043810e010a34cc6fb141d19ee3788a0889cb139450740e38686038a085c2a9021504be18f812e83c304440f0402b801a00aa2d7c69914190c7e0f7831e807f283c01f80690b5d16861e6867a82d305a42d04565867a159233ec3cb0cf90d4e1a98a1089e7178c27941b5836a0882218c95b0ca50b2612c8035079608c41644045991601146444413806a0c8411d88c714e2104a20dc4310835139627287dd0d891bc637885b507f518c61a286308e2326bc3fd446981ba15621c4c38908d11bae26d8d80893b31d424e4661869622ba296c253054a14b2263c6610b2a1bac26342819422283c21283cb04760c3416686fb04a61f4411084c900660a02318c2ab084a18c2384c56d08c519b650787db0cd9042e12c810a8df708ec212803e8ddf094c47346e58bc201ae507832100d60b1234cc7d30d311b2e6d082d91b450076408801d08d111966978464893b155424e46c785aa061a1c1c2650705119622684648d772304713435386a6202a166ca0f0476109416642c5941e08ec21282c484df05dc13746a19412317433f8c67119d1a6e155830d0f651a66235879a893b31f42344165893a05921adc7d706b519f611d82808cdb219c50744279a5e109a335ca05128e085a12bc34b04ad197e5088a0f084a0c343934007800e115231cc85d003a1112224cd310891075e0e8873d03ad18de4e989590f5518ae2cc836e8c4b11ac5064095812a17ca30dc14d044214b22fcc1ef0692303a296c3150a5917ae11d825d0e2112e661084b888cb119469d8d428bc300ac0a442f7853e0bda13dc29f046e09ea2dfc49905d516f639f85eb09511606366871d03b115860e8873f03ad0ece1a583b2823703745088425023507ee11b8126815b236c05681fa83df07bc2d086e70f7a110a2aec0a50412075a234cc5d141220441f3846918ea143a2abc2531419150e31084a88a6b10c421a829c8a5b00c42cd4447973a166422342ef85de2222295c50f0d5a0dba275c83b0ca213aa23cc4790c5d148e1d880f28a3b110c28742cb83760b2a264c8530fa21bea05ec0bd0b421b9c3de87b0897312e461586e70692303c3d844c1940a303423f8746860f0c7c2aa8c0f08fd025e1838096811b0e6c1d8854101e602320b4c4b902d111966af876c88c7357c3bd44619abe158222fc72f0ab911363978d48885b1c242ae44278e1235220f8cc9503e10f9e64a84c0838f071c63543cf838e31b2005c1c7001502460488c6a87630244636439b8122002a097c12f08c10dbe0978464863f04bc63441ef83de113215ec1ef0a4502f605e844c856701c403d807712b60a4a021c0830085034e3a180d284af095445f420f904628420e6c20f0399080e3f1842683c30d4c2f041a38fda18e2015c257005501e603a807883230c7c1e740f9913e0f9a058c79f0761024e03b836e808b01fc36540438c5e16d4312402980862e7405e85230122024c5058c730a8601140588043173a02f429180910126150c0148d270346282c33f85eb0e3a064404d8a0b0e8a19fc4588753136613fc3fb88a50a3a03e20c8c1910d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2224364820101361afc35b85ad0b8e17bc4e8870f03da390408e8121016e35dc506803b04a6283201dc30b007628144a3872d043a125c04e403b9a4e00a4235831510c6023c0658b9d00a602f436d85230076169c216833d0ac634ec066879b0bf61dd410580bf1c3628441b8815c817f0e2c1c640b781361cd450640b386ce10a40da827e811328340448a0f002622cc00180c111121fdc04d831105fd02265078013118a275c04d8311141a0bfc02982ad0db6022446a836301f2184430980b70ed102260018a0f118a275c04d852f06220bfc4d7801311660ab402986db023e26241368125140a282c05989d7141e282c5028947011102ce05c825310c6178404483410092199c1f484ff114a1afc13f84bf016620bc161829c81132314188809b05fe0ab400980530db614bc001808f04a617841a08049114a02fc3874013915a004a034c069029900264d6800880ef36846d182db05aa21240c380768027004c0018154802704bc00a8013001a231404d80890006275c1e48a0b0ece283c39a8a0c82bb1aec1cd412f918a026c044812f00060d8c07c811f0e22283c0608a0d0c261cd405b876882ab26bc1cc87db141e0c443fb80c101360bfc5064153873a053c3c08814825f231404d8089023e16aa092c1e703b503e60c787fe817f13fc33f89b30996074433b82d10d661abc05f40b984762842044ca11000603044568003011200a4506846b1a76157c1298315118a026c6db80b90ece282c23387db1b1a349c0918e410242296408e8c0d02f2327c3888889032a1afc39a808f10c616b417e830b03da35dc5ce88a506e20cf405e85630a46169c066879b0bf61dd41058125141603bc1f08393025e0e4c1f0838f08660a7450e878701f205ca097c3910355049670d839b1c0e217a07cc15307f102e605c800301831fb44eb88ad111102e6506809b141e0474090873481130224092812313ae28144a387a11121024e0be81d2811302243cf80030f4a1f1c04989990fb626bc305409384d2026c090811d0be6283a044ca0d0006024c3ed8999140a251c0928123065e026c0908a59023a1cd442388ad016225644a9871113961f1c0ca8089092e171c04ec6c50d4e1212049c09b02420474507822706220bfc5064089940a20dc41d8271043901de2e8837e80e7108425f4071939a11ca035c89f0fae20d2032c749114218da015c12f1021001e7208510800723140358193040213f4001800701821f5c44f8a0d0056026c18a8253049616b4229830503da0cac10189af00e2000414488d50a02019c0328a110166166c29a829d044206ec0d7407180e22834003831504a6231404d802b00d6080427e824b060a0c9c19581930e1e042450285c70b5a049450885b50112019c36d80770a1208c414280af08e101c65068003000e01ac4628193018208043878109140a094c01584fd0496026c2e3845303da0c54182832b040604943eb889f00e6189c28084fb012601c42f8866714220bdc05c806700ca186c059829b013a166a05cc8c500d6064c100870f1422199c0038315141a094c04d802b09fa092c18286db00ee08c44394073941a231404d802b00d6080427e824b03261c3c0848a050b8e000c060889f0f6e1e1403b815500e601c416c89d680e7000c462800700d6030444f87b70f0a1f5c1ac8a0d04a6026c0848a05024a064c35b802b0f1a1234313815b142214b4039866705ee053403384150db502760dd81b481271e34246408984a60c540ad8a110442186c2cd85a105ed01de36d8415142101ce50285b51122121c4e689d30cc60a52035c8c500d6042445e85a880d701cc5028a0b137613fc001806b113e1f5c0cd857300ee0224313406b80e628340018a0b137613fc0158751117a01ac04d831504a60bcc0ab81d705fe0bf445c85c5057222943c1840b05d10226148878d03aa123203bca0b0b8a02740ca82f280e728340158003023a01ac5028a0b052204944dd84ff113e1f5c0cd85730e761e3441d8837091a1e642e285b508ba1cdc3a485e904ea273414a88e90cc6129a035c09b04960c5417f4007918a001c10081930e1e04244628003000e08040c9812500d628144a387a104ea274c44f809b08a6171c4d781630ee2024c3d087d7113e251c058872d091a125c427862680d72314090811d000e064c506809b04960bfc05c8452800f23140358109141a01dc00180b1118a01ac0f4810907ca282c4dd84ff113e1f5c0038073049901de03b8099056a0e9203bc8c500d604242fa407383a2183a035c00300d62814505829105720ad415b86db013628444dd84ff00e62814505829105720ad427f81950312054426a872c80e70bcc2c085cf0a2a28144a380b10e5a07540a88497090a11a4125406b94222834035812304ad01ae5028a0b0522251c00180b1137613fc039806b113e1f5c2b987a105060754448809b091a27344e98799043a01dc04e406b80d6283203bc1950b0101ce5028a0b0522251c00180b1137613fc462812500e61f5c2b987a106b21cb417c848d048e026c044809d109e06542294073941a01ae04d831505fd00c671c84388007000c2d2868e800f282c29c86850f22172c22e4003941e283446280f9040228440ce802b064208ec00186670062001c27e8222800f283c508823b064210940358699058e) (ReplayFast.packedGroup 6 0x16bc2fd8db70eea082c235831d1842256c30e84b508820a4c271878306ae137432e8d9509be1bcc278821301320d0c0d28e351c0e0cf208fc2470366189a081c32f0bba080431e40bd862e22e201ec103023e283c06f872908ce10dc0c984ed0fb626644d780bb141a36dc5088e0708d60c7409685b7026602f40778201036219ec01e40bd98ea363450785491a4e327c5c482bd09820ec410a877d181a11fc6bb8c2108860c2c2d3842d10da15bc69d80cd093a1e6c31485fb09ba1dd46ca846d0de6159c1a181a51c6a0cf427884df0cba217462e80bc831f13c404c83428267115c0d5411f941e152406f85ef0326256c27687db133226bc05d8a0d025a094c5088051031e06ec19780ff0952091c08f405780ae0b0c0894103941e281435c819309da1f6c4cc89af141a094c508818f03760cbc2ee87f9040203fc124813307dd03fe4d788ad12b6170c07f85c30662256c3c18809035d03fe47280ff020604041fd83590c8102ee4cc88ad0662275c466868b01750d66303843a86ab217462e82e885a31b34358421f843e0b42131cdb70eea3634131432f83a21cfc2ee40df8e52037a195cd7909b90b06384830504121dd442f8343064236542b78577065607dc1978e35058e187a096ca0f107204b41b9426390be36541a186f30656187c0fb8e35065d07362f1814f0b821b7a0d5c729038606aa0d2c32b065e07da04ac1cd088234c40d2407d80fa0b02035c49904c50056040808700d500460088015082900360068094800f38ec003417f9c7205fa1a1ce39000d0cf67078504867734c4226432f9c8211d20e3ce41038d0cae72085128637206c18d432188c20c6a18fc33d06350c4e40d8562861f11842b142dd863e0b72185c55505b90c2626d8462860f136c6c143058ada360a015c305005504ae2b5812a85af1b1416b42418022005c12041d783ae02fa0fac9d303e9063e0c7858e8013228c0044071928a01c2182c169060d07d64af81f486031f5c41342ef86aa0bba169cc5d1712303c0f78c67140a0b4c50442d18626203202dc0c300b506ce45281b2838719fc37181c284b3096412e83c88453283c27681a9042e092202bc60d00ae044a094c253061204a208ac6d301c501462c783cb04a6042402386b10ffe0f240a0822900a2205a007c25303820c34168800f022a02a4016837d06820a3433e41c1814e07020c1c4b703050b5e3d684b28537097441940d386620a6a034c3cb061a094c1308235006601a42bf80d2841f0f341074263896a0b5a117c22f04c50be61008253061a0424023850b0c2205040ef42258fee1fb411242f5892216ea179c6490c9a11e20b4c16900750bbe12a887c815b1e140564251915a0942044c1eb061e0d8c04480aa81e70ef41a1869e809b26bc70d8d8d0906053c079804d10590b563a282d485d32e245ce859906dd0b66193885684c70aa413142d78b260a9c3a642d5935e19fc2e684ff0fc2194c37184e885a72e242cc802a800b31d45c481ef173a07f418f800484cf0c7c63e425188ee17fc30282ee824b256c092417392b626bc2e181af11b1049619c812480f712541988a0f09da222c4cc87db050e099c36b85d913121b144e8807b103a20842d8866d026a0fcc0b984b50a4215842c3408b92b626c421885cd0c1209440454075940a251c24f83010cae0b5c03a836c85a3098406942c78de6227410e42c1810a094633f825084e3283c14c8270852b170c1608622835f0cc43c185b082e7042430383ff141e0a5409a84ed1116126c25a85210d8a0bac2ee872503a21c640b94135870e283c10684ed11161dbc0d7412d826a04b41ba406189ce0182161ca910bad0b0654880fb11c10a9642e8369088905b618781eb02d900ae1c4847f06d2303c015405780fa021402b429b8bda052a14aca0f111619b2142ca0b0cfe26c421784cc84eb045c1de8039076509c620184ac837b04440de42518b9a1d14279400598fa0012126ca1d07820c3c0f584228497107c20d4233914a1e8a111c07902cd08762778794841314a419d41e7936a287a04fc265013d076e15a82b70db6157200dc3f311de006a0ebcb89173a047429541c984620d3445740f39c0e0d7431280f2803718ec1f940198032006c02041bb81521b741258228836b1b741768228819309941a040478212094c02380a9019106be2ed814e8357037c0a7419d8fb61e2a0c4c64b11c5061e048821482e713ac31e4033854a00ca0b1c26502bb0294196834082ab13d4199412b8ae20a242054129864e0bf204fc1290256027a099c875039d04be24a872c824b20643df4121814a1a6a05ecc21017902fe5c480be816f30845c48c0f088602da08fc875036502765c4809c806700cc33e409d973a027208ecb89088d03ce3cd855a816f143c34b80b6817f2e742cc8132817b2814606847f0a39015e0a7805709ea14843ad82f4816f2e24315409d8b32072204cce110a2d0226154874280c31644169405393b20fda024cd9500c100ee15e85f880270f3c0794003918a000c00981090f5d000e50880030136282c4d888ad141a00ec0d183988077283400980030182026404d8a0b0ece283c0f486bf03461cd403680d700921142009c0030112266400988b3181a05e450288c5193e36343b380c1135e1c4423387db141636dc0ca868d0d16)) (q (ReplayFast.packedGroup 6 0xfcc43286bc80c70ce439485ef141e266445684ed05d6126424886c300aa08b407684ad00c6053c205885110aa041420b84d305e6287c32c80ea808b283c0178767005e03040224093838e0d0c049407b8dfa13640fd813a808b36dc64f8b89181e07bc15e85230b4e02345058a05005e22b42cc8d77141e025403f8083008a0d746c684670e220654420807b141a00140628d2708d6117c19d84490dd611941898d950caa1bcc3f4820b0426071c0fb865d02fa137c0c740c598ea303c64f8354812b00245058a05141e00bc4cc88ad12b6038428d8521018a22340ce87db135e1c4435e81950d160ddc0958803048e025438040c581c2148428d8e07142236dc64f8b89181e07bc15e85230b4e023463a8a0b140a283c0178999115a16642768d771b1a119c3ed871104920654143861d108217746938b9d000a08042168465184221b42fd84450cba15bc3ba84490dd613bc06240e1941e1f6c7038a111b6e327c5c48c0f03de0af429185a7011a282c5028a0f005e266445685991aee363423381350e22349c0ca842d10822834436800508d615bc23285fb0eea34ec31484dd1b2a031637980078ace15e40e381f7000e05f2061c3a30aea1ce43fc40ad8bf601c62bb8775038e217c0384063845a018a04ac929021a040a038c3430af9015645689d11356263a017c02f0d1d001e1a18007063a386c30f402f805e01c428c851b072e05cc50787db141e0154038800100aa283c276872905d612641248998800314844d78095111a22142768729007a147c29085ef042e10444a085b308162834000837711a620ec15b8659115208f204ac627114a283412981ce807b147c290851b0a3217bc0c9895b065e17745068201037208f4123809501fe00f204ac32f0bde1774100823d12b606e41238103052618541bb82eb136a26a4442888d065100f62b8803c80e3015439485ef141e00bc0c984ed00e2283c02a8a110796037c2a485ef005e064c4ad80950106170c08082010d620424083811f04b2177409e87e705c608c41a884af135e02b41bc4095941e1f6c02a8a0f0d7228442a480df0e52256c276809501c2030a038c0fb10f61f5c0388569018a165c2ca81a9026e25041a3827081f717bc4ad80fb014a057c08081db089e0cb4506415f818a0c5c3828a0c81f703ec39485ef077212440b988ac81f7283c0628885111a1f6c50780df01c203ea09bc941128a26d44d48659098e17a207dca0f01be091c39485ef12b613b41f9814f09a213d413584cf09220ccc37688a30bd20ca40c686b30b661a8c1b985d3072e052c0828936818b283c06f84ed0e9e160c06289af01f503161f985950b2e283c123872912b613b41f78249018a12ec4da89a9134204dc33885e90e05040620c8a91037103ee3ee895b09da1d3c17a83f304720e5c2e4813081c302141f789ae81870c5c1e583f3029e06840ac84f50666229450682530dfa09ec02f81cf029a08c436e80e103c1025650780df048e1ca427685bb0e9e160c12484bb0c2a185c2cb859507e603141f789a1133e04dc0af81e680ab00bc02a85190a360e5c0b98a0f0fb6283c50280550a3e064c29085190a36283409485dd03f2081464f802f181e1ae45ce832f0402284408082531b1a02540e788a51c0e069431389ae812b30846c685190a360e5c28f8a9f173a386c4ad8a0f09da381c07d81a5048e025425d83af0ed61a5204aca0f048e267c4d0846b1b1a36dc5c482bd03de0ec42cc8b9d05ba08542d3821108ce35dc0a785b7097a13d463a80050506117c451889b18ba21b469d8603012a15bc2d780c281f73084507846b1b6e2e2415e81ef0762166416e82150b4e08442338e1b12b635dc116870b0492044c07d40c389ba15dc06141a59842283c2358db717120af40f783b10b320b7410a85a70422119c70d895b1aee187407dc4b5049e0a4c22f86a5016221b463a80fa82030f2c7178e31073e0dc41d0821e80ab283c02a80ba81f711142b78d27089215dc23284dd018717ec1314055805e283c502895b115a00243ed89af105a030c442888d00aa05cc2e18605096e204c47788e90202287c39c864480ab281464f8d77005e283c2338c0f0d7236dc6c688ad135e1f6c41680c3110a22344458d2714220f2c18b8a0d04a62664703805517120af40f783b10b322e7416e82150b4e0844216886d0ade283423580091c361fe43a28739000a15d423285770bf61dd442f8343034a38d430f86f31b2a137469d862880ab091c0a7862706e6056445281c50606102420080548187283c4cc87db115a0cc435c819312b613b437c8a110796030c1ca81730b861ba41bc8605096e204c06e80fb05a20fea061ca0f12b613b41f982490a9e154425a87f90d9a122c06181d1065e1ac40ef80a70c0e1d0c31f800107b1047e1e581930d62042408381410fce096429840ff8fbe08e446985c905d61854320403d8ad60a0a017c03d0a3e148450784370326256c3ed8999135e03fc2f78339141a102c12980010f060dd4096812b107a18bc15d863d0f3a0804454840f0b3e00bc452827281ff26bc50789990fb600f428f85210a3614640c984ed193e2e245028c0f0d720cbc2ee8b9d03fa08045088c5d01fe0b4c5068253023e35dc6c68a0f08ce2e2415e81ef0762166416e82150b4e084422f886d1a76) (ReplayFast.packedGroup 6 0x3544528729135e36dc2f78411007e22d470385fb0ade1dd400386f31b2a13746bc87db0c4d00fe2f78647035204fc1f440178f2e229418682ff0a420384382872904a608ec4d788ad040204241e582f9024e142c0a08139001e016400b828d0bca05c4388895b01da01ac2e780e502622384110814f007e09b40db405f993e2e2415e8c0f03de148c2d38d27141a2844129802f061a282c502807b18ea31742ef8811084e02342168d8d00361c14174885d08920c24190806280ab0874003401b805e0c340028a0b0556038402f80550e52283412982ff0382284411d8425023e14244be833100361e0c12281d50dba1b6c0ab80e90ab2052c06e84810dca1aa200dca0b005e0aac02f8055141a0c343cb88a504a602ac508823b084a18c44d788ad12f625f44b889cb13a21ca406883750e0e050c00d854d093206dc0a74055805e0aac18680e11416064c0028201140a06442ee80a7141a0154508405f805e0aac18680e114160014506879704a6048417f88a50382148402f8a11047610944d7811f0a1222ec2f780ed079a1b943b0845901be1c6c1f7405f805e283412981c105560c340708a0b032628140c88a1100ab08ec283850901f5012645d83cd115a256c45d806f0f6a25144a0805e803f094c3b04005800a007c2f7895b115a0ce40cc83310f19007e002801f00770cc4092401f803e0014456802f1416284464f8b89057a00ec04685230b4e349c2168db70bde11fc4ad8c2118ea16640808a0d08d6094c0ae8d8d173a047424e84271c0e0124129815d135e08ec1868729084a0aac318897b0d9e02ac41688a507e603b4321854c809301246c6825308d608ec693830d1b6e065c093800f00d6386c1d184831a760c4c314856f0e1202b2024cc0d088a112418483210ade197418282091b2a1dd4163800680471ca4198840b0ec6052a00fc8ad005e0014508823b0bde11bc186895b119209fc0118d8d1c0e327c5c482bd0076023429185a71a4e10b46db847f18422834235806b1a761a041d180cd062615bc02480051c0e36dc64f8b89057a00ec04685230b4e349c216846b14163634189856f005e284411d85ef08de0c344ad88c904fe0a840b680ff11121f6c1578d790daa007c70d85fd00a901266068443093a18a438485fb0eea11b40248d271a762e2401d8c9f000a11fc6108443093a18a415e85230b4e03342cc8a0b1b1a381c508808d085a36dc63a802f0e6618c45ce8e1b00d1012644481c70fb6074c6bc817d09ba01241a14069888a1974160405f8a3e1e9c134872906720b3c3e3878d09c2017c2cb8595070a0d1c19b4057863e21b42328da11b460b6c363849c800b00140608a0514161ae40028a050043147c44f80ed13ae00bc3f6830d00de0f4c4d780bb115a283450580c103260aac1298a1105020f2c318802102e620b4197810e800b00bc02b8a0d1b1a094c235851b0a320e5c2cc8521061a36dc6078a05193e2e2415e803b0a46169c0468c2118ea282c17d81c108961c140948863055e0aa43a18b9d000a22241b1845f0112079462e80b7054a0cec69d84e30e120c6c03181051422381c6bc8371001e15bc26e8e1b041201c2031cd8d1b6e349c32e8307041236543ba820b058e018c508401f861a08ec09382a30536282c13080690c22007c07380db05ca10a41c580c306d610ac05940c390ae06c202bc02f061a36dc6078a05193e2e2415e803b0a46169c0468a0b14222834235800f04a61c140198e1b1b1a1664002845f01fe22b41988057092a381c0b98d3b0fa604146bc879b063615bc08386750746120c0564057805e0c345058a051422283438280ff001226bc4568c9f17120af401d808d0a46169c6078599000a117c5ce8d8d001e386c129803308d60f2c6db8c2118ea349c11a84271c0e34ec3148057114a226c3cb82af073220b44e584c5088a197406182c080af327c5c482bd0076148c2d38a05181e16640028d27084e023422f8d3b0c521c2418d856f173a308463a80ed01d6349c5028c9f181e16640028d3b0c5226bc4568b9d184231d45c484670e2226642fd819500961dd402b8103000d03ae6bc84dd041236543ba80eb000d041e456895b0f9a1eec3e28223126d04164d788ad01621af2081c4450de619741838d9481ff00bc186825303820f2c42c823b03260aac2128765080a0cc407d849505020dec39680dd0bfe1a2c11f40fb84a607041868127048214d43a1882481db16440aa40eb8de6087416d853b077d038612e8778818b112437540bd8f4e1f22049c1c3135e1f6c39484ed1126115c09983ef0a42102c24c8783017a0baa031ce07000d015642f846d01250146148887b0a4a0bd43ab404589ee07d450787d712b612ec41c8837103e180430285ff072e1e34418404390f60c5c382402f941e1f6c4ad80450bde018c080802f141e0a145088a0d0a921ca44cc88ad00aa06743888195012a24240d4804300a212440b94055941e00bc022872900c617bc198899900aa0ce445684ed05d603b425684910296041420b84d3107620dc14c8659098d025619c80d30e02200c1c04063941e1f6c507802f133201142f787290672018c0368a0b115a256c04a8521081614f41c08803033a26bc38882470e0204ac0ca864b1212040c1fa40958e52283c4cc88ad01be26bc123812d0702))) (q (q (ReplayFast.packedGroup 6 0x266419889af1422381c5068c2117120af462e80910b322e740b4888308ce13b46bb895b0ece0f74456860b108e31d464f86a10d1624b449581d7012e169c1f3812f08be349c23285650ade002c3948101012a00aa005c331141e1f6c4cc89af0c161a2c0978d27000a211c49683dd193e1d9c63a88ad12b636dc12a8c210b322e742338d771712281460780f3054a386c06286550eea217c2bd8295141e1f6c4cc89af0c1622b4002825501e6012c70d811700be1a3c1ee81950d5636dc233800b038a22bc1a786dd025217740ec820503d60dc40bf81f702fa00c471a861f0de636346ca400b800a283c3ed8999108e24ac45689af09da1c7c380814f0d7a122c36c4001941200f450787db001628144ad85ef0202283c0008081010a0fbc4d74001801628144ad85ef02020fcc504868f141e13b44d7899907ba1ddc0208023000204ac3c1870b057611ea01eca0f017500ae2df8248801736dc5088a0d000a09545078275046e0714177895b1c0e11ac610811d14121a3c2cc8b9d09da31745c489af13321f6c45683dd025a327c2e8802b0016303c39485ef0eee00f40808040801728245078999135e1f6c09684ed0e3e044c1068d2707ba327c6c68e1b184216645ce84671aee31740028b89088203146ca86f30c3e0184496897d01ea053c25a818118ea027426f84f10a0634ec00540619412283c4cc89af0fb604b4276871f0226083469383dd193e363470d8599173a119c6bb8c5d1712186463a809d09be13c42818d3b0015011e00280470705016e0bf86f303ee187c02d405f8392001202dce35006205f202cc7db115a262202ac005047611f4457405183262094125824c809306f4407403f8bf60824233832a80770c141048d95043500160028a08805f08ec1e584930a15001600288c48043087437980770cb9005e05a805b0c7d00460688682800b0044060802f000a04845064005802200bc06082ab0022001400b871303360754148878d0042134c4564021802e00440028713033601443ab802f0182284401089cd09221ca40328425047626ec28f830d10d61534166873b0b2a2132010c0050022005c389819b0eae12440ea8051005e2844148878d0e5203044dd80650a3e0c341558891059a0b144a2894102ee152c332884d10b61cea00bc02f000a00445028a110182147c10183d3141a008421283450ddd00460178011061a1c145064011805e28341298005002219fc45684ff13760c3401d88a51136228c18182af0f8201b434e89cb002e28143f083290bde1b8435985e90319005e002802f141a094c01d88a5068214845088017004100ee002833109fe26ec3d1803b140a0a443ab840b030500ee00284ff137600bc50687a314220cc400b88ad09fe256c2e6874502ce23ac16a4021915a256c3a287f905a9005e007868e802300bc0028a11141a0aac18680e104a6070428482ff0a421e5c4528425047613fc4dd83310f460044155830d05fe14843cb88a50b260cca008c0170a120f2c1a982810292028c0084017940a1ca4148875703aa1244049854d059a1b942c880fd02a5001600b83d3005e0c3400287051419001600b80050075007e27385910cd2008c3e287f30e01001664f8b89057a2e742cc81690a46169c60781fd000a28140bd849d005e282c00b801f02122834508800f1a761f4c12981c11b1a011c23583cb011a117c19889af115a12540838251020a05cc6bc85af0636008415782a9044e20b430888d502ae035c1f985211032052c0a386750f06130c06c83808043094c1868db70f2e02ac452867501da013200fc02f002e282c508801f1416284450680fe803f28143948631084a08ec18682ab01c2152416682c502ee19a43dd87c50f86283412982ff03821484284833100f2210c030807503aa053c1ce820701410066186801e802f00bc00b801913ae02e402440199416005c0608a050d72008400bc05f005e2834508823b061a282c0028705002e0abc15482f9003200fa020c9af01be0fbc2c884ed01be091c1c08022807f1ca412989af115a0c344ad833900c620b41f9801b029e139c27a80230f461e0c45288d9068218d43198521019d006e2f7806a8033001450580ef141a0f84129802f0382005c15486db1422017c17c82af0e52006c4d788ad040217bc00c82ed0ffe03e40ca888f10962624250864f027e083c1fa4019805e28346c6846b193e2e2415e830d0e0a16645ce81690a46169c6938c7514160014508805f002e0aa417c8c0d04ce07f400e8427011a10b400d82531a7618a4384831b0bde070462e82e9055e1b6c39489af1b6e0d0400c80a90dba18442ce80d50a1a01040ba80dd007e05640b585fb08220fbc42e87751c0e35e432e86eb0432015200bc059193e2e2415e802f061a28343828599173a05a429185a71a4e31d450580050036284402f8017181a099c0fe801d084e1e5c45282ff0a42023421687291b1a094c235823b115a36dc2f780ed1a7618a4384831b00c601a46bc804d00d701ac10b83cd04fd01a64d787db01be189a031c5ef02e6124438d4059805e28346c6846b193e2e2415e830d0e0a16645ce81690a46169c6938c751416001400d8a1100be005c606826703fa0074213808d085a094c3cb81c104c21b6c17f81b51a7618a4384831b01c218442ce850d01ba) (ReplayFast.packedGroup 6 0x36dc4d78c751b1a17bc693831504a6023c21682fd173a2294002802300062814606817906923084009809b141a068c456888913b2327c2d38d270182023c5ce80050f62094c18a82fd114a0234216846b1b6e26bc006892b1212284470380071af2188431380810932123a003cd271a7618a40018c210026327c2d38c751b1a015c232856f09ba00b46ca8775000e31740104023941e35dc23387fb0c4e21b423285fb032a08f43ba81d10ac2082c2e38c5d1422381c0118909042d008e0018a0508fe308460680c1011e2e743d8850f0102094c693809b034622b444489d9193e36dc4ad8d8d0bde0eac17b85d110ba03146ca86f3000e243410b400d84a60c5450280b90d82030406582a9001a000c606817906923084009809b034622b444489d9193e169c693808f173a001421382fd114a0234216886308d627444e58db7135e282c6c685ef14220cfc019803d0bd609dc22d8611006e0a9c14585ad1a7606b431481610d960c3c38485fb0eea082c01f84d31c0e001c0128022807f1b4c4004039913e00e201ec3c50b0900ee1da82b08073147c3a5403383da061200bc9b30cfe13fc00b403181361b443af40118022234c336402d8c4a00fa015c45b04f2071401b85330de1009e31784a9075207442074025834e0622011cd27173a001469d86291b1a1a043798d9509ba35e438d8626803f0c941e38072803b17bc3a2895b0b9a26ec148819b001e08f43e783ad0e2a0afc274400598ea282c6108a05181a00143d8801c80230044507401593761f5c3a2889f002a150a00dcd7708ca18a46bb83df05c100663e386fe802f021c041807f0e8a0732008c87706b5003e2f7895b0201002e0b28a04800b12e46108a05181a11fc3d8827c80030014506800f07b6048c0058255004626bc0008a090182070427f83311422011c4008a0502a202a43ab82330191003e0118a09018222b40058001141a1d1450483311422003c35281670115002e0118a09018200045068a11001e008c5048005066209540e0823b0776282c4d788ad001619cc023834d069e11f450286dd02a21ca400c80c9044a22941cc892b125a24344e589d113b206a424283f511aa16cc0ca814b13121a743c1807907021ad400882eb028a0f8a005ca0d000236345c482bd18ba02440028163173a16640b48883030e31d42ef80bf03e208440118a090b1a327c1f3845f002e35e42358a0b001630346108a050c720cec3cd831f0bde256c08083390e5222b41988db71c36006c3358819003e013200dce071b6e28340008d8d17120af462e8091000a058c5ce859902d2220c0c38c750bbe02fc0f88211004628242c68c9f07ce117c00b8d7908d6282c0058c0d1842281431c833b0f360c7c2b785ef12b6040423f8729061a284411d83bb04aa349c2a982430036112406284d90746120c69d865d1b2a07fc2bb803b043a0264013400f800a09540e0822f0229002e7038b89057a31740488005000228340b18b9d0b3205a4441818718ea177c05f81f10422008c504858d193e0f9c22f8009115a36341868255038236dc5088a0b08d6005c6bc8117001e00cc70d802b092a05cc69d800b100200b429080310b2612d424d87f90cea1ce444387bb0f860094255865b08a900962c984b509360cc44d780050aa21f1403c87c70296262401283d4806316bc1d18483037e0c7c2fd885d0ade1dd4271857710be13746ca8026805b001412a81c1001611f408b880110b20d8c0f2800507ae08ec1dd812900ba08aa015ca11000221640028117061a283412a81c10476282c00b82430afe0a84400847d07ae0904377861108521aac1db40278746120c02d400b800a045c18682550015008e504868f000228240028023140a046c3948a11002e28340028255140a0d2c11d842507760c3415580190dca0b9a011c005022e28441a583bb002e0004506825507660f5c01388c50045009e1e98005069609541dd865e80471b3c19382ab000a096c1e1811707a2014200bc0171412030400b80050a3e227c50480270046048c08c895b020201a2011c00504b600040118a10804f0004002825b140a045c5088023800a08ec33040178002001412d81c1061a282427680170e5226bc3ed83310eee28441dd823b0ec20bac402838106ea052c3c2815108fa015408586d2802f00045028a0d1422001408b825b03820c3411d88af08fa002e01680a90cfa129414680c88003002c50480c1000a283412a8a0f00161f6c504899900020fc405280170646008c50281190e5208a4002890d108d008e45680c70e21005e4d7800511960162005c0050016048c50682571421002e5048a0d0016000401e8005140a1ca42f78a0f0086029412a832d060228441a5895b09da027c45781c50cde12ec33c899f106e20e431780171072256c2de828e802f282c2e680170c82091c16f81a8801728340028001141e010c12a8a0909da0cb405283010016283c05286f707b9002e50589bb0b9a002c3898a1104ea071433789a1133e1d14022845c8017283c052800504aa0cb4180802700861c5c15b82b506be03c401c866f1331000650480010016001450683db04aa283c3ed8999135e048c3b3860b07ba282c0ca85f70152029c4008a10801700140008123141a095c50840019412000406080051b6e283c00087db1412)) (q (ReplayFast.packedGroup 5 0x2c00b809b141a282c0d1800d141e266442340198e2212dc0ca832f01ed00560058017141600345078999000a22dc04d8a0d034607a418a803504a613b4198801505fa229450882c9079618442d182d703ba071437c85450a8e14fc36c858b0b62067c40f84c2802b275c01c4013941a001404d8315006a284401782c9141e22043c4400f8f521e9c3e38a11005e00ec507400b8016282c33f85aa8017002c0068a0f092a0412006ca0d000a07a404d83110346030417f82a9055a1d0c1b1887f00a5002e00a8005006a0c54506800b13b2004c3fb8a11005e0a5c507400b801628341298005006a0c5404d87af116e044400687f7044e283c4cc84ed0182023c17e88a514220f2c2d1800f05ad00565058005141a0c5401a8a110ece00bc5074013941a0c5404d80c105fd003e0e2824707da14fc2dc400d8136283418a80c105fd002e39f81d1000a026c45b85dd0c220b245084007881a0122002c0050006003c5024005800a26ec5068003140a17bc04d831504a6001c5078767001628145068005000e283c00185ef12b60052005c2ff05fa0ae44528745096218843ae400784a60c5400185ef0136007429782fd114a1d1403e875d0c5900165068a050136068c4d78007000a251c00582f10ebe0032002ca0b000e064c4d7809b141a068c4568003140a256c6068179069230840098d8d0bde349c18a846b04a600a400c8a0f1aee119c4cc83dd193e169c216886d003e00144eb87a9017900166db80cb011e0bf415b82b5080e2e7445280050c4e188469d8081047a192c00d8629004e15841d4877509ba09cc36988c311ae082c7188e1b1c0e11b4131401f8032283c1298315032626bc04d81a3115a000c4ad85ef0046026c0c98019141e0f742d68253062a26bc0d180030bde00944cc8253062a064c4d788ad00060ce44ad85ef13ae264444c868d1422007c010402581960bf415b82b5114a1b4c31383350479008e49884d30332105c4e880cb05fa101c45286270c42020411e80270e721d02010c89f074e00ac31385350102123401382888033094c18a8193135e22b419c809b0ebe0aac01880b913ae16b401087a90f4e21bc3c687c7003209bc3fa402193ae064c456895b0bde066444c8a1108b6007c29a83ea800f26bc04d8a0d03462814003894700160034502800706720084198881880430304506809b06220bfc15482ad140a001c4ad87bf04ca1ee436988a5142228140038947013628340d188ad135e0ce44ad87bf01c620b421e84f50512034a006ca0f13320e1c1f7400780062814606817906923084009809b141a068c456888913b2327c2d3808d0182) (q (ReplayFast.packedGroup 4 0x282a002c00b0326000c04d8a0d0ebe00140f48007142207cc456816f04ca045c1a5818b0d12078c05782d8800f283400284131421000e00180070012005c5054007801628340028a0f001e004a001c01301362834005800503d2001c00181930dee097c0ee81d1001e283c4cc800d002212d44ad80b10566013c2058588801b0014506800b001e283c4cc809b03d2064c0ee82050b5a068c0038315006a094c2768a1103e60b24296859b07960a740e5829f0a6a168c16b841d015e019c0a6883f06ca0b2a004c99902b6026c005800503d2001c506800303260c64007825f03ba07440048a11001a256c2e180b10ee611dc1d487f1096e272c27584e50b610036164800d00ce072a009ca0b0cfe16aa007c09b0326097c18c875f13ae11dc2098a10801b0c5401a8253087d002e04d8a0d0346002c34380528017002c00b8a0b0136283400281e906c622dc088800d001e1e843d28735020a283a007c00d04d2001404d80030016005c50581e906c6044430388b7001228340d18013062a00d4007873505fa283c452899909da0cc450882c9079618442d182d703ba0cbc37c88371076151429f888d0ca2162c2c48821096e067c1cc89130b860ea2006c0030016026c00b8a0b001a0054507800503d20d8c303801b158e256c00c81048037) (ReplayFast.packedGroup 1 0x1412000400580050556283c00183dc800b0014507800307b90016002800301362834005875f09ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808900080400000008000a000000004000000084020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808900080400000008000a000000004000000084020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808900080400000008000a000000004000000084020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 91, 122, 157, 159, 175, 206, 215, 228, 231, 235, 243] 0x808900080400000008000a000000004000000084020000810000000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

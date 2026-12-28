import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcbd9031e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635469893)) (.fork (leaf 0xea19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x85)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbcd722e2)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0xda19431845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11a804)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x123896)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x114197) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122814)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6704e)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12689c)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234466851)) (.fork (leaf 0xda1a432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2744681d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc32835) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x124898)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc7d8830e)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba354668c5)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe35bf37c)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61ec39863) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba15422815) (leaf 0x11d88a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233464851)) (.fork (leaf 0xca18c22825) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5d64234)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4778ed)) (.fork (leaf 0x15a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd5da4246)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc658523e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c437831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2e45a895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219431845) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x104169) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35469855)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239464869)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdfdb824c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc778df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x10f18d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd95ab248)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1288a0)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121892)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x1be2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbdd742e6)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b124a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xea19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2844e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4d62234)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd4da2246)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11f80e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c43786d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762cc49833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12781e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x107163) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb0d5a2b2)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x19224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1a433863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb8d6a236)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd85a9248)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c678c7)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe45c124e)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x1e61ec39833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3ac728e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5b036)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x11018f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdd5b324a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19431825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746689d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd65a5348)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d638c658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758723e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c428831) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a25449815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ca1a432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd2d9e33a)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce1a433827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc357f2fc)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda13425845) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12589a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xba1540e815)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10817b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe65c5250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac678cb)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x121812)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21d439865) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb4561234)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd45a1246)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc4d82302)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x202384688a1)) (.fork (leaf 0x108a0f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x103163) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1b434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb8569236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744680d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd7da8248)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394668c5)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe3dc037e)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61cc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5702e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbf57723a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c6785f)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x10d18f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb2362)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234466891)) (.fork (leaf 0x1ca19431845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436851) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb255d2b8)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd259d338)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba56d236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10714b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd9dac248)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a899)) (.fork (leaf 0xd219c32849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe5dc4250)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c4784f)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc31833) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11d80a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0xea19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5563234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd55a3246)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce19c23827) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12789e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1a432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb155b2b4)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x105e04406))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15226444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235469855)) (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb956b236)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128820)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x111197) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18628c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d239c54869)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11218f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e234466891)) (.fork (leaf 0xea1b434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xea1cc32855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11b806)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x124818)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23646b859)) (.fork (leaf 0x398370680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758730c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66851)) (.fork (leaf 0xea1b432863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb355f2bc)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61b43584b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15623445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x123816)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe05b9370)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1a1) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcb58f240)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5388)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ce525818915260d0210bce91042e3a4a211c8a308450df66f1837d1bc910c672e8e5f129a253c0e8442d9b72372a215ce230422389220bceb3082d108e3cd8396883b1cb4527441994a2135417a43cf879e3af220bc3cf1d750f9e46c83e714a1103e50389fb14c110364988a528817214c1e34409948e1d0431b4407940e1d4c51e440194a624b4589893087ff1aac4bd43fd94a2135417b43f7949606241a083ef09c22a4c529898d0f4a0e9a1fac35515520d5a1f7ca4b09aa0d021f4ce5d08fe397a1e9cea70a823aa21e7ceb704423ae21e6c8a3119e0ef21e4c8a3072d0f1e37186e1037d0ef63d2888c874b21441d243b78c6a291a1d4ca470e8218d21d3c8f912f90e9642781be831306245254397919222321cac8191036298213ec27d14a50e4e4fe8a0914c10e462258aa908990d3e5238741069d0e3e2378aaf08e10e2e42981be87071e744bc42f985f229421afc2210acd0d3e52388a30c6902a6223844f015211ec0e643319496048c267825685530aa4198434d824611a21a2c9eb13a10d0e1bd837703990d060c18a4a867f29544ef89fb06750cf64068af710210cee4ea8a548673207440b81d0866f18e452343358c7a291a198c2a303750cb64078a5086570ca419281ba864f291c1e9831f8106035a18cc2ff060a0732177ced91dd109ae1358d2e85d709ac69642e984d634aa172c26b1a510b861358d26847b08f462142d9847a310216ac23d187d0b4611e8c3c859308f461d4245848a30d2162c24518650b0e1228c308583091461742bf848a30b2124c249182d0af61248c148577092460942b98492304214fc249181d0a560058c0684a7094c5dc429384a62eda148c25317690a3e1298bb282a7054c5cc424d849a2e22146c24d170d093e1278b7a8487093c5bc423f96d608fc1218b5c851708fc5ac4289866606ea143ca51099a0a1613d82f0850735046a1827d8f1609f4528426b9a460004692425782fe292a128c905120e06fa125cb9101262e4a124cc0b03ce3032122cc29185604965258124848330645468c1a847b30dc0fa8c3884672fe45fb8bcf150e2f42005c00b17ca2fd2005c25704d6094c5dd8247175a09445ce824d171e092c11e8241048a0924119800b1dce3b9458f400b80162cb2119c233167509261248b44848b09145a9424184822d8a11ec23d16e5092e1258b8084d72ef45e6425784a6091c0a98be117c62f3c5e88bbd17922ee45d58b99172229fc5c9423f847e2d1c0ec8b48847f08fc5a54253975e07cc5d8424782a609445cd415384a6095c1238243047e2db45b78b6716b62d745ab8b4b02a62d2212bc24f16f9094e1268b8a84a30944127824b16fd09461268b8c849f2dd40018b76849b2e0c0ee8b84849708f41238b70847b090411e8b60848309141208b50848b09241228b42849309241258ee51dc62c72125c00b165509261198b38848f08f41218b5e847b090411e8b4e848309141208b40848b09141238ee31dc22c6a123c00b165109161198b36848708f411f8b4c847b090411e8b3e848309041218ee11dbe2c62121c00b164d09061198b34847f08f459e823f04823b7476d8b148483002c591423f84662cc211ec23d047e3b7c76e8b16847f002c592423d966608ce5218b2e801728fc590400980122b3c005422980122b34005422180122b2c005421780122b24005421180122afc005400780122a8c0054005800a29c400341f5800a29bc00341f3800a29b40034003800a29ac0034001800229a400141e78002299c00141dd8002299400141d98002298c00141d1948a290452e41cd948628fc52d41bf9482291452c41bb947e290c52b41b9946a002a0daca25001506ce511800a836326b400541af9356002a0d6c9a9001506a646f800a83471864003417d8c2a001a0bdc613000d05e62d0800282a716740014151800e166c002414f800e1664002413b800e165c0024139800e164400241378006163c00041358006163400041338006162c000413180061624000412f8006161c000412d80061614000412b8b020022094c5610011049e2af8008823f13b4004411589d60022080c4e9001103f6273800881f7139400440f9852a001207bc293000903d6148800481e70a3400240f185160012077c28900090386142800481a70a0c00240d184a60002064c2510001031e1278000818b093400040c384960002060c249000102fe12280008173090c00040b1847a0022057c13b000902b609c8004815704dc00240a9826a0012053c133000902960978004814704b400240a18256001204fc0fb0001025e07c8000812b03d4000409181e60002045c0b1000901f6057800480f302b400240778156001203ac0a9000901ce053800480e30294002406f81460012036c0a1000901ae04f800480cf01e4000406580da0002031c06700090186032800480bf018c002405d80c2001202dc05f0009016602e800480af016c002405580b20012019c057000900c602a8004805f00cc000402d80620002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xb562988d6885a30b4416a82831a950b562998d5885a314c46b342c385860b441418d4885a314cc6ab42c38a623592160c2c105860a0c6a342c38a663552160c5311ac509ae13582c10ad2344a160c5451a410ae617582b90ad2344215cc5451a3d0a3e174828f0ad2343a147c5451a390a36172828d0ad23432146c5451a350a2e14582d5049e3084161428b8a563132125c24b05a20b0415c8c1e849714ac6254243851e149c125828d04860a2c2a345ff808a291a1f3c3e71491145e2a784f5037e16fc28b40ff83ce052c08e80fe8bfb00043d587850ecd08a61148a3289b714644bd84db14a1147e000851e8bf3079c1f9810701fd17d63938a4e89ff081408584ff09f117ce0ec851680f7077404d807a89ef077427b44a588fa1292281c50314a913ae08b84ea8bdf0774041832100f5122e2458a468bbf07742ef4407941a294c509834c80130024203458386da2abc1b744d189a200241f185730b0517b6523863715b60cd209ec1f508fa04640c6810d027917ae0b28a8902cd17963958a4e816707cc059446988d2294a2f0c0070ebd177600087668bb724d452945d99256294a2ebc93314a517564048a508aff08a42bf40db81b6291a2e9c635148d174631b8a468b9f1cb452745cd8e52293a12ac00104a90cf619e8a508b97204c52845c9902229422e3c80d14a10fae0f380fe842308441f545c583ba01ea06ac0d5148d037e06f8a4681af035c52340d981b2291a06ec0dd148d00d60ec8034830b06145254297800a0a5a2e1c46b14a511ce2398a5288e311c452945bb83ea04f20c0c181149501a600180688b73079c34142f385e629422dbc22914650bee17d8a5085e30bc452845b593aa29522d3c009147916964e78a548b47275c52a45a193a629522cfc9d114a9167632c8a488b3707742ef45998cba29222cbc6551491165632d8a488b27195c52445918e56293a15dc727149d0a460048582849f0aec1488c01180608cc5f28beb17aa2ef41274291852216442c98291177a093c5eb8bbf051e149c125828d0486151c1458b5514ea2d5a2c9c29117a22f545de824e8b232f3c5ea8bbd049d1216527874109090ab615682b30375163e52a8a0f0db214422c6ca530ab2294c09182948813291c2d884088b17222457e888e8b13292c08b818d03110d6e18d834306b5161e52888c90f3620422c2c3fb037516064bd8aff12e9151e2a38b6887a70f4c756457587a63aaa148c29117e1092e1258b948a4f149c5d1427f94a209fc26c84ee8ae3071c54781ca8adf3a1c4d08e88860f36541838d9682ff0774194817e8ad7332c3868ccc8ad334242a68d068acf336466d8ccb199a32fc5508cb68acb365440f8d968ac7170c5244561931214622afc3430aab0c6c1df8358830f061c525455393ca277c530455184ce14fc223454f8d4e1abc0df454d949e1d54524454b8072058a17bc2f714a1142e35886b3037d11b62368a52852b1364285424983b21692123c79d130e1f82122c841107a06fa120c37906ea297a11ecd95062e365a0a9c88d160a2222005c2410a9608f4122824d184e09240058bbd02a62f1414a823317b1002e14a8233048e2f745f9800b1811152e2958c508483318c630854b0482314a2a5c24d18460b1416c82bd8a56313a126c2bd0a960a445f9824d048e2f7a2a5cc0505222f945f74291849a2f6c5de824f847e2f02126c23f02a62f1a11fc2910a961534126824f0a8e08fa2a6c24b172d152e2938ba48a8f151c5248b650b862d9a2a3ca5114962d9c0298b648a8b34540038d168a67353c0028d508a6335743dc8d5e8a5f292470b83e71c3114b673e898f1cfd0a4e76482291d95094e76880091da5091e0a98bcb04a6149c1238ba882a70a4c296824b02a514b62938ba68a57311452786b5188d0a0e6a1828314a60a046a040a987da02a2294c119031a061a293cb9f013a2e82292cbf717f219ec33c81d08307363c6d18da51b2a365c6c48ab71afd011e52385b3147e011a0bfc08500f50286525817f0142060a166c2cd05960d62291c1f30399148645185b10f421f6228fc275055a095228eca55107e140a28dc0010542097412a451992f62c0c4bb45178b52169228ac643066d028e051851381320732288ca55139e2c1c4ea4289865e0a22287c08b00ee0712286ca55141a23e44e7450b84f611a2284c8f111e606fa0beca490cae05f4283c66303a114160d281a70375140e4f388e913ad140631d8a4689ff2a040e444fd828613ee085818d02d113e6102810b039513de0d3807a89eb1eb43d981be89e712d41fc844689e311ec23e81cc89df294417d83e7149113b6414883303a105f6524865702fa1952275c20503fd028e0fb81fd014613a610381cc89cf023c06b44e59cba250472f44c790f221fc0e844c3838a29ec0e444a5821a0e42225c47d021a112a24fca5304e611ec24dc473152611b2246c8b9118e2982245c5e90c690e2e42a838a890b293c35286e10e51120e3d081be88cf214c233446f9d5e157475844678f42222a232c855111510ee266843a88c7293c3a786d90e5911863a0872888bb1dc422cc53f06a1115e54881848803294c3bf84011286251c53042f585ea2942221cc7f19291106665820b199910fe3328667081d10f64648894887709ec17e443995ae197221bc5370391)) (q (ReplayFast.packedGroup 6 0x31e40d08c7a8ebb294c08c847d071d12f625e87588eb714d41af47598a7215fa125cdc3047f375c6f64233847e08cc12547578e8e13c438347558526011412147519ae636223a5c0db00b2035a3a3c08906f60fd23a2cc79032a31ea1c4cde307123792397c1cd0cfa00fc374472d94a611b455684708e570af416c4729994232a2392c11103851c864828718898f378c2638de48e3f03a40e6444d8222113238ec98d12ed1c6e13c84688e331db42ee471789ba292a38ac2b1055606ea389ca510b8e2bd419645bd8b7a171a388cd3104d234ca387ce0b07ae383237bc4790ded1c3604e83668e0f1c1c529470b95aa1f7a384cbf917ee039c07681cc8e0f09e424d47059bb637c2381c0510d311c06528833903a21df42e546ff8a9e25da37ece551ccd1bee74384dd1d111be630e861b079e187c15e841705b11bde23b8a5e8de71bcc52946f5995232fa123c33903a21dd412346f388ee132423846f18b5e198c28046038c06166a377c25d03751af609285d883fb0cf435e40b5816a02dc0dd41fb83f62a440fe455b8d3e061a0d8c55b0b4906a60d48a61035e06c44bc46ed93361bae4c1897c8dd30594545816a8dcf09941bb83588bbf1b8c35285ad078d145652385e90a2a177a372c2bb15c6173a32fc5fb0cc2197a36ec5ab049102560408505037602540e146db845e173a36bc205022e08020a3c1470375165e04e85968d4b1aa435281be8da714fc08883510386097c28245ad8b5a0922368c3f307e206ea367c03909cd1b160dd85050d891b1e4848a5481030ccc05a80808d8b0414361c13f07d51af652981230ab216342e485c70502137423446bb83ea0d0a2f8ca470be2198419b46b98ede17722fec76d0bf91a8647586a08a8315042d0419d8aba16920cbc197033a0d0a35bc1bb0a0a03fa357c93d127e0742356c54d0b9d1a9e0c880410bd508060ff8a830401115e525845706811a8e2a0859e854b1aac4c4897e80770a9405b803a8d431dcc2fe458587f21612273ca470456139a34fc2390476297a34ec03f09e11a6e08884c104ce1544560844484b7096c12a4699807202dc0a080348d2f09e412a4693821a05a2347c25f04a91a362a682ba8d171d3439985ce8d1306340c883428d0b051415d4237846e173a341c11d07d51a0626081110cff058454a81628cfb06340c881cc8cf71aac4c685188937126c52940818136020427b4679845e118a33ac0410322059a2b0c6ab0ac119ce52a89e711de167a01dc03b029a00d2338c2b5056e06ea337c7b7111119b61be8df081bf291c06f8a7d01b119ae04480da8a4f3984293465d9c7a393a172ce331c1e0b92313cde91bf518666df8dd88c2f36fc6e946159b3636c2309c2831b0918466b78d848a8b35bc6c545318a8a14c2307ccd119cd18366688cec8c17126465d4609994a32ea303cca519810b261648c94853f0a7c638460598ae31c22bdc29f18d515e662b8c6a8ad315a430c8dfc8ad314cc30b8dea8a670b8430a8dd485c30b843098dc085c30b043088db285830a342b48d9c851b0a0c2998d8685070a0c14682c105c234e2141c2831ae10a36296828d0c1e33fa296c52b0c1a33a2295c4e30c16334a271c4990c1232f224cc4990c0e329a24cc2c90c0a325a20ac00114a21e1440987c30ecd0b2615f852b19010afe14f82c918d90a7e15f829f18b10f4e271841485df15ec24c40498af2012211fc23f0c4d092e11f8beb049614b45ff42bf847e0afc1778bec842f085c1e94623842e188a30ec61d0c45196e72d8e6c8cb3396473646579cb639aa32ace591cd5194671c8e488c9f38e4723464d9c0e0baa322cde11bed190e6ef8df68c8337846fa463f9bbe37d231ecdb91b9918ee6c88da68c73364c6d346379b2636a231ac2d51af509ae679826a8c6733d4135463199923372317ccc919bd18b664e8cb08c57327c659400b80163232314c00b1915189e5f582be847f189c11f8bc28c4f2efc5eb42539d82094a16ccebf04a50b167608ec4857b3afc762424d849a31d2145c24d18e5002e126800b18ed093e1458c5a849b189c15e82d9058a093c1268c248c4f0a2c62f462585163172129cec304a50f3e75a83ce87a73a941e946239d460f4a2bacea10ae9187e74f8574842f39ec10b461d9cf2085a2a3ce770a8d186e73a85468a4f39cc293452f9ce2149a175ce1505d50ba670982e888573844215852f1c3910ae2158e288c33379c30bcdd10c2b36f4309cdaf0c2336642b4cd830a670a0c6b642d59a7e0b52168cd3d05a10b0e69d82c28a6334dc160428385c214c42998d3505063512299c5331aa514c62988d6084d7341413542b99a060ae2147cd01051d151667e828c85c3183c170854519f615a468545458a8a3462307cce50c1b333c305ccb90c13328c303cc930c0b31f4295cc6905930a7c62a42bf97fa092a14fc52d0a560b2415f8c1d17f60a7a295c52b189114b65f482ef977e2f4a121cb5704850a4e5aa824284a70bbc12982931d9d094e1298ed685df0bbc29682931d9914b61298ed4842f085c747852d1d09085e10b8e988a8f151c746852d1d05151e10b8e968a4f149c745852d1d01149e10b8e9485d70bac2978e2085d710ac71642e985d214bc70f42e9885638aa172c2e50a5e386a172c42b1c4d0b5616a82e505063532172c5331ab5) (q (ReplayFast.packedGroup 6 0x26c04284f68bef0fc413c868e85470a8c201880c8a3f213430144bd90a620920e8c49503a10fe61fc831d04be147a1e8c3d10979146e1f8832f04f2146a235c6e5149d038652980e101ee11aa2f1c6cb0bee178c2cd46a1907a1a82302c6250c0919ae3358a4691831edc3da81be917b28342d148b98ef2261c3ec48b793d61682459ca110b4122be2018405037522b6366859e915704440e048a99c060ba2453c0510069227647789e70b4515be2b7864e91331394529489390ea0c5452f405380a6292a448c06b00de071a152c8e7133e0a92447cded11131ffc6ff842a9107254c72f488180ee022c0e3487f80e601e40e3487d948e0cdc56885008e13007c00e8709148e1f94524487b8f5e232444448798e9e292243bc59115da1732401c3e90862294a18acd95062a365a3b9cd81100635fa284c5090ee6177243acd971b2a0c44439c56514a121c66ca8ab71b2d0c5640f831514a1189e31382e489071e9c241486f89ca394471d8e3e90db1ac447e897490d7232444f88948f9b1e744c7897c81d705ac53b816881b7036c52340e58dee039407584f08a5303d40e64075838601d40e44183997e335206cc1830f99019e452889b148e0364044803901b601f403383f4818f14a45254067818e019c0dd416d807e06440b6486984a21ed42ee44e9840a13a2367ca470786291c05b86ce9093212442681be815314fc13280a890cf294414e82868d5f294c47486af0bad219642588c50b150bde52882f715560bd2431c275063a1a3a3e9c83f0fa5218652388a30b62174223fc83f113e222a0e8c47f0926294c0e6894d03a1217e3fe8e4290bb119c44587a7078d216e13081cc90b3024c0e24857954a0d52427ca53099e11a2423ca53099e11c2421c265107521061b68aab06d520ee1ac8a7d06a520ce13281cc905f293c352846087df2944525804f09aa0bd403183ee90571b344f589d8870b000c1c281cc83a3000c0e847878f0e1772412c8f5104920a6082822b0385209e451888a904b1e8435c466f911219bc3da83c6904726344bf4091812203fa058c0b1048120861138240869f291c2d8834e902f08bc40b481b80be01640b348198b9e15340c44817820a016a39fc7390e7e059240aca510aca367a409ca0f0b49036606b807301b1141e3308506902329242c98add0b29203e451888c814f070c05381c6901b0c7413c825a901703e40e645ef8f5e1e522b1c09b0bdd014e029856314a11e4672686550c3a0f3c72a8e670c36187c20b87909013098c22243d787860f5c3cd8890900f2f9411946a98d5216fc2d64795919222223b1ca4b023206340c2470f915a22cc53046f984d21e542ee429385261d8a127c11318ce292c6298745049e31bc641464d85261be22b7c70f0c990b962b7870f05c9149e14985268a5f0a4c297442b8e1e10aa312c1130c4914c638885308507044c38882430506362a161c711058514ae08982430a5633b2168c71105a118d638886348517044c14548058226093a14fc24302260a7a126c11304990b86121871102260b846e9428d82261c44121828c8c27090c08987110c25182e08982430c15138e089824309c514ce1218711022614ca160c24302261c441608db08af7090c089857a8a5b044c121852c9003090c089852b19cd0b26089824305910afe0898243057d08ce089824304651266089824309323302316c00b0c5918ae005862a8c3b0a4c30e42178526085a311c2930c45151e14985468c370a4c30d46518ade1942327c56f0c9d0ba638782e885d71c3c70482ea8fff15bc71a47fd8ade38da2dbc8b30b6d128e251898f12f11fe60dd828904f20d9a02dc16300b605a23fbc267077e0c6c1a847f388823362140c3e711922314528827b06cd09f6180821114bd0376140827c81b7037453980da8fe31e1438c47ef908a211c0df47ed808608ac34047eb86360d0c1fa43879996087c66642a787020e1c52f42a185420a9c0dd47e994aa1b6450885a48fcf0f0c1fa47e597f219a45fb424b9b760df412547e38ab2048c0fc47dd949e1b6452784630e9e2b8c39343038486044c63382c886030c041818a5e8faf230444a47d39136222a3e8c087040e072a3e7c123030d1c9629f87248f9b36045288da31b4a1f161838d890f8735ac6b947c19b3e36841838d6b0c211eee1498e570ec2196c311861b0f5b0f3c30f84170f211eae529899f0bb21e143ca87978a1625d23cac7990f3e06fa37fc98d0dfd1d561ef831b06cd1bee4c3897c8c531d040478a4684ff13bc13f827c8017044c314800b0e8a3192005c28b001515be71786c71c61044e60c811318350a4e2b78a530df6292a121c2430eaa291c2d982928e1f3834705870f0f2722d452347919d8e094a300c6010b351e3e529827b0f1b1334234404d8222058a01bc04d006e00d214ac29514a5137626e84cf12f11a4e0c686928f1722941e1888a8f071d1c37381cc8f030f9c46283708eff1374267897c8efb19943338a608de31bc4523477b949219842fd85988eef292433085fb0b391bbe26081110d02111c01e86ee8eeb133c2584771931608a213bc25f04ee09523b5c03d00691da6278838e8ecf11a42388273015a0732385c70b0fc11d9618681cc8ec7395c32d86f90ec3399c73483e91c963942392c08f0e491d7e7288e628343) (ReplayFast.packedGroup 6 0x35aa4ddc6110c291e1e3b6878691b3295446c859e915b29544f588ac91ab293c35586cd0b99208e4fd85a288ff230423f47c18f3a208a3d6ca4f0d5617322d3c50b0b4d1dde2a387ac8e57085c2ba872a8b4f261c3ce897e898f36045288d751b121f021c4c8d50b4d0e166f18de507120e1426345998f0a1772281c55d0a0504ee0a7813b0a0e166456b87768437332c10d8ccc936f230446288948237046c2dd48d9822223624d9c5bf0b8d26c63d7886a86d302641b449af90fa14042d98162935b184c30a45d3928a252c53045cb8b56174a196ca51065a2b5c2e549358b7e1b72395c3cf082e1caa47bca531c96394447b461f8c3e105a46cc54313ce111a468c22f0b9911be2ac819914a50a4e2378292822723445de893502251e4623787908f7711bc3dd4303926a2ef4181464d88de193230ac8d10c290a0e49a8bbd11b20a0a295cbbd126a14aa31ec8d10c7910b6468842c853f2ef414f42e191a22ef449a88d905c1184e5de89350c25182e5de89350c15138e5de893509c514ce4688935177a2364299457b977a15ea296cbbd126a14b2400cbbd126a2002164cbbd126a0b22119cbbd0465110e49a8442893324d45de84988c5b24d4316400b926a002c64e8cb2879f11bc1e7441788de105a4d5c8d11b6926a649a8c9a934f24d464c49a191a236da4c2c5430b3d25ee111818f02d125be285897e8b3b22c42d985d2887310e42ce47898f12176a1f5c89f11150b0608383ea851b24d44688bbd051a185449e82c08f5b11bc31187ac92cf1b1c47c877514a5016602e8059042125864c486ab12ed257e4c7816492b70dfc0e6467394aa20fc339484f8ab2213a38bc717099e25d24acc8c90f5e22324aac60d051d250e021894292a723e42c74951931e25da4a3c3e7118a0da24a1c1070982058a4a0c98711de25da057c5a1161e237202fc0f9015e0732019c03300be10ca49fc3e5052122de52a883f116d23fe08888fe927b35fc4388d808c5724d464d862a927733142b3419994aa23e42da4197832e0664120433594aa150c3518b130b41087e19b8ad30669086e10f821b039924e60a28a4a926f041c3414935991e06ac64847f3996e330c3f9414990be39520a3c149028d24ce27f892c9263183c29844c5853a0c0452f84c505f5029605280af040124be30b8626925b13a40e6808d03950dbe1b78a8306e1060e65084411952060a3e8c111021308ac3e840ff821203fa15fcbbd14922f943f282be900f2ef440348fd995632fc47e492b8fe23632226c4b5089924a63d187a9037d249e0888890924b024c0e149238376026c1b346cb8d921b2c0df42158632085418045b9878e293a1e2c6b10b710eee1dd83c480c3018406f483390660d0c0e684f1052d247e1f385c6923b0a3c66a8cea92370c740dd40ab8156073248ac9150b49222612588888bf304842fc428f91b20a3a089c8d9022514c646c85308573236415c463391b218ca135c8d904d50a3646c828c8c27236430942c191b20b0248bc53f022211145608446922b2bac2d1491393b61df2488c8a31129243e2ac809906d509b61368254921b23e44cf897c896712cc25842939c96294c16a8e550526196c71f864d1c76139473340df948e00fc06f490b87ce1e04484852888eb048c23a490986e201c41b340d99b1e03621a2ca55107e0d12481ca5510961692394ccd90ace15ac39448ff8a7e070a47ec44119a923de7318e6509ca38ec32e41d19cba397c4a781d08ecb36546cb823d0ec91e36529878d099a029423948f5840a0722478c1c9038a08bc04985d28f1b1e3452943fd94a20c641fe484f94a6048c42748ed8412080c52f48e58f4a226c44548e39b2a13b46cb48e18f4a1f4a46fc98f0f4a25da46ec3230b49236e10082050145067e52a88ef033d236667c822f19ed09361268c6718dd23466d683231b55074672e81d11cbd13862708717119f29444cf8a5281eb2944137837101ea0be2465c2650889231e40f830d14a1230e2a185b49123023c11581c311032a6c0e0431f948e06ec05a831e90ff064c0c78a5e90c70734274808d10fe220444880b2909b25f45728974852b294c14a84d904f62b042e1483d8066017c0c0483198a618146418c850e8a31942bc482b8eda09142ee48258a161d3c39840bd8a6e1112024c04901791ff64ed8a608a9f04c42a745c18b8216fc17847138b8216fc17a43c5878a297a318c1c91502072a0cfc83f0c6106660cc819f0685153e2a785f28ad3150c2b447119996086c666435786ae2a041ac463193ce15a2317c6310c5e332c6668cc3196e2a82328c3230636162a327c89b107e22520d1c5d10346174a007c00f002a0a2413a83df06cd15a652a859f15de168a2adc5bf0e2510ae6ca88311b2d0bae525837906ea1a242ad42e585d60b92161c2eb0c9d0a3e14782c285170a2c643424d849a3222172c7fd0ca10b563fe8e44848710ac6f48e0082270b943888243022615a2168c2d10e220b546be47ff85a235e23f8c2d11aed10ae21587fe85d3381417444e189c2292a3b3c76714a5142609a85088df304dc48286f8864b0ab40dd858510c509de155832504ed025e41f882a8123025c04847998f321fc2390c7a30e4120363a686650b2511763b6845c8d171a2c52746e594aa279c47489d08bfb20f42fe44f78642)))) (q (q (ReplayFast.packedGroup 6 0x153a1b9c37b0ab20c6c1ef809904f60dca284c1310a111be609a86f88153007c00d80a88eeb0fb40a184b50ee9203636386a281eb03d4527421f843e291a3d3c7a70db909de1f88276871f0e3c52946a980a615342c9409f8f3e1aa2048c09f01211c8642287208c17203452445f7863a17da02fc08b00bd14c6305853092b7064424949538a1624a44bc46fd9be237b437e45d38ba6397a4a2c22f0b9924de2be8e669247050409f81ba900320042984919811a02ca2bec57d1cb907fe4a28e5e83ef1ebc4ba406f83ee01bc0ff48fd8dc6230240accd512a914ae40a88fc851f14ac1474909918a270a307c4430c0d182e30584410c1d23664f185a2918f1e9446288948e57186c297872a90f3227c4db47cb8c36105a21ac4d914a21e7428589cb0f96137211fc23f05d110be217843510e305a45398166906308bc374424f849e269a416cda113551eee71f82d50f7503d63a780f4902b191466a476b9496319c3a2828c80c7018c1b8474993161d242db46fb893e1cba150c2a10ed504ae31f8ddb025515d63d288ef0df5105e10b852f079e15d4162841704a5202e1ec8a5e889f113c54584488fa31d342e74791827e24da38cc6b10a1624a438c476d83ea1d92393c77d043d19162b58cb68a47191429844939cba397c21884950926148a372c525137d196e3a787268c9b063c4e6449185aa39521afc49106bd1916263860e8bf7314c5258c670e8a17ea315c9ab10e2205230ac039148d01160228a4b09b229444e78a488c1b362404a45fd86de24244ad452990f20aea289c44119a90e6644d87a511150826464864e82e30c6c120837082db03a4072412b9be215bc454885f0f2103f667782b881eb1b0439d85ce80c7242403185288197320c4d340bd8512248a022c4e114a602f41158a5511f20114527858f115a04444e485810f9a24e4359850b149605a41e3817302e206744c280cb153607040fc8093013a166a065c1f703860274049859a812b367c4d5404594a6295447c8a4f017a294452588e101020f7c27085130fda137c26581110b021acc3588939115a08ac3d2897d131e17f40b684fb02d225ec0b98171008a0b7438a83ab034a0dbc3e8812b00be19f4104862a808b2954456858f14a229e40228095113629441ef811104560ec41d6860d01e902560b8817311360f7c26f860d007229441ef811114aa08ac2cf819d11b2261407a844507320cbc2bf8505012a1f4409580fd0146032c02f86148c5711141bf89f48c2b0c24108460d83560f1c3e8882b0eda19f406e87df118e0be207ac19d130a03d4043c4e9039a021c0e045fd845604440b145fb8af2110a2c4c04500861f6214bc2ff052d15f64f68e5e8aef1b6415d41c7838a2a240e34569888632aa28ac67d0bd5144e52a88f90b021acc37289f10f460f1a263c4430c11125e18d842b86860b8a209cd951b2e10ac4168a608823254c52a413b8bf604ea1f5c575082d0f4e6ba8d8881fb150c4f581c9088a03f447643a78c1224c20e9cd9f1356370a080c1d303aa0d9a07dc0fb020205a2186cd95061a365a1c2c4c713550da620789d885df00f40b142e386e20db4137851285a733ac147429386e2242440540bd817a291c3d283ea825707242b482008253294410384e9063209bc17c40bd948e0a4c527812914a6295447c87a509c225d449c83a71316260c4c788ad148e27c4088886d02560ec444f80bd03562a6c0d2859f11b214444c289dd140e27dc11685150aee00042be83d308210a4e52889b11491060e4f98a548253291c44f8c53100a093431589a9100e20c44d38caf0c5e294c2708e6f13a60f7c52a8e9b11f2293c456858f194232dc3f98441030618cc67882b905a2292c63384cb14f21d142bc84430c12183414787ff0f4a1bec4e1886d12ea25f471d89390d66263c4c1898b022204a45e7880718a615e43a284430c1211045238e4b14a6373c171829b05a636046b58d951b1a18ec6708d731b46183c6c489a10a62367c31e8611135618546e489d11bb6191433682c305d20a4c42f8e550cb619347338e5d1cbe253c24a894d070a14941218be505c104a605e81ab153606942cf88d90a2206744c289dd140e11144fb822f0a2a27e400085fd1056162420880dd1232104c17c82ef13f603dc24b81cd02520da24fbca470382024c4d7877d149102f63598939148e29544e187a5149629e426f84cb11f20f7c44f89ff045e08b428a85fd105627e42c480dd022225ec2c783df017a22b45238a5507be227c2a4855d033a297c2d183c70a8627742fe844505f203dc18784e9038a024c52489f7066d02f617c89fb01460c2407b80bd14bd27fe088897b14f2137c2658a5511f2163c0b4805b02e605c4100820909d209bc4ff89b1149127fe17c80f7061227d422249fb832201742f549f994aa291c0b98a490bd623342d989f30bd9145611786b314aa0f1c28586db0a2a29224fbc8cd0ef927d629d8a5e93e710fc3be89dd0b45095613a825493e3239c37d49ef931e25f2296c52d0a611bf616182e90caa217c37e864c93db124c24a81cc93ab16bc3ed49d394a2291c4d88a4893a337146eb837d1bd9273e46489c2939b089c0b249cb837e16fc12447c191f21f024e4c8fb0f311f0635587c0938b26ec30b49c391361e9444a49bf8c260a3430a89bd860e) (ReplayFast.packedGroup 6 0x6be6508cb708820e9a0c5c8070c4a31bc06585790886144c65084e3088225520bbc9290a1206fa094c9f90a8d003600682af0f721f4c52a411f878e0672006c00d14aa20fc1cc400d801a292203fc6d700fe27d2006ca550252047c0068a470e8216c445885ed035e047c094800d148e1d042d885ed02ee062a0f2c483122106be4da8b130dc61b843a086ab131a08a4494897f133210fa0c5ca550dc61b8435588f9131a236449485a312fe27744cc899d0ef905de52a86e30dc21d0442287ef0d4a164432387a90bbd04a60068a470e821aac2e6400d801a02043818584801b03fc00680b901021c0c0dd411f94a60fb42c640d38a9a0872067c1ab105d03061e3859e81730cbc12a407f85fe01fa043c2ff060a021a059c117039902b6274830f11d902860a1867d0315021e10c821480ff09bc17d403b812a1b54186823d043624c2006ca55001a1ee415787d2801b0034524403794aa1b341a2400d94aa003441f88e4801b09a400686c707da294c01b807f04c6295441f803b085210941ef8a47090a20fc3a086ab140617342c881ab0dc6291c44f84ab13621cb41f7864b09d2216443e407f948e1d0443087a50b62227c52a883f12221f6446689971322060a01bc00d07da294c214842507f60f7c06086c714aa135404080b50b0a052c0288037006a034c274883f0076130c0d5819d08d615341fb84d1010e095c050822514f608c406781e5039a02cc10482a7023e0bda03dc557127d00ee52a86cd13d61682006ca55001a20fc472400d94921aac2c68a11007606ac26a80b9154e03fc131825d015a291c50186d7001a013c02881cd09d206ec144807f040201ec0bb83b5096100360d78a55017200ec07f825d015a291c50182630dc61b842c68a1107be09a447c835d001a0ccc09484f50b32145a094ca5503561b5c523874104d213544f982f110ce04a4051820106ca04942e082e30cd21b2c1e3427d877609f21aec8f9035609a426a81bb029628140ec8257078e049417187850df10b8e36b84d513e60bc405180dd0aba17744b485d8835f02e42c68a1114aa00ec36680ff04ba02b426a8aa7148e06ac50186d70e8227fc13186e30dc20f7c41c884506461fbc4e389c103b216a40dd85ed013619a432385f3035e013c17181cd09d2155c2a4807f040215c4059817706ba0e0425885170ada088c26241af84ba03fc0ec80ad148e06ac1ef86d709aa145c4b489f305e2219c09480dd035d170604d86d713e60bc409482e3039a0d7403f80b2835f1af410040b98b1a295401d86e30dc209a40d78a5500761b8c37082690e16295401d86e10fde076442280ff0dc60f7c26a8081037602e42e089290bbd1c2e5008a46835f1e643858a55007603fc1ef84d5010206ba385ca01148d06be37186e112521c2c06e80b90e4206ba385c2f100a601440dd80010bbd06be0dd81d9078d00ee35580ff0b9a1d045238081035e097401d41af8b1a284c2e6873504d226340d7408781a61c2c05081bb006e021a0d7ca550b42278c47c81af0a2103fe0d280fe835f226c4e187a511761f844bf81af081d285e0dd850501fd284e41f8a54815b020401dc03b0375018e05680629423295447c858e94171d042e64a078e821cc2459ca550db222ca423ca530246211a502c14b03760144198419b83360732501c54d13fd1e6604f8799078d280645889d2913b227452a49ff8e821792385c2690172097438542fd839a0c6402782fc8e17226c38549f994a639341f4875e829705340a5470b85e20bf43cd881f0e15087609282568433087410c81cc9107220c72e48c180a20bda396c8c111291b2e2d485ec854b1ebc15240f18e721b2c2e640d381a603c417e411994a6046423e872c93ef173c4ec874d081d0b8e27582e293eb27cc05142e3814603cc17141ff83fe39724f9c04f060a0bda0a5c14b0375274e2d8898d12521f6201dc0510075274636687390b9927363ce896f930e239c4b7479992021e622d0c5a11626167a4e4c73b0b9926de66a82b892a7241448389529343291c2d786630ba124d600c801700361cba434cda30c7915ae498856b0f4119163ea897c84ab0aac12a460d8eca07cc471445194a23604183860c809b08ac02642c5896a044429f845084a70b14129428f92aa191414742e99bda0ba2415c9d105d11e2639b83368edb1ffc6c646fd8eda238a276c1f509d91b566c08a511aea15146c48d6b060e025216cca53141a1e2215ec2bd05b11a466d189a88d0f377430c86fc878b23cc36a86870d220f12297ce411ca239a430d8217058a094c1f5852f07d2398a303cd6b0a89144e6508ca90c0e144a2adca510f3a13842c08905120e094452584350ab51eee6ee8df08c23090c17487ba8a8b151404a882d0aca3604308471f8e3e039220bce63082d1e8665084e31262110210ac21504260c0209dc13b14911e7e3d08137105504d6098813510d118ce3cf893485a318cc168426b84d60b4231ac6330c690f3e1358634858b0f3c16242bd879e0af231ec9a10c7926be4d08dc8935326846e3428b851626a2126c24d13510ae667882b8934f32144d349ab935e291a262c4c514a108263cd82089217231448548d991b2295232dc65b149d261641f89b08f83267c3e045cb8b96291a427c84f14a516762ce8a46815f02bc52a454f825a)) (q (ReplayFast.packedGroup 6 0x29542dc839b01c223242848123101a061204fc24106b101ae5258a4f14a6048c482806b013e1aac4c685b909ba1a3412b406b91de292c363858d120e241452788c90a12294c2ac85f900d6115c21980e70b7209441c586ad03ba244411781bb148e24d43ab40e7825a0ad2033c7b907560e8c5258a4f01c22324529839b14aa142403386c711de2414483858d01ce04b42df81fd00d610d422b40e781c2232428485b90489019e00a8a4b0766293c3dc83ab0746004407088c914a6019c52a8509024615641cd86df01ce292c1d983ab0746294c0338a550ab20e6c1068a530ab2292c0ec8a4b0d12294c0918559089609cc33e809906da08c4273444b94a6156456085c2841b115c0ec40e7841a06440c6868901ce23242848173101a294c36c8559093e028a073c76708d20264061836d0462291c073856308950836525845709c21f34440406b8ce2294c2ac81230de619f40c8806b0419112e34181ba83b3117c22984f7043103865258a5302461564528827b09b20bcc0c280e106e619f2033c3a307360eac3dc82b114a22324033864f14a9019e52888c903b2293c52a82450dc20e2c033424594aa292c529880d08661534356846b1061019e48886ce802b00441d1839b07561ee40d5801503b200bc01382b1005629240338a4b149e29444cf886d048a295429f88f90f0a1b9c39487cd0a29019e529806714a2292c52488ab0356203452a406788661534356846b045e1ba200aca550a0a030c06482ab14a202fc1d1839b07561ee4033844b149629441a680150002004c0d588f9120e29245298559024611a4527886710fa142c049851f0ff2166a225ca49149e00040d588670d621acc2858093071621842cd851f0e19019e28280111496030c06482ab14a20d342ba80bf002a00043dc897512f223e4483898f14a619c4225855902461c1c2348a49149e135c528839b07620ecc3dc887d09321ee4464843d1222019c52385770eb21c7a406ca530ab206440c686890fd601ac33e86710dce09cc1b7884b101901ae3a3806b0462291a455ca491192193c52a48818a7e17ac37387290cf9091612289ce8ff302743fc487d94a22154442838b149210d44d9434d89c2267c52985590699219e52488c90a1214fc1a842b58b7e10d40fe420d94a61fac1fa875d027a129426b820d097e0902008c2b7056a141400846a9845e1cec3a543358e8e1e0c0e68335101a19c65298559093d004615b82b5149619c4008838081cf291c04480d701b6061c22b80e70d51218e4cf89cc90c30e2c08f4671876619c404d817e90b7155c2a4887e90b32404529448d86860dba0a3c8ff028e218a1b4c55306d10cf65288395091a0cf23bbc8f914a5154617d805705e10cce08884c10aa10a266dd8332836b0a2452a40f1949e1aac07841839d361df40c181b51b761dda42bc9e112250cce1be8332909f0c6417c40c181822952426c6bd09d102ae0c3805501550be652882f914f20bea2d0c5a114a91dde6f283328b5b398c74d8776838702140d381c286c70d841b181f8837f142c0df89290b590ee60ca818681170f041dc887e80e3022c03881f8908b0f041dc86f6889f0994227482f8a9a16422ddc205031a16ea409c9ed11960732407c20502792006088853f110223fa3e5c2070f950b161f681cd09e20994162460d8c1a26ea3f4c2af14a10396027834081c703940b680e309e115de06f866b09e1055e2bb8a4e81af05640ab80d687230fb437b83908aff15b42bf47d38786020c1a84339811a0712123c3390f3a275412347cb811a070236ec7a90a161b72224c25f08911e6641a89088167115c0c3804f01651e4e06e85c28f0b23e436a4055830e015412b41539192054a39ac59115d20aea03bc07712f1034e069872d952a0602394c08d0e430dec1aa471d91de2582385ca55109622cc58787e88df3279c1e5428794a20f7c14340878632021c04681c68dbf1aac38e46d5933e1ebc42646cb8a8616d2277ca5107ce13bc53c82f88c031b7c30046c184d20d4a293c65d0a4d0d3e049808f069d1af602784188c531e944134147845e18a4042814700b51ae604284d08d4b22941a184d106b2023442d4309861223b2343c05108ad17ce1bb826f0f01176633e81868ba717bc2e2c6b10d660e2a050c1170141120e0a184828b83063408b81868b53020c06d45999496050c26a821c8ae3088c0e4452b822213ca28bce4b1c82394447b8e690f9514263cd864e87ab0f5410a4077962225da035c07700d60db227ac07d00da0db2268c85706a5131665487f3198a1ca2258c7a5101d126611781ab0b99122e25a81110cfa050c4384483896a1a4a08dc1cd09d2046a221c98f131a05a221fc4f5139510a6149849a8807201c3128c6f019632ac24c852b03150fde52982790806213a1e5ca55107e167a147c4e3051d0eee65b8800874f174c72e4399948e22c424543818b0a285a1b2c3cb0f250d763c286b8868b29541c5859e866726a43208686865f1b0434241a1810a17120cdcc7918f6292c0d0819a861f1cec29f808d045e22aa186ca550db2204a171c22f0222058a144c6d90b49098e0d586cd038d0956191831b111508f652a884b0a1908c6451884b118d089652a8a0d120508760c8804f08ad086652986d10935085625f875884131e744c784b51219) (q (ReplayFast.packedGroup 6 0x66609686dc832b087452541838b82292a0bfc8eb06b905b63a082e2826b2744527412f93fe293a093c9c9149d04764f98a50821314bc28b4105906e1e1a080ca550b6a2c2c2cf40ff8e6a293a078c9d714a9039e11a83d481b3215430040d787f603fa064c877149d030e1588702817f27943a4409782621e7a033c80b02e1011604684d0805f22f452a402b8036005c0cd4027804200740cd4015949e1b3439d85cc802309841bb8356800f292452a8a4f0f72004401388f9013e0384073802f00221ee401388f90dbe005452583a307360eac1d982ab056200ac0dd809705560ac401581bb053600bc00887b9004e00541d1839b07620eac003808f0f720eac1d8839b0746004400a8027005e0a6c15882ab005606ec0038231149604740f388f90dbe019c44280bf0f22041c01b8109105208ac2a18425083e14ec29b84f90396016c4eb804510e21cbc2ae826f020217f449f887e817f1ee447c86df017e292a033ca4b0c9e24441c586b30f4e25d402984e100ce061204bca47011e025c3cc80be812f1ee447c8a47011e036c525811d01860b7c16e80c9030a01f427a80d70aba042404b86cd11860d52061c8f90dbe292c523809f06de0ddc34480f10d9a1a2c06c80c281e3291c115810509f21d2c49640e794a223244cf890d12ea21b44c586b307161054488843d078e291c44b86a300d6249a06cc98f020e21c2064ca4b05be0b74137867d0309030e3668a4b023a079c07088f900ee25f435984e10716061c0c2819d0a9a1ab402983670e7a165c45d8368817f1e4408383f50d1221c420f842106a1019e34483f4800f228c0f380071176199c033864f1222024c1c585ab0ba208bc39d86d280cf228c45d86671222036428040078462292c08e81e71ad6038447c809f017e019c11888a303ce292c3a686650e6e03242e885ab0b660e2c00384e103ce0e2c39b8a4b023a23e420e85b908ba04d406e89210186292c105810107721782061c0c304c5001e39b8007023a23e436f897512fa263c083816702c60c340c98191031a06543f585e10bd21c6411686db04160374100826306de08ec0938a5f03260a9c1bf867c80cf05b447c86df1ad602fc07082311496138410e812f01e2201c2fd88a303ce1d146338ce100ce1acc3d386470b21019e1c5891101ce192c2dc859108ba04d44ae87d91242188403389d682db25d44be86b3131617e41c5840f14c2168c2d289dd0366150c37383f50bb6098c34480dd09d204040278188825f08bc082873b09f2072c274826f06860dba078ca4b09c2087411888a303ce23e42e885ab0716039c2dc845d026a037449080c306de098c102834281cf118c47c86ad033a1b5c21540c38a86275a05fc8a301c2024c06488f90dbe292c04f81e7012602fc6708105100e17ec451874518ce039c03380c3043e172c20e838b0c962442073c8f9013e079c04980bf1146039c07888f90dbe041404f822f0e461d0c03b840f131e205c27d85a3107e2a04373892c81e3172c3b8838b081e275a073c8a303ce23e404f80e70e86103c0cc40e791f2172c3b8838b13ed0386466899d001103662d5838a819319943c440c38a86292c1178743039201d4530820513ba1b9c33e81cd08860874270897c80cf0a2c47c86df18a6201463780cb195e32ac6628567013e079c05f851305721fc41698d7301b2002c31786351b1e18dc31e81050882328445186f1179e39bc36c89b9136a32dc0d7854500ce3a6c3f288f90cc2215c2188e3b17ca17e41468e4b1b8a0a2446c818280cf0cdc0338723131e01da05fc8a311f21b3439d821f0b96199c332838b122223341b485530ee1027e4cc86ea805700541d9802a80d71a2c1b44067866e08bc4d5402f80221ee401388f9002a292c1d9813f127225d44cf8a510e2a00ae04d817e804f009c52786b51496294c2ac8123004e1ee41d9802f0056292c52985590246009c3dc83b307560ec400a802f14aa293c14a8a51119214241cd86c7120a241c09f8067120a07742b18251148e16fc36e40678376030c383809f069a11f426b80e710fa0f1c48885cd148e08bc19a821502da15da015c717013e04fc0dd84f6804f2954013802b002a292c1d987b900ce00044298a530246156414a85f914a206ec464856301c1019e5258a53024615643dc8067113620fc21e829514a1019e5258a530246156409783b314960054527802700a600ac03387b907560e6c1d185b901920e2c46480e114960ecc00a8a4f004e014c01580670b7201ac35580f1128a1c92035c0150766292c0138a4f00a600ac03385b9002a0ecc2b180270056292c52981230ab20e8c1cd83ab0bf220343a386d1037619c437980c3017e1c1c234847d085e135c397806b06b104be14a8a5081c3244452340c99496294c09189070d621c5c346880d030d027e06180c908d101ae11a882080cf294c09185590f7204bc09681310dba291c14a85f914a223242b181bb0da2030c0738468804f00541d98a4f14a60e8c3dc80e100ce009c52a806b119200044298911148e158c2fc81ba80d701ac35986330b7e17fc124406b8f720ec400a8a4b149e0eac1cd83a301c2019c0138a5314aa01ac46485090b72076426b84c9101a1c5c21986b10a1608e435685f90716077411781bb0d46085405f809e83b3292c1d583a314a6) (ReplayFast.packedGroup 6 0x18ce2d888a30fb510de52f88ed086d01ce18d87eb0dce01cc0e6462d996e110465f89b6852b0a5452944a38f3a128a2bbc6330ad109ae316826a853f23a42bb423384660a7a38acda513511c366d289ae8c7b369431e47039b4626ba309c6131059172e3ff85ca8e031ffc6c746258fe2172a304c7f11b1d0b4e66b82d2843b0874657424d849a32b2302c24d195d002e126800a86070c0c30445a9860632aa28cc8070c09136e4038624841b136c28c4013802616a20d9c1b304191be625a88de8bb7176c52445fd909617f2378c6f914a90076425801c863b0c7452a463b8c76293a31cc639149d10e621c8a4884c3245452a419984de0982082c7a3020904c609881988d6b231442488948bf71e6c3eb45e7912e0ef2127c24f18ce087435a88070bf5122e3d2848a84d718bc2f3826a8dd7263436ec7a512ed1b4e19185b68a9f1ecc2a742338466189235accaf195624ea2b0c8ef0ac1153e2df854e8b4732dc22085a2852b048c14a46a3849a002c657862e863b23e4186425b863a096a23fc6e108fd1a0e13b80b481e3150c078446f8aba11ba33bc22f0b99138e4cf89f08777138c1dd466197f219dc5fb464780860c7a28bc8a30a2d18ee39c88d481a7292c2a6812501a515ae13280f306a507ce0f9857c877715ac1dd452786ee210a148c4d305210fae29383ea88d7153423540118636004231cc6ab026918de633821d0016093c657862f1496291c40385fb195624ec07e82d10c7618f46d18d8d0fe21fb46b545a9948e02d42d446338e8a292a315c4510c5602521aec20706f60d720bfc79b10a605fa310c99908e515fe26c82848a3314644bb87b9050914f6527800d149511660428458878314f411683c10afd171e3de87c90b8d00de52a8037162622da2fcc5f90375185652988af0f1d180e4cc898312fd0dc61a181cd0b720dc212bc72d04ad18066c08a510b9618ec4de87f086170c2c184428594a20f7c14245ff828612d44b345fd86460ddc1b745e7898a03f22f0c73b0c29176e33388bf0b2901fe52883df00fd144e098812d0a250b2e451846484d309a41654045868601140e64399873224a2297c52f1495034613a80d106dd11ce39b874314c100b63fa890c805300b40144293852611ca2e5c6370c7224f46c64579900e15e22e0ca510f3a1c022decc6f0195061e02a8767030d1426528801f00421422130c021003609822dcc27304de233a2cbc37106d60f9c2cb45b78f3610f22d1ccc319b100a601482f087bb0f741ba836e815f0c8c057448d86361232284c3df0a1114b665084410a59166e02987b904f60f7c26c87fb05e116463a185b68a2b319c5258c530a2916263d880c08aef103c53089db13b1007604c801c8acf1c3c4d045638f4a27c22adc67d03110a5e3d2896e84c30d0c13082968a77138426a83fe88bb1ccc22e425b84ea096a29bc55d0b6914be08b818d031114ae1ec8210805f00bc52a40ab80ea02ac0e4449d8d8e12744a845138a16144a28fca550dc2089228bc88d1612222a03bc7a5130e01da038ca4b031201c433e4389942a1d4c4ce838887ab0f5452a45158e8a062a087c10f11e9144e4cf81f6892f0f7c24b43a98b620ea2284ca510536213a27dc55d118513e6055820089ef1ebc1cd44f58d56281a24fc4c1093d139e3d784e689e70d0c26844e78ba60e6a24fc6930d120d0c02086e883f326340fc448b8716209a018ca4b03221ba4018843288fb1acc31941018aa60402234c8510c05118e2a1810088c3065c05940e594960644072445f84ce155205cc25f01710e5e18d86e684db1e6c1cb425984b209b222ec74d0e61054e3d7815288a715342fa42f789c2267c17b444f949e1aac230444b81121c8221fc7a5128110d638d8a52884b12e40c685ea882b0e3443f425d84ba14aa177c4b90b0a0444177434d94961a240c44279933e294c52582790699041647d810483f31e9403c41899496061c53c818880f31aac03b406d80da01e40fc43d591de0f52201c27306ee0daa1fdc8c90f3624421f0c3c30fd50f564f48100877312941ab43b184be13ca1d5ca51103a16f21d2c93909c206521d1ca5307da1da216cca53133e0b621cdc8f9133e25d21bfc31b0e510db6098812d11f2267c3cb402f941a00bc57585a486bb026448c4357839a13c422742cb8b660b2c3ef433984a21b7a19bc6cd0e761ab219ac90504a216fc0cc40f98ab202f2079c0f301f21112004c9a500110cbe464850885c7014c3b142df896a1292155c57305550b762f3821e8013235c00442c99496133c3e742c18246015215cc19d07162952155c3e10521008e2f5802308ad02462448240809b01340d582b90d9a2952026c04d14960aac190831d007206ec048858512720b0428242b984561c92026c6ab127212d402642ab8d56292c49c84b5051e0aac1a1897112c625cc35986b1056a1e0c41d88a504d2162402642b58a860d12155c6ab1496005c00d848a851f04340c68870851729543f788ac851329541d2850c812f037413d8859012d0a1e3f48286849314fc19c401d803a005c1918343108109162ad8a4e843b0a2c63c824d100a314c54c8c7a80ff01fc52840b38166292a10ac74f065d0836147818a841728145254205906a21e20ecc6d91049072e285843e83670b24201403b807629420d7ca0b149d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d63668015016901b61df8a47008619dc04480d50a521a3403640b594a6291c33b80b7152a146c4a180b502e902de52386770086083405b8165027e0c9a106ca470086083437441758cfa2a545298559024605d426e41658982059212cc96512da175210cca530ab20dac04d821882eb0c6c52985590cfa05d4338840307e6026c15086d0845719a4408806c83fb13742ec412b8072292435886b314a21ebc529855902462944464838b112a171c3e4858709c204ac0fe41798456292452885d302f108ae3f68a4682f31b34093412b95821e4a081c259037503ee47c84f70a261ac41c540b194a60fa471d8d7f14a239bc2e5876d0f0e10b409540618aca26b201cc6cd007205e439d85ce807300e43558134807300e447c8103148e014c36680b101f629441ef822b028a04fc33b858109c2001c17b82f104ea248c05a80830f4a018434c811707c108ae08180fb14a2291c058803911f2014c366818587860c6c3a38185045e033408c8117031a20620c2c31b07861d1c49a81190f4a0612066ca73046a089c1ef831b032a137c26582410fce0dbc06682d700d1061608b818d051e0e0c0c241198e42073207dc03911f229242df899f0f3a21b4486809f131601ae3ce800911f21b341c5843d112e01aa058c0390d9a00da01cc0390d5604d201cca530206291c52480530d9a09e418d874914a216fc07d8a490e9229442df8a530ab2291c13c810307860c6c3a380530d9a051405886c704a219c40ee867d0866153411b89350e5e1ba4278813d00721c1c0e785f88163051413c8103148e08ac5298559148e0f0c18d874700a624d405884f10106166c22182e30e5e09cc3388219084e107c2a540fb8cee03ec2cd81190d8e09440ee892304be001c34b411994a6048c34c40fb94a615641e1831b0e8e03ec363867102321cba193ca470786146c323420d948e146c0218327124503ee1e1831b0e8e294c49a84f1041a263c147872f0f060f8413984fb0106086424d8039084e19fa058c93507860c6c3f583f5031a04341478763027a10cc07d84bf09ae02c2221c9350e8e149c3c1867d021a110c3b144dd94a609cc23d85c285c70b8c0c6810d0887110c3bf427994a6040c5248053107e001c4e7857e83ef0fc413c4103949207dc22e81030d9a23e407087a50dba027c4c582950b691176366845c852b22ec2f341f78d621acc1c5810311f21b3452480e10f4a162c445809f1176228434583688207292402986cd14a60a5442988550a161a34091810303ee1cd452841f78b7e09440fb4295949217bc5288a530ab20a5224eca53051e263c24e84dd0eb905460a282ba803f008400f8460829f053c0a888e28f13005c00c8460870713844f7411982320a3c3ae8a5109c20e0a1d1c74707451e1e2b286908df7294c1f687470df50f5652a86cd07a91e166dd837d125d1a66346810312e90ade15b86988207014c27081028aff15fc528459b8f3a166c52847718716222a333ca5511f219341b6828a8ccb295433386650b691da60ca848c8ecf216c1844725996e1c92050c0a1039915a62b4862c8ecb05e43668a5485131ac4144475b812a1c3235ac8a30f4a1ad228bc7a50a2d01f603e83f48eb31db438a47579ae61baa392c5690e491d2e0a285cc8e93294c2ac82948e6b048c26c81028e631c24230439b828a050c1cd46eb8e020eda2b3ce5d1cbe07fc401894b0acd1afe67086ea80e7206c039464d933e21b2322c64d046a0902275c7bf0c890ffe35f83fe82f3049c0bc88a314aa1ac43d2838b112a194c52440a38aba13ac051472d91460e2c2db45f5909617d2255c6c7127212ac4ba4383931e0e0a393c83f13b1148e65b84410a451c5634887c50e291c9665f86eb88822472367cca10e450b3e13382ce8c5718ac30346c1896a0a3a35bc3c3114a256231ec6b112ed0b7639d82dc81db19a40768a4680d3064402780688bf71d1c02686770e5d17d645185fa86430c8448d4475899e11d2040ca470d9e02022b9c4b500b514660a184b90d4d129e72e89571cbd11863b2887287df21a41b2863c871b1cdc3e8435590fe022c1c68354876f1a4438a8365927a3622107c2410a92083a0d0c09b06420682107c20f091e1d6a12bc8a3111906fe5298559052a292a040c081037506be37181ae82b312d40b640f78cfa056413280f70889065e0d5854d057504be28c89a718ce15e2081c25714950326392831b0dd612a425784a7156a15b42b9810301921bac2b9856d094e12bc25487250206153418d8a4f0f82294404783c3025e0fd2064c0c906ca0efc5278a470e8216c42a687c114a21aac09785cd076e121437180930a7e1b044e940c9949e291c3a087c114a20f7c2a683ef14960c6c35580c9089e06ac36b853f0dce1ca40e6412f88c2292a081ca4f0f8204bc52383c3011e292c18d8a510d5602040cb8053009e01442fa86e10dc606fc00086b70376040c29f8726832f04bc52383c3011e292c18d8457032e0fd2393c34306a904be52786ab025d1c963758a4f0f8229440068a4a8dd71bac3558a4e8e47183c48e84408af729245f287e50af51c861ef801b04de1232230c37b06ee118238fc727148d1c6e45d8897112916d62a9840f0b691c663a284c68dd723e437543138a7e2242184c191031a125a056c0ad062613a2056c3090159) (ReplayFast.packedGroup 6 0x14e413785fd07ba0f94176887f08ad0356009806d14aa2924529803714a202fc066c6cd0d16038402682950f4a23e42e6833f0c061cf453040bf82861b041e1831b0e8e166408c40bd914a0f0c13640378d9a00da05bc1cd04e60a4a05ac053066102c62ac8a51050e09ec1ef80510179022e18d83df0b3214bc21540818aae0a42036c06d148e29540df8a510d9a049c01686b30e5a2922036ca4714aa1b3439d841d0eca04c452a8a4700da2944524802d0e5901b600984d5148e1cec0a18a550d9a10742a680e514aa1b3439d841d0a9a049c01688f90d660e2c2d2855d0a5e125c245404b9b9e19b40258dda80d7373c1be863e80971c0c1b2870c8087220c2538a60805b1b2435881268027004c52a401998ce15e200acd7f14a21db43c340138d9a00b439d8013028a1732009c013002a00b2009c019005a0cdc025831b00260f7c36686b10d6614bc021842b14a623e415c40198096004c00c806d00d6010c3bb406d80260064025804314a623e401686b30d620e2c3d2809f0f4a02fc47c86cd1492038438d838d06d1012e01686cd0096049a035c19509c21602025c02d0d621acc245404387be136413d8768805b1d145e884db00da23e452380130116319c63780cb00d616044ce899909c202c474d8e3b01860f0c18d86cd149219dc1be802d1b0239bc6e7800708a6117437c86dd009607e419f898b1b7602043a38c53049e104c53085790cc202dc10a813f196e15a467086370e4a18fc3b687151bb637c416180b5023204340b08be5008614c46b583851376092c30b8610816f24d42978118816b291c1e183df007e154413a831e8163292403680e100d6117447c86cd0dba0a544c589830b69022e035807700db004c3a4406b948e01ac03686b30d621aac0a288f907860c6c0098a490d9a0e2c3d280e10572027c184871b006e16842a18553072e06143a3873314f21ab4059406d80261d22035c6b30d62004c52486cd07161e9414a858b11162334450874911f2027c345836880af0c6403481cc809723e42c089990d9a27ac393883f08ba270c36e88bb1316103a01cc26f0a1100b602b802d0f5e1932016c8f90d9a00e401689eb0a6d00b601680571492139c00980b10e761b343a583370636002447c80390aba14dc2ac85490aae27944ef879d0dda199438f82dd01261eac0928189069a022c1fa4039805a015c52484e7002602c439d86cd0e960cdc29780390612125c0c4804f024a048c036809d0bb6012c05f879d11f21bb4004899f0802298420785d70f56252428382dc805b015c47c867b0162292419b80130e761b343a5805711f2139c0358081007200b407d819c8163015c47c867b00ae13dc366801300ae23e452484e7148e01ac04083c3063600e40a280b10a9a291c02b8a4909ce0f0c035831b00261b340a2823704121d1c1478935023102c6297802d09f6112c08c80cd126900b629784e706360f7c24b804f032a00fc03684df09960b6c173809d00d20dbc07680e90482165411a895f005902061e1831b061206440c684fb08960462036c75506120b9c1a0406b80ae1e74333405780261d22025c8c90c15004e528879d14a2004c47c899f06da21b4376890d131601ac524401380261aac09a401394a21e74524801307920c6c19b8a530ab2048c01c804b01320dec2c183e704560d72025c01314920cdc366873b0e9600e40988a5114a6156409181fd09c2012c5248013007204c452886b10e59012e2c089070e59004e5288a49148e01b418d83c300260cbc3a34013802629443ce89410096294c3668a470cee01b41e180b5028204fc02b84e10956128c25281cd007e0c7c00385f680af29443ce8a4700261b3433b804b016a04fc0a0806d0786294c2ac812300ae1b1c21a84710d3a0c7a02bca510f3a291c00986cd0cee012c05a813f14a601b42c081f70101012e52985590246137433884e10d8e1602009ca4700da0c6c52980390d621acc009809906f6243c2c180dd07ce09641e1831b0e8e0a2a009ca53024615640a2806d14a21e7452480390026294c0918559148e051403686b30d620c6c52886cd0a9a012c270817300ae2a2c3e686c704a219c4356823703ba24d439786e909e204f42f08707039e1b0c0dd4057948e21c4147805706ee19c413286c7084e0a2c41d4057948e1cbc11786ac809708ec11c854d028a1acc3588a4707860c6c529855902461b3426e867d08ae012c25f84bb05d6015c1c78421083e20ec363828a8097291c14782370e5d004e0fe84e100261f3436380b1028a294c091855903fa1384528879d00261f3436386710cfa10cc25f84c909ae291c1e1831b0062012c113824100ae086406e88c904b102c6278846d01ba232412c401394a6048c2ac81fd0992135c2708a4714a20a3c009801b04e602dc4194013948e0a3c1e18a530cfa0734397843310e200fc019804b046a089c32281070026015c05881ba816f123440f891e81631b44383405789e2038c37b80570a5501b66298805001604bc302862f148e1d14528806d0f3a35ac524837d0d9a373c6fc81530ba617bc35b8dbb128219dc19187470162294c2ac812309ba19c43638716816302d410a87f319c218d407e8c670af21c940588e9a816b1274397406d80da1aac09a406d94a6156409186cd02f204ac05a801500d9)) (q (ReplayFast.packedGroup 6 0x39447318547042e094c1f586270c2e24c4013401f99420254315801f0336148a01dcd8105a61d4401d42358a7e02341bd831b06a508ce45888b506fd009e4dd8027021108ae170837d03f9084e2308893042615c20a3cca10c1e051a05dc1cd01762022079c1ab0a1903be0d5844e8177294418c81cd01de0be2032c11109d20284187812903561732024c0f304ca0d62023c8a30f4a1be423382cb0a150096117867f004a291c0ea805b0cfa011c024856b0dce01941cf80ba844f228c23387a505961bfa0dec4e9037a15aa10ec24d0015086e0e8843100ea08bc4d041d5845e1d040b440df8a7e08bc3a080de835b0c140d6408f8cb21d8404741a98a8a02540d481d50f4108563c48936835335ac6b98d89035108261df80da83e7054c192413d83e604f20d4c1a90c0d07d611789248353025439883ba829f32845e78a47137606a40a781f50e221b920f3c60d0c2d07560fa814f0a4902f66e78dc3009602f20e5c9dd104506a665089bb003e1e24230821b035106ee3488715003e1e2410d891c82132f3c0848a46835b0104071410994922f9408441a98e120a320c8cbcf0af6291a0c0c53f0d35040e466871b08e500ae65084930056040a0aac86907de0c1c3e14147936e11020a0c55d0a21030e71d8a531c96124c061413f8bd211a205ecdd7017904f672e81d1083604a61038248820f390408340bf9cce02fa086c8e9061904263f2828c820f393432c8e511cd2067412981290309040e26384411261040672081ce81ff079c10a40619afe018452840fb87d22262073c4b5022214fc117814681bf070c17740db8652116206ac6590211033610e87f28187394405fc1bb0b5900060008a4e805f295442588f9005d02f617482c30419023e0d0820881130524733861b0c82223c2b78e3f03ce394420b407d9cde186a013c02708c100fe26782a90965000600980010f322922019ce3f18ce14cc0fe40018002004c52a86cd04790006115801314a6292400086c707da2b041f983f114aa212c366859f04c227942ae8123007e13642e187a510ca08c438d82710f16030c0198103039a19f407f810d084221c40a284ab08ba01f436e403f80262924529800114aa0fb436386cd14a21a2c01f407d835a0e4a01fc7af14aa212c1308a090e3602f2000c0010b1900ce341832b046500065298a550d9a00042678143096a00cc01f81910e7e1ab416040338026294c00084cf149229544258a510bde048c08340018026294452a85f500fa00fc0098a4914aa212c52887af087a17bc46283d70d9a1a2c0198145028204fc3a58101000202fc195873d0a8227f40d4808907661a3c44b80dd0726266c1964089811e1aa2000ca550d9a2924345807d032200fc52980131096048c52887af087a17bc46283d7028a050409f8101017e19dc229832b0002097c1a8809308d202241d9868f112e091406e80bd0302241c02981cb0f8e0352019c22b1492295403e8a530026212c0918a510bde23141eb86cd126a08bc11382350d5a015401984c909ae023c06d83af04820fd2044c0df048a20f203ec013149229544258a510f5e10f42f788c507ae1b34529822b0d1601f41da83af01ce228444b80890a6a15042ac8a0913fa0e4c1ca898313360cb44bc80dd011e24e4203849b07ea135c2788415085d02265288a4914aa004c42585ef00fa0ebc46283d70e8e03345248a550026212c52885ef0d9a294c0aa81d480fb14fc0098a4914aa212c52885ef0636004c5248a55109629442f788c507ae1b3452980cd01f6051433b8155011201f433540fb846603ec09e41d594a6004c07d813d94a6048c1ab84f1027a031c0ea847082ab05041dc84f115160554224810081f7138407d4233811201f406d422b8c76295210ac1a104290826104825284331d142de40cb8e8a032a10ac2531cce0822106c6550292068473382bd0413186c0c241fd9bda090a0fbc65d1cc9079e16a8656839f0b5472b41bb90be195a0d7cddb0c85002e005862e83433a6c30e419d9d36188a0c2ce9b0c3d057e2b38a46816f02dc52940f782be03da01bc557006d020611d808082f31cd45254175861602b20b9c0210e4105960d78a4e817f02fc527403980722942016c02d149d054e0d381a0826b0e34527412b896e0f02092c29904b500563ac8014823304bc2d4410787860c6c1d14103818600fc0ca8101878624e409f8677063d03fe36386d108c60ca43e940fb94a2234c3ce83ab06ae0ee40fa898f0f9a17042f1895281db097c49140cb8466032a074c8e7130226644be40e389820b3a06aca5111a61722066c3d5002502fe3a980fe817b1e74376810080db014439a404d907e21aa009ca550d9a004c39c87ac806f08ec1554013806e004c0268a550d9a01b4524874914a2232426783ed0eba15640a18123065e02f432886fb0e8e08bc3568186806f00dc31c8a54806f00dc009804d01062954366806d149203340a186c107860c6c2fd408387da1564139847b08e900de52a8036809b295431c8a551492294c0368013006e033406a8007002601b452a86cd1492294c01b879b017a232432880bf0e8e00240a186c10d1601344cf88f912fe19dc19f8603131624d4397833d07c21e0c02985bf01060ad415b858503ce040a05fc74702861b0426a80bf0f2a06543c181cd0a6a) (q (ReplayFast.packedGroup 6 0x314c0978ca9098a18d400f8e6f18ce15e40a3860f0c0210b467086bf00b2148c1c28081073a0eb439440819b76370c6b9892b1c7608c46e7806b00960df46eb82c305d2052432c808f034238fc12981fd030a185c30d82151375016636c874f0cf2085c02c81510f9618c40b981d703b6156a03dc2030ae1007e0138a53000e03245258a51003e035c25784ad094213541da81f3114e056c0114075948e124c2be82331341019650689030a3e1b8c0cd402b863614fc39483970399009e5238a49149e292c3a28dbb000e35ac7258a531b02294471d84db194208741268df910ca228c6e7846706fa23e404483cd0f4a011c62982cb04aa04bc2858ca9098a18d467081d101fa32dc300892b197e10b40dd863f0e0a15bc4548149004e0744088853f14a2135425484ad095e007c2238245045e06f424c8265105e0804124806502de02ca013ce6f18ce15e4263803b111238fc047401f81ae14fc08883b1028612d452884d5038605a40b187cb07020ab407b88c0800f29545258a53000e007c5238a4914a223840d58135089e23e40d281a7028214445068309004b23e4288883f07961e9438d89e3081e027c26a84b50286008c192401f800e069c0d28dbb09b6328410e8d6b19c20f3c1268a471492293c5258a510356007c2278c53025e131407e8601085a36044958ca906fa1d147258a531c7608c46e78c670c7e15e4307872303761c141618027196e148c26383851b86375c1748149005639bc012808f1cba397c71f894f092a079c0fe4059842e009a015c17306360f7c29f84d5096a050c0958081064a008c184867d0a9202341aa402783561d3c0f481ed03c61a1401a402599421c8c01d8d730179007e1be8a471492293c29f8dbb14961d140888007035635ac7258a531c7632846fc88651146373c2338ce1011204d414a87a501c2314c1658c670a1615e424c81d10b9a32dc3a184410f96131c1d3801e800f29545288027000e23841ef8111149614fc02c807514a6009447c8a4b14a229240138a4f000e10440888129148e14fc71d8ca109b6319c10c8ca9049a13143168d6b043a18d43008d81125632dc65f844119c224740aa806b1ae61d140158c530af2131c01d804b0586148c4588e6f1b9e392c11785f104361bf44dd882b041901d647f81c3068e248c06880b880b3292c5288a53004e293c0128007022204a452388e102e619f447c802b07be01d411781d511fe18c4499816b097e12ec1a58347032a016426f88ec80eb292c5288a531492009c5278025000e10440888129148e14fc71d8ca1179e136c633821919520934262862d1ad6087431a86011b0224ac65b8cbf0882338448e815500d635cc3a288f90056314c2bc84c70076012c1618523116239bc6e787e51c9617c410d86fd0caa26ec6e2882b1bae0524733872b1cc6394471f8be5045500ae52385b10e821b7c2428398800f35ac5e784db194208741268a4b149e294c0128c670432131431a8ca91cde1d1408880271b9e291c52487e51c96360471d8dbb0a7e0df40fc8c530af2051c3078601085a18fc03a8cb7088204a435f84c719c2005401d89310e0a370c1618dd705d2052406a802706fa373c6c08dbb1942292c26d8a4f14a60094633821919520934262874514a200ac1ef81f918a615e40a3860f00ea1afc00a87051ad6338465b84c70076370c6eb82e9043a18d4300842d022204a40038e3b0c7e0b0c0b9853f11f22924725822f045a02b40a285810bca13842a686d700f60734027855105ea09d40ba80e5124502b61178a471146292c088812902e619f429f8e6f1c7602b42f585b30346086c10640d5821e11844dd861703fa03545f2811281cb02140e340ad8f4a04440948e6f131e1be44be83a50afa083203aca4f14a200ac0138a4b0222292436c874f0cf21a1431881df03ae076c01ac309031100ae6dd8d6b09b6328410e824d1496293c529802518ce08642628635195223e473787450222291c52480271b0237e411388a30f4a314c23382cb0af2142c0a3860f0c0210b40e88cb702521afc2638ce1002a00ec01540259496291c5248a4f004e29444518025001a238412140259496050c25a8a51148e228c26a81110a7e00941ef82af02560c6c01a853f0222291c2d882370d5623c404988ff140603940de403580ea00dc0b981290cfa17ac2d988f1015a1af40de4025948e292c52888a30a7e050c26a8111079a12c423387a505960954285808901ae04a401a8143096a291c01285e50b9a194c11d403582a607cc1568051006a106407b8456848b294402789fb0831090e5288a4b09aa00dc15783df028612d40888a470a7e04ac0b981290cfa17ac2d988f1015a213203ac53f028612d40888a5100ea13f42b9867f02d2073407b826f05f108ee09883c683a31b6432d40898f4a291c23384b10812192c32485df09e900ae71d8e4b06fa373c3828dbb1b86375c17481490c7e0b0c5298089111207442be80d502721e24313802b138908de1d48a46804f009c52a41f58efa14040fa85ec827f1acc28583c7027d085e36c874f05761acc144419b918a212c0f24027948e08c4524401f89b6328410e824d0b4618d40978ca90c5a18042168d81125632dc65f857914a224740dd8d73035e36242b786550e0a22a40a48e67003e370c6eb888f1c7e) (ReplayFast.packedGroup 6 0x50c26786ab14060b2409180ef02ba02aa00bc4770a7e25ec4228241072201cc01589fb0421000e52a8007148e2924001879d14a6293c23e864d0e59000e52a8a471492001c4c2800314a900263a7813a8007294c0038a49149e0024523853f1b7635ac5e784db194208741268a4b0fca2f9406584c50c6a32a400b8e3b06fa1e7447c87c118a604443a28143096a0afc0a38625085a33843918d730eae19040018a4914a623e402c4003996e148c22085451b861eec1618033096a050c088853f148e397472f81ff0032252c001822f0e6e056402d870f003500ce02486e10d62011c3b588d103aa1864241805b0f9600cc33e88131afe0b640b940339c960df4174814919c2294c3e08c53148e36ec5f287e50aca35ac5e780bf00663942001ce5d1cbe253c523894d0a0e252c0ff80750ba2087c00180410e1d0126523847d0e59011e37086b10b9901063a6843902f610c2010c85507f5006e249857d103a09a411a40198b6616c42d7895b02cd005e0038a47149223242584007800e060452a8a4b14a20064027853f000e008413b8111002e24e449181c3045e17942a68178802f294400b801b0cfa013c26c845680531d3c0ab40219496294400c804f0036005c00384d9148e293c25885170f4a044433e83e7104e09ec19182f3062e017401087490ab223e41b380470136059c076891680431e944c68632803329545238a4f0a7e001c5288a4b003209dc010808d0222081c094830f04c61414356806c804300645258a49000e2944523880f039a08c40b94019948e29240038a51149608c4451827b00320dec3d28255121d0066523827b079a1e94413880f0bfa073200aca5109b201441588284800f29445258a4714a629240038a55002a0a6c47c8a4f009200640278305008201a401082f70cd200a43408a510536291c020830500d219a452a804f05ee23e411784eb0bd9006629f80188053291c3a083ff0bd9006601480151496001c00c803914a2012427483df148e04440e481c1034e069407786ef0d0200f4282834701a100a629f822f14a2292c52a8a53002a23e40248019005206ac0a0874b0d5a14bc24b4029805208bc00a8a4b000e00e45298a5511f2293c02484e9149204440e28093148e2954458821f11e216ac27587bf0faa26744cc863d0fde072c3be89e3045100a6111822d045e005452580070072294c5288a55053623e402484e907be130426a81430a7a00dc12e80570356126428281410db61ab44b58051007a229c01480230142106406980dd03260a9c180835f0819015e0038a511496294c52a801511f2293c024858f149214f401c84e9098204440e2809309aa00dc0a18223045a08bc1ef8a47043e167433484250bd6015c0c980990a1e07ec2a4827c809300545258007007229441ef8a4914aa291c14d84c10222099c29f8333077e111411a85550fee06b406d802b0cfa0de402f83750912009401381c901de03ac0b08923018a0b1c17c4027845a06dc34f80a4804b293c3ee86790db21d3c34280ea8033294c52a88f9149e00645238a49141a144437186e10409008629e85188033292c5288007002a294c5248a4700320a6c1df81ad0a7e295450688f9098204440108a4b14a2001c00a8a531492006414d83bf035a130429f811104ce1114116802480431f2c040853f02221f2c528829b077e06b42608267088a0084243804901760c8c1ed83e3074203cc1e88026810313a449981cd0cfa06ac07781170d26058446e8685059a15341b1402780f610da012c53f04ce00e42af87f70aaa123c08b8489036e0dd41b0869f11b50066527821714a9005652a88e119c2293c52580071bf21d145248e4b14a6360471d84db194208741268dbb06661b1c0128dcf06fa009c7378059196e168c22080fd05a21804216863f0ade00540038a5506661b1c0138227148d0056629812f195232fc48e80150e0a22a40a4808f1c7e22241c280190a4501665278a55141e06d42e281d0804f291c5258a5114a629240038a4f06660444012837d1b9e36ec6708a551bf21d147258d811c76136c650821d049a0a7426a8143023a009c65b85a30882037c07e82d10c0210b431f856f01c2319c10c8ca9197e247400a87051152052402c801f149d016662985790a460e144448e3f1ca21d8405f80c3027a04e40d5813502bd009e0a186c70a7e293c52a8a0f0fba19e40da849f05de0c8c35c40258d8e295442588c50cde089200fca4711460222003ca55000e29245298a4b148e007c47080c90222293c0138059035606940d3813511f205045288309004901665288a471492007c4708a53000e03240888a4b149e009c6c08d6b1942314c0978ca909b6093426284110c5a24ac10e86350c0232dc65f84410e8a23e44588e4b1c7620fc3d2864f03960164529801f1492291c47080070192293c08880271162090a02cc09f18ce040c2bc85f11342131c218881502aa01ac6c08ca1025e32a465f84410e8a319c2bc84c7102a35cc6c48e6f1b9e044452881290dfa025402582c30caa068412981850c36399c0a4882b137633844984027948e23e44588a0d107204141c4850d01e6072c46c80f1027e1b8437183c7125216ac30181f4803f001c6b58a491c96294c6c08a511496136c650821d049a291c6dd853f02221d1452780270192)))) (q (q (ReplayFast.packedGroup 6 0x1c18d886300a101d64c3801b149d003e52581a703da078c0f581e90612003c49181888067319c0198a4a80df1d14367406b9b9e1e12031ca47008329541188a48806b295447785a48007291c5278003006a004c525403594aa08c4524400394aa293c0018a47000e261c03a8a47149e000c0038a5511de261c02b87a500d201bc451838b112a0f9c3b8843f12720954031804114a600d2031ca47149e000c0038a5511de261c02b87a500d201bc1be88a3149209545e784db194209345258c670432131465487450e3a314c2bc814717ca1f940c58d6b043a18d43128575071622543b9892b02aa01ac6b983e70ee210fc49c84e11cde32dc22083a50a5a151404080630ab208b427f842a8103294c72584e519c204240058dbb13ce22740608921097901d6528801b149100d613d8075006901be52a82311491019607d80848083043452a40159376002e6e28dcf0eae1c14037400394aa293c5238a4b00ca002c0018013109618a2005ca47149e295400a88e90016283c36c833b00ca0c3442a89db1492228c23380e103b20a543108296801735ac26d8a4b18ce0864302800b019a18d465b8a4f148e228c0328a55002a23a40408dbb09ca37e45248be503221f9421188650e8a15dc5288d811b9e004c3168cbf06fa328431284410e3210b440a863f1ae61d5c38288a905ca025c72586550082022462940419c960df465b8dbb1ad62f3c296854511121244733819d04a606142a380371c82189c0208616812f291c52a8065149e219400a8a4b084629442cc814304f6156409180a1012e29545238133025a122a04bca4b10ca004c2118a511146119c3d283cd052e142c039825506e20d3427f822f105d020652a883f10ba1bc203dc133025a2182032ca4b00ca294452a8015149e291c2fa8013000e05fc524802110c5019600a8a4b149e295403286cd047a004a032c007002a01945248a5511d20162032cbcf09b6292c63382190c0a32842628ca90c5a110465b8cbf148e29243f2819117ca1c6440a8d6b1ae61c0400a8a55149e001c47480650102338401d804b0152392c6c0800b0c6a18941f7806b004e373c0a184d5032a1d1427282af025605cc27480a718a626fc6e2882b1bae0b9432a807b1b7620fc378851d0a06028c11c8a4b06121b84371883f07be228c3d28987012e0f7c52585ab02621f6c029871306221d9c22b40979172270c1e381110b6605dc04b816704fe04540b8407b86fa392c2208ca10c2e07f42488e67033a094c0c28547006e390403d8112814f293c1a7853f038d0206523801514aa293c0038a4902fe0084431406f9056185c30c82e5010100565258a4f002a291c5248a550462004a00ac01500de29440038a4f148e295452480090105024e47785a6802b293c0378a471492295400a88a308ce1b643d284650a16196a00ac007149e01bc38583df055e29545238a490cf21d3c529827b1496133c00a8007149e291c5248a550012020a00ac2fb05e200542a880530ef60c6c1ef8a5304f61b6445187a511de261c0538093026e214c3b781e503621f84276890a814f0c6c1ef874f14a609ec36c88ef0126142c15d409394a6077442a80d9115e14fc0d88093014e10a2041c8a3130e11f412383c50e5901be5258a53099e291c5278a551146050c0df8a5107ee29242db802110a60fb4041875d00de142c073882e815b292c1fb8a5300a21b4c05840ab93c2264c2c8404f822e013a054c12b1496133c0a1859900c501ee29f811100f604a418a8461041e084a052c111101e04a4162406386360f7c525827b02460dbc24682eb0902013a028c3df149613541578a530b1a0fdc13d81230ab2101407c85c3029a014422b8063087502862ac809906f6243c4a38650810307f4040409f9c8200da047c9950ede148200ec7a509520072042c8a905ca020624880fe80df292c2ac8123010601bc27c407583de07c41b3401d94a61564528827b0f1a292426688a31116095c12a801d07ce0a0405b809b0aa2156415982ad02421852039c7a5077a09543c040359496048c2ac803480db292c26d8c67043206442bb8cbf19c22472034c8f30c79017e6e7837d047d01763ce84e280b7004c52540578d661ea44bb404f821616ea024cd6b1ae636246508bcf0352291a023c7a501c20e2c074871b053d0106670814e806f294c72584e50ebd001e0038a548067064438c40318c120eda013c4d3006d009604284f2800f291c5258007000629244c2879d09820444211853f04ce06042228a530736293c3e080198982044433a82670a7e117c3fb855f0d120dd41bc849f09120094013401784ce0822001ca551492001c1978e3b00660df46e78dbb1ad62f3c26d8ca1043a09345238a4b000e000c5248a4f002e0064629812f098a18d465480310c5a1894216863f196e32fc22087e517ca0c0c40a87570e0a0b0c6b982bf1cde1d141f48ce10a461dac2a28dc50c32185c41581fd1c7e073c07f40318006292c4078a47000e292452780170032108c088874f0db219e40a88801008200c40158349122e263c00d404183ae078c3184033948e17d4003401b88fa1e74010872d066a18f200cc47d0f3a1aac0b28338802f293c52580071492291c2118003022214fc1f684cf028612d4095844d05be02a400c897b006e0e441ec80168033) (ReplayFast.packedGroup 6 0x19640208253030a00ec73181f701f638ea00dc04b14aa001c00d8009149e0c7442a88530a1601da00fc1ab0041006e0258009000e239c5238a550036089c004804b000e239c52a86d514a2291c07789890066293a00dc03f14961d14629801b0096328465b8bcf17ca291c52487e500321bd42208055003e205426d824d0b4626dc001803714a23604183876d18ce14b41e9875b0016017c0148ce1004500fe5238a490462295201bc04b00120174003401b8096001c52a801b008e291a019c07900a21edc3da8887023d006e5238a4914aa08c4001801b00660c1c525874518a6012c2208bcf09b6328412685a3196e2f945238a490fca006437a89b7043a0b4402a801f102a172c003800900ba3604633876d0a5a00c41e9803705c900ce02580070012017452840319b9e0df401f83070061006e5238a4914aa08c4527804b148e2954003801b00060164183837d1b9e293c525874518a629545238a490fca2f940258441196e002400388e719422f3c01983df02e6000c14d8a4b0012048c26c855904f60dcc3aa830905fa026c0278455024a1b1449186868067392c0198ce118ce010c4c3805d00ae1e942b18d810c7a008c1c580291bae07f430b8dbb13ce14743bc80c11242177200eca55003a19ca02cc04b0012001c02e8a5080ab319c0c8405180060a6c52580090096001c4738a471312012429d807e8097012c004802e8097293c0098a4a807f29442b28030806f1d6c0054033892219640198253030a00dc437803e80931aac5014047949e121422788fd0e39010e0d983bb1aea0a0a020ce69033900fe734807c807739a42a340379cce01f201ace411ca100ce73781a0806321a431f402d823224ea014c0951b89008e4df80608043130c478401f8e32292a004ca4700820022008c0110089005652387e5179e005200ec6e308fd00660658a4a802f05f435d85968013292c5238a4900121d24528898514a900261be8dbb148e293c52487e518ce06445f28bcf09b6292c10c8605002632842628ca9000e373c7268a5314aa000c670826b01fa01bc2e5842d0c7e00245258a471492293c0098a55000e000c3a48a510ac200645298a4b0ab20fb4423847902461bcc06b82a3099e14fc133801708be08d40a5803f06ea061c2b6869e8033113c43d854f0815002662987450f4235d4375800b003237e400488891152124403282e51cde041c26783ed0a3201ac3ae801d058a32dc1c3874900c1006608884c10a7e099c28d8017077e117c11a892300221a2400c86a70235007652380290d621acc245401b91de10fc4c387a51146015c3588770802b26b42118d808013000c523842308a1000e5258a47149e002400980030356049c3598a49005a1ad2007c05b149d002e6e7837d0e09002652a800b14a2291c0038a4f0012261c00d8a488013018c0058a511496293c52380070006292421188a3004204ac2db88531192050c055850b0126218c0cb84e11336268c52980c7001e29240048082801f2a6c0918027016a0b242ac87e300aa064c0c7809d013216540e6877d0b720884033400b800e002c00181ab0ce5002e031837d1b7635ac5e784db194208741268a4b18ce086426286351952373c00380030356291c5248be503221f9452780ab19c203f4312842d0c7e1d1436780150016293c524800f148e228c23384231496000c0d58143000e02ac03187a511de128400f84ad026a12c41e6829504aa0b2c12288cd0a16065c297801d0856180c3fe846e802b39bc2ba843f130e1e944778057026a113c358801b008e314c1c583451b0239341dd80490e3600d44ed81b90826010c00a400f800606ac0058a471492293c2278a4b02861284157806307be001c18d800f048a0e7426a81a7034a00ac192818d0045003e1fd802110a6218c028400b948e018c00380030066261c3d288ef149e015c034848b001e35ac5e784db194208741268a4b18ce08642628635195206440198a4f0e8a051c3128a4714921f945f280070f4a1c7428a8d730e0205540318dcf1b7600c40d788a311de261c02b80690716225446680751b02362438d8c53015639bc1be8003035632dc2208ce1026a04243098043008e39340054033806600dc5238003149e2924451846703561e94232850b0cb500ce01b8df900c60df46e78dbb1ad62f3c26d8ca1043a09345258c670432131431a8ca903221d140a38625085a18fc03a8d811256183c5278a4714921f945f288a3000e000c65b844119c200cc036803b1ae6012c44488a905ca01645258143114609ec2ac81230f4a12c403982550be60a040f0807080b3294c72584e509221954733819d01120af46298185137e020201bc03714960abc2ff8a4900b21dd4529403794960abc2ff806306fa373c6dd8d6b09b6328410e824d18ce08642628635195206443a281470c4a10b431f80751b0224ac3078a47000606ac52781431492228c0038cb7034e069422080a919c202b4019806d1c9600ec2728d730096370c02f8dd705ca195401b808f019e11ac03d808a806f392c5258ce1088204ac3a284d5148e29243f28be506fa36ec6338dcf179e314c084861703fa1244733819d057a06142a380371c82044c25a832510ea1d9c01140818a8e01ac04f4075948e29240038075148e228c5248a4f0042108c2db885300c6)) (q (ReplayFast.packedGroup 4 0xfe402480ef030604a400383191181001e00d80d70a7e000c0118380800b2924523800b000e006c0128a5114961354001829d023a12e40058a49148e295433c84fd0686002450788f9033e293c36c874f0d9602bc26880450d4a0044046800505fe09bc0cc83fd09de014c32f8593111a005c0be866308b61a544b486ae800f03d4003400b804e291c52487e517ca2f3c26d80190c0a314c01686a3057e292c3a2856905a200943008441196e0df400d814314a21354001829d023a12e41838d811b9e007c6fc83f901ae293c670800f0e4a32843b680310a460f4c3ad800b11520b9400e8dbb03a6375c4478c67002a01ac080802b004206ac0d385051c96082c01e816d0d59009e0078006803b0074523401f948e006c5258143004a294426a8003053a047425c80390256293c01384e90026044429f80290066227c33985b3003d00ce00182670a7e0efc00d812b0286009452884d5053a047421280e30d020d6c0db8086804b00240078007149e0a945238a4908460094525801b0286000c28c84b9004e04ac014402b820200840528e4a804b003c0038a4f004a2922008c01b000612e428c83bf0d961b6c27e801080530efc133853f022200ac2aa897b0122013a012ca55001223a4523883f13ce1a842c4804c80470c840124021806a) (q (ReplayFast.packedGroup 1 0x60008004800729545248a470462000a002c003005e0022000c0011495000e0028a470006006c0128a51053a292c26a811d0286293c009800d0222) (ReplayFast.packedGroup 0 0xc00081110625))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800200000004000040000000004002000a0000004a0200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800200000004000040000000004002000a0000004a0200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800200000004000040000000004002000a0000004a0200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 55, 58, 85, 87, 101, 114, 154, 174, 205, 219, 235, 250] 0x40008000800200000004000040000000004002000a0000004a0200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
